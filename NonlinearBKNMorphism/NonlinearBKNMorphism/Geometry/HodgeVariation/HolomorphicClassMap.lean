import NonlinearBKNMorphism.Geometry.HodgeVariation.AtlasOfSmoothlyMarkedCurves
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

open Filter Topology Set TopologicalSpace NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open scoped Manifold ContDiff ContinuousMap
noncomputable section
namespace ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.MarkedClassification
open MarkedGluing MarkedPoints MarkedPatch MarkedAtlas

universe u v

variable {S : Type v} [TopologicalSpace S] [ChartedSpace Plane S] {o : SurfaceOrientation S}
  {W V : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
  [NormedAddCommGroup V] [NormedSpace ℂ V]
  {B T : Type*} [TopologicalSpace B] [TopologicalSpace T]
  [ChartedSpace W B] [ChartedSpace V T] [IsManifold 𝓘(ℝ,W) ∞ B]
  {Y Z : Type u} [TopologicalSpace Y] [TopologicalSpace Z]
  {p : Y → B} {q : Z → T}
  [∀ z, ChartedSpace ℂ (Fiber p z)] [∀ t, ChartedSpace ℂ (Fiber q t)]
  {m : ∀ z, S ≃ₜ Fiber p z} {n : ∀ t, S ≃ₜ Fiber q t}
  {x : B} {y : T} {f : Fiber p x ≃ₜ Fiber q y}

/-- Re-mark one target family by the actual transition at the
distinguished point. No choice is made on neighboring fibers. -/
def initial (E : Extension W V o m n f) : DirectDiffeo o := E.motion ⟨x,E.mem⟩

def aligned (E : Extension W V o m n f) :
    Extension W V o m (remark n (initial E)) f where
  U := E.U
  mem := E.mem
  base := E.base
  center := E.center
  analytic := E.analytic
  iso := E.iso
  hol := E.hol
  inv := E.inv
  atCenter := E.atCenter
  motion z := MarkedMaps.chain (E.motion z) (MarkedMaps.reverse (initial E))
  change z s := by
    change E.iso z (m z.val s) =
      n (E.base z.val) ((initial E).e ((initial E).e.symm ((E.motion z).e s)))
    rw [Equiv.apply_symm_apply,E.change]
  smooth := (initial E).inverse_smooth.comp E.smooth
  inverseSmooth := E.inverseSmooth.comp
    (contMDiff_fst.prodMk ((initial E).smooth.comp contMDiff_snd))

omit [IsManifold 𝓘(ℝ,W) ∞ B] in
theorem aligned_center (E : Extension W V o m n f) :
    MarkedMaps.Respects o (m x) (remark n (initial E) y) f := by
  refine ⟨MarkedMaps.unitMark o,rfl,fun s => Subtype.ext ?_⟩
  have he := congrArg Subtype.val (E.change ⟨x,E.mem⟩ s)
  change (E.iso ⟨x,E.mem⟩ (m x s)).val = (n (E.base x) ((initial E).e s)).val at he
  rw [E.atCenter,E.center] at he
  exact he

/-- Local induction of an *unmarked* deformation by some central
family. Only one isomorphism at a given source point must extend. -/
def InducedAt (W : Type*) [NormedAddCommGroup W] [NormedSpace ℂ W] [ChartedSpace W B]
    (m : ∀ z, S ≃ₜ Fiber p z) {ι : Type*} (F : ι → Patch.{u,v} V o) (x : B) : Prop :=
  ∃ i, ∃ f : Fiber p x ≃ₜ Fiber (F i).p (F i).center,
    HolomorphicMap f ∧ HolomorphicMap f.symm ∧ Nonempty (Extension W V o m (F i).m f)

variable {ι : Type*} {F : ι → Patch.{u,v} V o}

theorem local_parameter (hx : ∀ z, ComplexAtlas (Fiber p z))
    (h : InducedAt W m F x) :
    ∃ (i : ι) (a : DirectDiffeo o) (k : B → (F i).D),
      k x = (F i).center ∧ ContMDiffAt 𝓘(ℂ,W) 𝓘(ℂ,V) 1 k x ∧
      ∀ᶠ z in 𝓝 x, classifier o hx m z = (parameter (F i) a (k z)).val := by
  obtain ⟨i,f,_,_,⟨E⟩⟩ := h
  exact ⟨i,initial E,E.base,E.center,E.analytic _ E.mem,
    (aligned E).nearbyClass hx (F i).analytic (aligned_center E)⟩

end ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.MarkedClassification
end


open Filter Topology Set TopologicalSpace NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open scoped Manifold ContDiff ContinuousMap
noncomputable section
namespace ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.MarkedClassification
open MarkedGluing MarkedPoints MarkedPatch MarkedAtlas


variable {S : Type v} [TopologicalSpace S] [ChartedSpace Plane S] {o : SurfaceOrientation S}
  {W V : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
  [NormedAddCommGroup V] [NormedSpace ℂ V]
  {B T : Type*} [TopologicalSpace B] [TopologicalSpace T]
  [ChartedSpace W B] [ChartedSpace V T] [IsManifold 𝓘(ℝ,W) ∞ B]
  {Y Z : Type u} [TopologicalSpace Y] [TopologicalSpace Z]
  {p : Y → B} {q : Z → T}
  [∀ z, ChartedSpace ℂ (Fiber p z)] [∀ t, ChartedSpace ℂ (Fiber q t)]
  {m : ∀ z, S ≃ₜ Fiber p z} {n : ∀ t, S ≃ₜ Fiber q t}
  {x : B} {y : T} {f : Fiber p x ≃ₜ Fiber q y}

variable {ι : Type*} {F : ι → Patch.{u,v} V o}
  (hx : ∀ z, ComplexAtlas (Fiber p z)) (h : ∀ z, InducedAt W m F z)

def value (x : B) : ↥(smoothClasses.{u,v} o) := by
  refine ⟨classifier o hx m x,?_⟩
  obtain ⟨i,a,k,_,_,hk⟩ := local_parameter hx (h x)
  rw [hk.self_of_nhds]
  exact Subtype.property _

variable [TopologicalSpace ↥(smoothClasses.{u,v} o)] [ChartedSpace V ↥(smoothClasses.{u,v} o)]

/-- The map to classes is holomorphic in each atlas provided by the
central families. It is the same map for all local inducing data. -/
theorem value_holomorphic
    (hF : ∀ i a, ContMDiff 𝓘(ℂ,V) 𝓘(ℂ,V) 1 (parameter (F i) a)) :
    ContMDiff 𝓘(ℂ,W) 𝓘(ℂ,V) 1 (value hx h) := by
  intro z
  obtain ⟨i,a,k,_,hd,he⟩ := local_parameter hx (h z)
  apply ((hF i a _).comp z hd).congr_of_eventuallyEq
  filter_upwards [he] with w hw
  exact Subtype.ext hw

variable [CompactSpace S] [T2Space S] {g : ℕ}

include h in
theorem classify_holomorphically (hg : HasGenus S g) (h2 : 2 ≤ g)
    (hF : ∀ i a, ContMDiff 𝓘(ℂ,V) 𝓘(ℂ,V) 1 (parameter (F i) a)) :
    ∃! φ : B → ↥(smoothClasses.{u,v} o),
      ContMDiff 𝓘(ℂ,W) 𝓘(ℂ,V) 1 φ ∧
      ∃! e, Matches o hx m (Subtype.val ∘ φ) e := by
  obtain ⟨hs,hu⟩ := classifyOnSets o hx m hg h2
  obtain ⟨e,he⟩ := (hs (Subtype.val ∘ value hx h)).mpr rfl
  refine ⟨value hx h,⟨value_holomorphic hx h hF,e,he,fun f hf => hu _ f e hf he⟩,?_⟩
  rintro φ ⟨_,f,hf,_⟩
  funext z
  exact Subtype.ext (congrFun ((hs (Subtype.val ∘ φ)).mp ⟨f,hf⟩) z)

end ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.MarkedClassification
end
