import NonlinearBKNMorphism.Geometry.HodgeVariation.ComplexOrientationOfMarks
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

open Filter Topology Set TopologicalSpace NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open scoped Manifold ContDiff ContinuousMap
noncomputable section
namespace ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.MarkedAtlas
open MarkedGluing MarkedPoints MarkedPatch

universe u v

variable {S : Type v} [TopologicalSpace S] [ChartedSpace Plane S] {o : SurfaceOrientation S}

def surfaceHomeo (a : DirectDiffeo o) : S ≃ₜ S :=
  ⟨a.e,a.smooth.continuous,a.inverse_smooth.continuous⟩

theorem DirectMark.precomp {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    {m : S ≃ₜ X} (hm : DirectMark o m) (a : DirectDiffeo o) :
    DirectMark o ((surfaceHomeo a).trans m) where
  smooth := hm.smooth.comp a.smooth
  inverse := a.inverse_smooth.comp hm.inverse
  preserves p hp :=
    (hm.preserves _ ((a.smooth _).comp 0 hp)).trans (a.preserves p hp)

variable {A B : Type*} {X Y : Type u}
  [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace X] [TopologicalSpace Y]
  {p : X → A} {q : Y → B}
  [∀ x, ChartedSpace ℂ (Fiber p x)] [∀ y, ChartedSpace ℂ (Fiber q y)]
  {m : ∀ x, S ≃ₜ Fiber p x} {n : ∀ y, S ≃ₜ Fiber q y}

def remark (m : ∀ x, S ≃ₜ Fiber p x) (a : DirectDiffeo o) (x : A) : S ≃ₜ Fiber p x :=
  (surfaceHomeo a).trans (m x)

omit [TopologicalSpace A] in
/-- Any unmarked identification of a smooth marked curve with a fiber
becomes a marked isomorphism after one re-marking of the entire family. -/
theorem covers_center (hx : ∀ x, ComplexAtlas (Fiber p x)) {x : A}
    (hm : DirectMark o (m x)) {C : Curve.{u,v} S} (hC : DirectMark o C.mark)
    (f : C.X ≃ₜ Fiber p x) (hf : HolomorphicMap f) (hi : HolomorphicMap f.symm) :
    ∃ a : DirectDiffeo o, classOf o C = classifier o hx (remark m a) x := by
  obtain ⟨a,ha⟩ := change_of_marks hC hm hf hi
  exact ⟨a,class_eq.mpr ⟨⟨f,hf,hi,⟨MarkedMaps.unitMark o,rfl,ha⟩⟩⟩⟩

theorem remark_injective [PathConnectedSpace A] [T2Space S] [CompactSpace S]
    {G : Type*} [Group G] [MulAction G A] [MulAction G X] [ContinuousConstSMul G X]
    {g : ℕ} (hg : HasGenus S g) (h2 : 2 ≤ g)
    (hx : ∀ x, ComplexAtlas (Fiber p x))
    (hc : Continuous (fun z : A × S => (m z.1 z.2).val))
    (ρ : X → S) (hρ : Continuous ρ) (hi : ∀ x s, ρ (m x s).val = s)
    {x : A} (orb : OrbitData p G x) (a : DirectDiffeo o) :
    Function.Injective (classifier o hx (remark m a)) := by
  apply MarkedPatch.injective hg h2 hx (remark m a)
    (hc.comp (continuous_fst.prodMk (a.smooth.continuous.comp continuous_snd)))
    (fun z => a.e.symm (ρ z)) (a.inverse_smooth.continuous.comp hρ) _ orb
  intro z s
  change a.e.symm (ρ (m z (a.e s)).val) = s
  rw [hi,a.e.symm_apply_apply]

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [ChartedSpace V A] [ChartedSpace W B]

/-- Smooth changes of the two product markings preserve the unmarked
extension hypothesis. The new comparison is computed in the two
products by composing the old comparison with the chosen changes. -/
theorem remark_extends (h : Extends V W o m n) (a b : DirectDiffeo o) :
    Extends V W o (remark m a) (remark n b) := by
  intro x y f hf hi
  obtain ⟨E⟩ := h x y f hf hi
  let c := fun z => MarkedMaps.chain (MarkedMaps.chain a (E.motion z)) (MarkedMaps.reverse b)
  refine ⟨⟨E.U,E.mem,E.base,E.center,E.analytic,E.iso,E.hol,E.inv,E.atCenter,c,?_,?_,?_⟩⟩
  · intro z s
    change E.iso z (m z.val (a.e s)) =
      n (E.base z.val) (b.e (b.e.symm ((E.motion z).e (a.e s))))
    rw [b.e.apply_symm_apply,E.change]
  · exact b.inverse_smooth.comp (E.smooth.comp
      (contMDiff_fst.prodMk (a.smooth.comp contMDiff_snd)))
  · exact a.inverse_smooth.comp (E.inverseSmooth.comp
      (contMDiff_fst.prodMk (b.smooth.comp contMDiff_snd)))

end ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.MarkedAtlas
end
