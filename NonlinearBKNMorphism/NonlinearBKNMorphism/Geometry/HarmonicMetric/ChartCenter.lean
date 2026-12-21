import NonlinearBKNMorphism.Geometry.HarmonicMetric.SectionAtlas

/-!
# Moving an adapted chart to the section

The graph of a smooth section is translated to zero and its fiber
coordinates may be changed by any smooth family of complex frames.
The domain of the new base chart is exactly the part of the section
lying in the original total chart.
-/

noncomputable section
open Filter TopologicalSpace
open scoped Manifold ContDiff Topology
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.DolbeaultOperators
open NzLean.DifferentialGeometry.Lemma232
open NonlinearBKNMorphism.Sections
open NonlinearBKNMorphism.Linearization NonlinearBKNMorphism.Linearization.Curved

namespace NonlinearBKNMorphism.HarmonicMetric

set_option maxHeartbeats 1000000

universe u v w z r
variable {B E : Type u} {X : Type v} {S : Type w} {Y : Type z} {ι : Type r}
  [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℝ E]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × E) X] [IsManifold 𝓘(ℝ, B × E) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace E Y] [IsManifold 𝓘(ℝ, E) ∞ Y]
  {P : ComplexFiberBundleOver B E X S Y}
  {u : SmoothSection B E P.f}

local notation "IB" => 𝓘(ℝ,B)
local notation "IC" => 𝓘(ℂ,B)

local notation "IX" => 𝓘(ℝ,B × E)
local notation "IE" => 𝓘(ℝ,E)

/-- Smooth changes of fiber frame on an open subset of the base. -/
structure Gauge (U : Set B) (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℂ E] where
  map : B → E ≃ₗ[ℂ] E
  smooth : ∀ p : B × E, p.1 ∈ U → ContDiffAt ℝ ∞ (fun y : B × E => map y.1 y.2) p
  inverse : ∀ p : B × E, p.1 ∈ U → ContDiffAt ℝ ∞ (fun y : B × E => (map y.1).symm y.2) p

namespace Gauge

variable {U : Set B} (F : Gauge U E) (φ : B → E)

def refl (U : Set B) : Gauge U E where
  map _ := LinearEquiv.refl _ _
  smooth _ _ := contDiffAt_snd
  inverse _ _ := contDiffAt_snd

def forward (p : B × E) := (p.1,F.map p.1 (p.2 - φ p.1))

def backward (p : B × E) := (p.1,(F.map p.1).symm p.2 + φ p.1)

variable (hφ : ∀ t ∈ U, ContDiffAt ℝ ∞ φ t)

include hφ in
omit [FiniteDimensional ℂ B] [FiniteDimensional ℝ E] in
theorem forward_smooth (p : B × E) (hp : p.1 ∈ U) :
    ContDiffAt ℝ ∞ (F.forward φ) p := by
  have d : ContDiffAt ℝ ∞ (fun y : B × E => (y.1,y.2 - φ y.1)) p :=
    contDiffAt_fst.prodMk (contDiffAt_snd.sub ((hφ p.1 hp).comp p contDiffAt_fst))
  have ds := (F.smooth (p.1,p.2 - φ p.1) hp).comp p d
  exact contDiffAt_fst.prodMk ds

include hφ in
omit [FiniteDimensional ℂ B] [FiniteDimensional ℝ E] in
theorem backward_smooth (p : B × E) (hp : p.1 ∈ U) :
    ContDiffAt ℝ ∞ (F.backward φ) p :=
  contDiffAt_fst.prodMk ((F.inverse p hp).add ((hφ p.1 hp).comp p contDiffAt_fst))

include hφ in
def chart (ho : IsOpen U) : OpenPartialHomeomorph (B × E) (B × E) where
  toFun := F.forward φ
  invFun := F.backward φ
  source := Prod.fst ⁻¹' U
  target := Prod.fst ⁻¹' U
  map_source' _ hp := hp
  map_target' _ hp := hp
  left_inv' p _ := by simp [forward,backward]
  right_inv' p _ := by simp [forward,backward]
  open_source := ho.preimage continuous_fst
  open_target := ho.preimage continuous_fst
  continuousOn_toFun p hp := (F.forward_smooth φ hφ p hp).continuousAt.continuousWithinAt
  continuousOn_invFun p hp := (F.backward_smooth φ hφ p hp).continuousAt.continuousWithinAt

include hφ in
omit [FiniteDimensional ℂ B] in
theorem vertical (p : B × E) (hp : p.1 ∈ U) (v : E) :
    fderiv ℝ (fun y : B × E => (F.forward φ y).2) p (0,v) = F.map p.1 v := by
  let f := fun y : B × E => (F.forward φ y).2
  let A := ((F.map p.1).toLinearMap.restrictScalars ℝ).toContinuousLinearMap
  have h : DifferentiableAt ℝ f p :=
    (F.forward_smooth φ hφ p hp).differentiableAt (by simp) |>.snd
  have d := (hasFDerivAt_const (𝕜 := ℝ) p.1 p.2).prodMk (hasFDerivAt_id p.2)
  have eq : HasFDerivAt (fun z => f (p.1,z)) A p.2 :=
    A.hasFDerivAt.comp _ ((hasFDerivAt_id _).sub_const (φ p.1))
  have dd := h.hasFDerivAt.comp p.2 d
  have e := dd.unique eq
  exact DFunLike.congr_fun e v

end Gauge

namespace MovingChart

variable (C : Adapted (B := B) (V := E) P.f P.J)

omit [FiniteDimensional ℂ B] [T2Space S] [SecondCountableTopology S] [IsManifold IC 1 S] in
private theorem base_real {d : OpenPartialHomeomorph S B}
    (h : ContMDiffOn IC IC ∞ d d.source) : ContMDiffOn IB IB ∞ d d.source := by
  intro x hx
  have a := h.contMDiffAt (d.open_source.mem_nhds hx)
  apply ContMDiffAt.contMDiffWithinAt
  rw [contMDiffAt_iff_source, modelWithCornersSelf_coe, Set.range_id,
      contMDiffWithinAt_univ,contMDiffAt_iff_contDiffAt] at a ⊢
  exact a.restrict_scalars ℝ

omit [FiniteDimensional ℂ B] [T2Space S] [SecondCountableTopology S] [IsManifold IC 1 S] in
private theorem inv_real {d : OpenPartialHomeomorph S B}
    (h : ContMDiffOn IC IC ∞ d.symm d.target) : ContMDiffOn IB IB ∞ d.symm d.target := by
  intro x hx
  have a := h.contMDiffAt (d.open_target.mem_nhds hx)
  apply ContMDiffAt.contMDiffWithinAt
  rw [contMDiffAt_iff_target,contMDiffAt_iff_contDiffAt] at a ⊢
  exact ⟨a.1,a.2.restrict_scalars ℝ⟩

def product : ProductChart P E where
  d := C.base
  c := C.total
  base := C.base_holomorphic.of_le (by simp)
  invBase := C.base_inverse.of_le (by simp)
  real := base_real C.base_holomorphic
  invReal := inv_real C.base_inverse
  chart := C.total_smooth
  inv := C.total_inverse
  «over» x hx := ⟨C.lies_over x hx,C.projection x hx⟩
  cr := C.fiber_holomorphic

variable (u : SmoothSection B E P.f)

def base : OpenPartialHomeomorph S B :=
  C.base.restrOpen ((product C).domain u) ((product C).isOpen_domain u)

theorem base_mem {s : S} (hs : u.map s ∈ C.total.source) : s ∈ (base C u).source :=
  ⟨(product C).in_base (s := s) (u := u) hs, hs⟩

theorem graph_smooth (t : B) (ht : t ∈ (base C u).target) :
    ContDiffAt ℝ ∞ ((product C).localGraph u) t := by
  obtain ⟨s,hs,rfl⟩ := (base C u).surjOn ht
  exact (product C).graph_smooth (s := s) (u := u) hs.2

variable (F : Gauge (base C u).target E)

def total : OpenPartialHomeomorph X (B × E) :=
  C.total.trans (F.chart ((product C).localGraph u) (graph_smooth C u) (base C u).open_target)

theorem total_smooth (x : X) (hx : x ∈ (total C u F).source) :
    ContMDiffAt IX IX ∞ (total C u F) x := by
  have hd := F.forward_smooth _ (graph_smooth C u) (C.total x) hx.2
  exact (contMDiffAt_iff_contDiffAt.mpr hd).comp x ((product C).chartAt hx.1)

theorem total_inverse (y : B × E) (hy : y ∈ (total C u F).target) :
    ContMDiffAt IX IX ∞ (total C u F).symm y := by
  have hd := F.backward_smooth _ (graph_smooth C u) y hy.1
  exact ((product C).invAt hy.2).comp y (contMDiffAt_iff_contDiffAt.mpr hd)

theorem lies_over (x : X) (hx : x ∈ (total C u F).source) :
    P.f x ∈ (base C u).source := by
  have ht : (C.total x).1 ∈ (base C u).target := hx.2
  rw [C.projection _ hx.1] at ht
  have a : C.base.symm (C.base (P.f x)) ∈ (base C u).source := (base C u).map_target ht
  rwa [C.base.left_inv (C.lies_over _ hx.1)] at a

theorem source (s : S) (hs : s ∈ (base C u).source) :
    u.map s ∈ (total C u F).source := by
  refine ⟨hs.2,?_⟩
  change (C.total (u.map s)).1 ∈ (base C u).target
  rw [C.projection _ hs.2,u.right]
  exact (base C u).map_source hs

theorem zero (s : S) (hs : s ∈ (base C u).source) :
    (total C u F (u.map s)).2 = 0 := by
  change F.map (C.total (u.map s)).1 ((C.total (u.map s)).2 -
    (product C).localGraph u (C.total (u.map s)).1) = 0
  have e : (C.total (u.map s)).2 = (product C).localGraph u (C.base s) := by
    have e' := congrArg Prod.snd ((product C).point_eq (s := s) (u := u) hs.2).symm
    exact e'
  rw [C.projection _ hs.2,u.right,e,sub_self,map_zero]

private theorem coordinates {x : X} (hx : x ∈ C.total.source)
    (k : verticalSpace B E P.f x) :
    mfderiv IX IX C.total x k.val = ((0:B),fiberD C.total x k.val) := by
  have h : MDifferentiableAt IX IX C.total x := ((product C).chartAt hx).mdifferentiableAt (by simp)
  have hb : MDifferentiableAt IB IB C.base (P.f x) :=
    ((product C).baseAt (C.lies_over _ hx)).mdifferentiableAt (by simp)
  have hf : MDifferentiableAt IX IB Prod.fst (C.total x) :=
    mdifferentiableAt_iff_differentiableAt.mpr differentiableAt_fst
  have hg : MDifferentiableAt IX IE Prod.snd (C.total x) :=
    mdifferentiableAt_iff_differentiableAt.mpr differentiableAt_snd
  have e : Prod.fst ∘ C.total =ᶠ[𝓝 x] C.base ∘ P.f := by
    filter_upwards [C.total.open_source.mem_nhds hx] with y hy
    exact C.projection _ hy
  have de := e.mfderiv_eq (I := IX) (I' := IB)
  rw [mfderiv_comp x hf h,mfderiv_eq_fderiv,hasFDerivAt_fst.fderiv,
    mfderiv_comp x hb
      ((P.smooth x).mdifferentiableAt (by simp))] at de
  have dg := mfderiv_comp x hg h
  rw [mfderiv_eq_fderiv,hasFDerivAt_snd.fderiv] at dg
  apply Prod.ext
  · exact (DFunLike.congr_fun de k.val).trans
      ((congrArg (mfderiv IB IB C.base (P.f x)) k.property).trans (map_zero _))
  · exact DFunLike.congr_fun dg.symm k.val

theorem vertical (x : X) (hx : x ∈ (total C u F).source)
    (k : verticalSpace B E P.f x) :
    fiberD (total C u F) x k.val = F.map (C.total x).1 (fiberD C.total x k.val) := by
  let m := fun y : B × E => (F.forward ((product C).localGraph u) y).2
  have d : MDifferentiableAt IX IE m (C.total x) :=
    mdifferentiableAt_iff_differentiableAt.mpr
      ((F.forward_smooth _ (graph_smooth C u) (C.total x) hx.2).differentiableAt (by simp)).snd
  change mfderiv IX IE (m ∘ C.total) x k.val = _
  rw [mfderiv_comp x d (((product C).chartAt hx.1).mdifferentiableAt (by simp)),
    mfderiv_eq_fderiv, ContinuousLinearMap.comp_apply, coordinates C hx.1 k]
  exact F.vertical _ (graph_smooth C u) _ hx.2 _

/-- The centered chart obtained by translation followed by a change of
frame on the base. No vanishing or flatness is required of the section. -/
def centered : Centered P u where
  total := total C u F
  base := base C u
  total_smooth x hx := (total_smooth C u F x hx).contMDiffWithinAt
  total_inverse y hy := (total_inverse C u F y hy).contMDiffWithinAt
  base_holomorphic := C.base_holomorphic.mono (fun _ h => h.1)
  base_inverse := C.base_inverse.mono (fun _ h => h.1)
  base_regular x hx := C.base_regular x hx.1
  lies_over := lies_over C u F
  projection x hx := C.projection x hx.1
  fiber_holomorphic x hx k := by
    rw [vertical C u F x hx,vertical C u F x hx,C.fiber_holomorphic _ hx.1 k,map_smul]
  real := (product C).real.mono (fun _ h => h.1)
  invReal := (product C).invReal.mono (fun _ h => h.1)
  source := source C u F
  zero := zero C u F

theorem frame {x : X} (hx : x ∈ (total C u F).source) (v : P.T10 x) :
    (centered C u F).product.frame hx v = F.map (C.total x).1 ((product C).frame hx.1 v) := by
  change readCoord (fiberComponentD B E (centered C u F).product.g x) v.val =
    F.map (C.total x).1 (readCoord (fiberComponentD B E (product C).g x) v.val)
  obtain ⟨k,hk⟩ := (verticalGraphs P x _).1.mp v.property
  rw [hk, (centered C u F).product.coordinate_graph hx, (product C).coordinate_graph hx.1]
  exact vertical C u F x hx k

end MovingChart
end NonlinearBKNMorphism.HarmonicMetric
