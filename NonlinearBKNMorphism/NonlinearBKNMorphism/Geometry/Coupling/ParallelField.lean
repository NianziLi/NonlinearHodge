import NonlinearBKNMorphism.Geometry.Correspondence.BracketAxes
import NonlinearBKNMorphism.Geometry.Correspondence.FormContinuity
import NonlinearBKNMorphism.Analysis.Bochner.MetricCharts

/-!
# Parallel comoments and arbitrary base vector fields

The bracket of a lifted field with a vertical field along a given fiber
depends only on the value of the base field at its base point. Indeed,
a vertical field annihilates all coefficients pulled back from the base.
This identifies the two brackets on the whole fiber before evaluation
of the comoment.
-/

noncomputable section
namespace NonlinearBKNMorphism.Coupling.Global.FiberComoment

open Filter VectorField Sections Bundle
open scoped Manifold ContDiff Topology

universe u v w z

section General
variable {B V : Type u} {X : Type v} {S : Type w}
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace X] [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ,B × V) ∞ X]
    [TopologicalSpace S] [ChartedSpace B S] [IsManifold 𝓘(ℝ,B) ∞ S] {f : X → S}

/-- Parallelism tested on every germ of a smooth vector field on the base. -/
def ParallelField (M : FiberComoment B V f) (H : RealConnection B V f) : Prop :=
  ∀ r A, M.Admissible A r → ∀ (v : (s : S) → TangentSpace 𝓘(ℝ,B) s) (x : X),
    ContMDiffAt 𝓘(ℝ,B) (𝓘(ℝ,B).prod 𝓘(ℝ,B)) ∞
      (fun s => (⟨s,v s⟩ : TangentBundle 𝓘(ℝ,B) S)) (f x) →
    f x ∈ (chartAt B r).source →
    let T := fun y => H.lift y (v (f y))
    let Z := mlieBracket 𝓘(ℝ,B × V) T A
    along f Z (f x) ∈ M.space (f x) ∧ D (B × V) ℝ (M.value A) x (T x) = M.value Z x

private theorem smooth_base_axis (r s : S) (hs : s ∈ (chartAt B r).source) (a : B) :
    ContMDiffAt 𝓘(ℝ,B) (𝓘(ℝ,B).prod 𝓘(ℝ,B)) ∞
      (fun y => (⟨y,baseAxis (B := B) r a y⟩ : TangentBundle 𝓘(ℝ,B) S)) s := by
  let c := chartAt B r
  have hf : ContMDiffAt 𝓘(ℝ,B) 𝓘(ℝ,B) ∞ c s :=
    contMDiffOn_chart.contMDiffAt (c.open_source.mem_nhds hs)
  have hb : ContMDiffAt 𝓘(ℝ,B) 𝓘(ℝ,B) ∞ c.symm (c s) :=
    contMDiffOn_chart_symm.contMDiffAt (c.open_target.mem_nhds (c.map_source hs))
  have h : ContMDiffAt 𝓘(ℝ,B) (𝓘(ℝ,B).prod 𝓘(ℝ,B)) ∞
      (fun y => (⟨c y,a⟩ : TangentBundle 𝓘(ℝ,B) B)) s := by
    refine contMDiffAt_totalSpace_iff.mpr ⟨hf,?_⟩
    simp only [trivializationAt_model_space_apply]
    exact contMDiffAt_const
  apply ((hb.contMDiffAt_tangentMap (X := ⟨c s,a⟩) (m := ∞) (by simp)).comp s h).congr_of_eventuallyEq
  filter_upwards [c.open_source.eventually_mem hs] with y hy
  exact congrArg (fun t => (⟨t,baseAxis (B := B) r a y⟩ : TangentBundle 𝓘(ℝ,B) S)) (c.left_inv hy).symm

theorem ParallelField.parallel {M : FiberComoment B V f} {H : RealConnection B V f}
    (h : M.ParallelField H) : M.Parallel H := by
  intro r a A ha x hx
  exact h r A ha (fun y => baseAxis (B := B) r a y) x (smooth_base_axis r _ hx a) hx

end General

open NzLean.ComplexGeometry.Definition21 NzLean.DifferentialGeometry.Bundle214

variable {B V : Type u} {X : Type v} {S : Type w} {Y : Type z}
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
    [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ,B × V) ∞ X]
    [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
    [ChartedSpace B S] [IsManifold 𝓘(ℂ,B) 1 S]
    [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
    [ChartedSpace V Y] [IsManifold 𝓘(ℝ,V) ∞ Y]
    {P : ComplexFiberBundleOver B V X S Y} {H : RealConnection B V P.f}
    {M : FiberComoment B V P.f} {r : S} {x : X}
    {A : (y : X) → TangentSpace 𝓘(ℝ,B × V) y} {v : (s : S) → TangentSpace 𝓘(ℝ,B) s}

local instance parallelFieldBase : IsManifold 𝓘(ℝ,B) ∞ S := Graphs.realBaseSmooth B S
local instance parallelFieldRank : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B

/-- The bracket with an admissible vertical field can be computed by
freezing the coordinate components of the base field along this fiber. -/
theorem bracket_along (H : RealConnection B V P.f) (ha : M.Admissible A r)
    (hv : ContMDiffAt 𝓘(ℝ,B) (𝓘(ℝ,B).prod 𝓘(ℝ,B)) ∞
      (fun s => (⟨s,v s⟩ : TangentBundle 𝓘(ℝ,B) S)) (P.f x))
    (hx : P.f x ∈ (chartAt B r).source) :
    along P.f (mlieBracket 𝓘(ℝ,B × V) (fun y => H.lift y (v (P.f y))) A) (P.f x) =
      along P.f (mlieBracket 𝓘(ℝ,B × V) (horizontalAxis H r
        (D B B (chartAt B r) (P.f x) (v (P.f x)))) A) (P.f x) := by
  let c := chartAt B r
  let u (s : S) := D B B c s (v s)
  let W (y : X) : B →ₗ[ℝ] TangentSpace 𝓘(ℝ,B × V) y :=
    (H.lift y).comp (D B B c.symm (c (P.f y))).toLinearMap
  let T := fun y => H.lift y (v (P.f y))
  have hc : ContMDiffAt 𝓘(ℝ,B) 𝓘(ℝ,B) ∞ c (P.f x) :=
    contMDiffOn_chart.contMDiffAt (c.open_source.mem_nhds hx)
  have hu : ContMDiffAt 𝓘(ℝ,B) 𝓘(ℝ,B) ∞ u (P.f x) := by
    have ht := hc.contMDiffAt_tangentMap (X := ⟨P.f x,v (P.f x)⟩) (m := ∞) (by simp)
    have h := ht.comp (f := fun s => (⟨s,v s⟩ : TangentBundle 𝓘(ℝ,B) S)) (P.f x) hv
    simpa only [trivializationAt_model_space_apply] using! (contMDiffAt_totalSpace_iff.mp h).2
  funext y
  have hy : P.f y.val ∈ c.source := by rw [y.property]; exact hx
  have hsu : ContMDiffAt 𝓘(ℝ,B) 𝓘(ℝ,B) ∞ u (P.f y.val) := by rw [y.property]; exact hu
  have hw (a : B) : ContMDiffAt 𝓘(ℝ,B × V) (𝓘(ℝ,B × V).prod 𝓘(ℝ,B × V)) ∞
      (fun z => (⟨z,W z a⟩ : TangentBundle 𝓘(ℝ,B × V) X)) y.val :=
    horizontal_smooth (P := P) (K := H) (r := r) hy a
  have germ : T =ᶠ[𝓝 y.val] fun z => W z ((u ∘ P.f) z) := by
    filter_upwards [(P.smooth y.val).continuousAt.eventually (c.open_source.eventually_mem hy)]
      with z hz
    exact congrArg (H.lift z) (Bochner.MetricTensor.chartInverse_forward c
      contMDiffOn_chart contMDiffOn_chart_symm (P.f z) hz (v (P.f z))).symm
  have va : D (B × V) B P.f y.val (A y.val) = 0 :=
    M.vertical _ _ (ha y.val hy).2 ⟨y.val,rfl⟩
  have zero : mvfderiv 𝓘(ℝ,B × V) (u ∘ P.f) y.val (A y.val) = 0 := by
    have he := mfderiv_comp y.val (hsu.mdifferentiableAt (by simp))
      ((P.smooth y.val).mdifferentiableAt (by simp))
    exact (DFunLike.congr_fun he (A y.val)).trans
      ((congrArg (D B B u (P.f y.val)) va).trans (map_zero _))
  have e := (Filter.EventuallyEq.rfl (f := A)).mlieBracket_vectorField_eq germ
  have e' := e.trans (bracket_variable A W hw (hsu.comp y.val (P.smooth y.val)))
  rw [zero, map_zero, zero_add, Function.comp_apply, y.property] at e'
  change mlieBracket 𝓘(ℝ,B × V) T A y.val =
    mlieBracket 𝓘(ℝ,B × V) (fun z => W z (u (P.f x))) A y.val
  rw [mlieBracket_swap_apply (V := T), mlieBracket_swap_apply (W := A)]
  exact congrArg Neg.neg e'

/-- Coordinate parallelism gives the full comoment identity for a
smooth base field while retaining membership of the bracket in the domain. -/
theorem Parallel.field (par : M.Parallel H) (ha : M.Admissible A r)
    (hv : ContMDiffAt 𝓘(ℝ,B) (𝓘(ℝ,B).prod 𝓘(ℝ,B)) ∞
      (fun s => (⟨s,v s⟩ : TangentBundle 𝓘(ℝ,B) S)) (P.f x))
    (hx : P.f x ∈ (chartAt B r).source) :
    let T := fun y => H.lift y (v (P.f y))
    let Z := mlieBracket 𝓘(ℝ,B × V) T A
    along P.f Z (P.f x) ∈ M.space (P.f x) ∧
      D (B × V) ℝ (M.value A) x (T x) = M.value Z x := by
  let a := D B B (chartAt B r) (P.f x) (v (P.f x))
  let T := fun y => H.lift y (v (P.f y))
  let Z := mlieBracket 𝓘(ℝ,B × V) T A
  let Z₀ := mlieBracket 𝓘(ℝ,B × V) (horizontalAxis H r a) A
  have he : along P.f Z (P.f x) = along P.f Z₀ (P.f x) := bracket_along (P := P) H ha hv hx
  have h₀ := par r a A ha x hx
  have hm : along P.f Z (P.f x) ∈ M.space (P.f x) := he.symm ▸ h₀.1
  have ht : T x = horizontalAxis H r a x :=
    congrArg (H.lift x) (Bochner.MetricTensor.chartInverse_forward (chartAt B r)
      contMDiffOn_chart contMDiffOn_chart_symm (P.f x) hx (v (P.f x))).symm
  refine ⟨hm,?_⟩
  change D (B × V) ℝ (M.value A) x (T x) = M.value Z x
  rw [ht,h₀.2,M.value_eq Z hm,M.value_eq Z₀ h₀.1]
  exact congrArg (M.μ x) (Subtype.ext he.symm)

theorem parallel_iff_field : M.Parallel H ↔ M.ParallelField H :=
  ⟨fun h _ _ ha _ _ hv hx => h.field (P := P) ha hv hx, ParallelField.parallel⟩

end NonlinearBKNMorphism.Coupling.Global.FiberComoment
