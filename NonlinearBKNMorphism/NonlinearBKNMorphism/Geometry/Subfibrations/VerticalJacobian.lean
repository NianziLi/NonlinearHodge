import NonlinearBKNMorphism.Geometry.Graphs.HiggsChange

/-!
# Holomorphic Jacobians in adapted charts

The complex derivative in any two adapted charts reads the original
real differential. In product charts its vertical block varies
holomorphically in both base and fiber variables.
-/

noncomputable section

namespace NonlinearBKNMorphism.Subfibrations.VerticalAtlas

open Filter NonlinearHodge.PaperGeometry Graphs Graphs.ComplexCoordinates
open scoped Manifold ContDiff Topology
open private HiggsTensor.smooth_of_hol from NonlinearBKNMorphism.Geometry.Graphs.HiggsChange

variable {D A X Z : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup A] [NormedSpace ℝ A]
  [TopologicalSpace X] [ChartedSpace D X] [TopologicalSpace Z] [ChartedSpace A Z]
  {J : X → D →ₗ[ℝ] D} {K : Z → A →ₗ[ℝ] A}
  {f : X → Z}
  (hf : MDifferentiable 𝓘(ℝ,D) 𝓘(ℝ,A) f)
  (h : ∀ x v, realD D A f x (J x v) = K (f x) (realD D A f x v))

section
variable {E G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedSpace ℂ G] [IsScalarTower ℝ ℂ G]

include hf h in
theorem read_derivative (c : Chart J E) (d : Chart K G) {x : X}
    (hx : x ∈ c.e.source) (hz : f x ∈ d.e.source) (v : D) :
    fderiv ℂ (d.e ∘ f ∘ c.e.symm) (c.e x) (realD D E c.e x v) =
      realD A G d.e (f x) (realD D A f x v) := by
  have hy := c.e.map_source hx
  have hz' : f (c.e.symm (c.e x)) ∈ d.e.source := by rwa [c.e.left_inv hx]
  have hd := c.holomorphic d hy hz' (hf _) (h _)
  have hr := (hd.hasFDerivAt.restrictScalars ℝ).fderiv
  have hu := (c.inverse _ hy).mdifferentiableAt one_ne_zero
  have hv := (d.forward _ hz').mdifferentiableAt one_ne_zero
  refine (DFunLike.congr_fun hr.symm (realD D E c.e x v)).trans ?_
  rw [← realD_model, realD_comp (c.e x) hv ((hf _).comp (c.e x) hu),
    realD_comp (c.e x) (hf _) hu]
  simp only [ContinuousLinearMap.comp_apply, Function.comp_apply, c.e.left_inv hx, c.left hx v]

variable [FiniteDimensional ℂ E] [FiniteDimensional ℂ G]

include hf h in
theorem smooth_rep (c : Chart J E) (d : Chart K G) {x : X}
    (hx : x ∈ c.e.source) (hz : f x ∈ d.e.source) :
    ContDiffAt ℂ ∞ (d.e ∘ f ∘ c.e.symm) (c.e x) := by
  have hy := c.e.map_source hx
  have hz' : f (c.e.symm (c.e x)) ∈ d.e.source := by rwa [c.e.left_inv hx]
  apply HiggsTensor.smooth_of_hol
  filter_upwards [c.e.open_target.eventually_mem hy,
    (c.e.symm.continuousAt hy).eventually
      ((hf _).continuousAt.eventually (d.e.open_source.eventually_mem hz'))] with y h₁ h₂
  exact c.holomorphic d h₁ h₂ (hf _) (h _)

theorem manifold (C : Cover J E) : letI := C.charts
    IsManifold 𝓘(ℂ,E) ∞ X := by
  let _ := C.charts
  let _ := FiniteDimensional.completeSpace ℂ E
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨i,rfl⟩ ⟨j,rfl⟩
  have ho := ((C.atPoint i).e.symm.trans (C.atPoint j).e).open_source
  have hd := ((C.atPoint i).transition (C.atPoint j)).differentiableOn one_ne_zero
  exact (MultiComplexRegularity.differentiableOn_contDiffOn_complex ho hd).mono fun _ hz => hz.1

include hf h in
theorem smooth (C : Cover J E) (T : Cover K G) :
    letI := C.charts
    letI := T.charts
    ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,G) ∞ f := by
  let _ := C.charts
  let _ := T.charts
  intro x
  rw [contMDiffAt_iff]
  exact ⟨(hf x).continuousAt,(smooth_rep hf h (C.atPoint x) (T.atPoint (f x))
    (C.mem x) (T.mem _)).contDiffWithinAt⟩
end

variable {B L V : Type*}
  [NormedAddCommGroup B] [NormedSpace ℂ B]
  [NormedAddCommGroup L] [NormedSpace ℂ L]
  [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- The fiber-to-fiber block of the coordinate Jacobian. -/
def block (c : Chart J (B × V)) (d : Chart K (L × V)) (f : X → Z) (x : X) :
    V →L[ℂ] V :=
  (ContinuousLinearMap.snd ℂ L V).comp
    ((fderiv ℂ (d.e ∘ f ∘ c.e.symm) (c.e x)).comp (ContinuousLinearMap.inr ℂ B V))

include hf h in
theorem read_block (c : Chart J (B × V)) (d : Chart K (L × V))
    {x : X} (hx : x ∈ c.e.source) (hz : f x ∈ d.e.source) {v : D} {a b : V}
    (ha : realD D (B × V) c.e x v = (0,a))
    (hb : realD A (L × V) d.e (f x) (realD D A f x v) = (0,b)) :
    block c d f x a = b := by
  have e := read_derivative hf h c d hx hz v
  rw [ha,hb] at e
  exact congrArg Prod.snd e

include hf h in
theorem smooth_block [FiniteDimensional ℂ B] [FiniteDimensional ℂ L] [FiniteDimensional ℂ V]
    (C : Cover J (B × V)) (i : X) (d : Chart K (L × V))
    {x : X} (hx : x ∈ (C.atPoint i).e.source) (hz : f x ∈ d.e.source) :
    letI := C.charts
    ContMDiffAt 𝓘(ℂ,B × V) 𝓘(ℂ,V →L[ℂ] V) ∞ (block (C.atPoint i) d f) x := by
  let _ := C.charts
  let _ := manifold C
  let c := C.atPoint i
  have hd := smooth_rep hf h c d hx hz
  have hg : ContDiffAt ℂ ∞ (fun y => (ContinuousLinearMap.snd ℂ L V).comp
      ((fderiv ℂ (d.e ∘ f ∘ c.e.symm) y).comp (ContinuousLinearMap.inr ℂ B V))) (c.e x) :=
    contDiffAt_const.clm_comp ((hd.fderiv_right (m := ∞) (by simp)).clm_comp contDiffAt_const)
  have hc : ContMDiffAt 𝓘(ℂ,B × V) 𝓘(ℂ,B × V) ∞ (chartAt (B × V) i) x :=
    contMDiffOn_chart.contMDiffAt (c.e.open_source.mem_nhds hx)
  exact hg.comp_contMDiffAt hc

end NonlinearBKNMorphism.Subfibrations.VerticalAtlas

