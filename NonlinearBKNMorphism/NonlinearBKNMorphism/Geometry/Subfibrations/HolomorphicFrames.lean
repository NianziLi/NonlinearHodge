import NonlinearBKNMorphism.Geometry.Subfibrations.AdaptedTransition
import NonlinearBKNMorphism.Geometry.Subfibrations.HolomorphicRegularity
import NonlinearBKNMorphism.Geometry.Correspondence.SmoothChartJ
import NonlinearBKNMorphism.Geometry.Graphs.InducedAtlas

/-! Derivatives of adapted complex coordinate expressions on their full domains. -/

noncomputable section
open Set Filter NonlinearHodge.PaperGeometry
open scoped Manifold ContDiff Topology

namespace NonlinearBKNMorphism.Subfibrations.Adapted

open Graphs.ComplexCoordinates

variable {D A E G X Z : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedSpace ℂ G] [IsScalarTower ℝ ℂ G]
  [TopologicalSpace X] [ChartedSpace D X] [TopologicalSpace Z] [ChartedSpace A Z]
  {J : X → D →ₗ[ℝ] D} {K : Z → A →ₗ[ℝ] A}

def standardJ (D X : Type*) [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedSpace ℂ D] [IsScalarTower ℝ ℂ D] (_ : X) : D →ₗ[ℝ] D :=
  ((Complex.I • ContinuousLinearMap.id ℂ D).restrictScalars ℝ).toLinearMap

section Preferred

variable [NormedSpace ℂ D] [IsScalarTower ℝ ℂ D] [FiniteDimensional ℂ D]
  [IsManifold 𝓘(ℂ,D) 1 X]

def preferred (D : Type*) {X : Type*}
    [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedSpace ℂ D] [IsScalarTower ℝ ℂ D]
    [FiniteDimensional ℂ D] [TopologicalSpace X] [ChartedSpace D X]
    [IsManifold 𝓘(ℂ,D) 1 X] (x : X) : Chart (standardJ D X) D := by
  let _ := Graphs.realBaseSmooth D X
  exact ⟨chartAt D x,fun y hy =>
    (contMDiffOn_chart.contMDiffAt ((chartAt D x).open_source.mem_nhds hy)).of_le (show (1 : ℕ∞ω) ≤ ∞ by simp),
    fun z hz =>
    (contMDiffOn_chart_symm.contMDiffAt ((chartAt D x).open_target.mem_nhds hz)).of_le
      (show (1 : ℕ∞ω) ≤ ∞ by simp), Bochner.FiberBlocks.chartAt_deriv_I x⟩

omit [NormedSpace ℝ D] [IsScalarTower ℝ ℂ D] in
theorem preferred_smooth (i x : X) (hx : x ∈ (chartAt D i).source) :
    ContMDiffAt 𝓘(ℂ,D) 𝓘(ℂ,D) ∞ (chartAt D i) x := by
  let _ := complexAtlasSmooth D X
  exact contMDiffOn_chart.contMDiffAt ((chartAt D i).open_source.mem_nhds hx)

end Preferred

variable (c : Chart J E) (e : Chart K G)
    {f : X → Z} (hf : MDifferentiable 𝓘(ℝ,D) 𝓘(ℝ,A) f)
    (hJ : ∀ x v, realD D A f x (J x v) = K (f x) (realD D A f x v))

include hf hJ in
theorem chart_deriv {x : X} (hc : x ∈ c.e.source) (he : f x ∈ e.e.source) (v : E) :
    fderiv ℂ (e.e ∘ f ∘ c.e.symm) (c.e x) v =
      realD A G e.e (f x) (realD D A f x (realD E D c.e.symm (c.e x) v)) := by
  have hz : f (c.e.symm (c.e x)) ∈ e.e.source := by rwa [c.e.left_inv hc]
  have hd := c.holomorphic e (c.e.map_source hc) hz (hf _) (hJ _)
  have h₁ := (c.inverse _ (c.e.map_source hc)).mdifferentiableAt one_ne_zero
  have h₂ := (e.forward _ hz).mdifferentiableAt one_ne_zero
  change (fderiv ℂ (e.e ∘ f ∘ c.e.symm) (c.e x)).restrictScalars ℝ v = _
  rw [← (hd.hasFDerivAt.restrictScalars ℝ).fderiv,← realD_model,
    realD_comp (c.e x) (f := f ∘ c.e.symm) h₂ ((hf _).comp _ h₁),
    realD_comp (c.e x) (hf _) h₁]
  simp only [ContinuousLinearMap.comp_apply,Function.comp_apply,c.e.left_inv hc]

variable [FiniteDimensional ℂ E] [FiniteDimensional ℂ G]

include hf hJ in
theorem chart_smooth {x : X} (hc : x ∈ c.e.source) (he : f x ∈ e.e.source) :
    ContDiffAt ℂ ∞ (e.e ∘ f ∘ c.e.symm) (c.e x) := by
  let _ := FiniteDimensional.completeSpace ℂ E
  let _ := FiniteDimensional.completeSpace ℂ G
  let U := c.e.target ∩ c.e.symm ⁻¹' (f ⁻¹' e.e.source)
  have hu : IsOpen U := c.e.symm.isOpen_inter_preimage
    (e.e.open_source.preimage hf.continuous)
  have hx : c.e x ∈ U :=
    ⟨c.e.map_source hc,show f (c.e.symm (c.e x)) ∈ e.e.source by rwa [c.e.left_inv hc]⟩
  have hd : DifferentiableOn ℂ (e.e ∘ f ∘ c.e.symm) U := fun z hz =>
    (c.holomorphic e (f := f) hz.1 hz.2 (hf _) (hJ _)).differentiableWithinAt
  exact ((MultiComplexRegularity.differentiableOn_analyticOnNhd hu hd).contDiffOn
    hu.uniqueDiffOn).contDiffAt (hu.mem_nhds hx)

omit [FiniteDimensional ℂ E] in
include hf hJ in
theorem chart_map [NormedSpace ℂ D] [IsScalarTower ℝ ℂ D] [FiniteDimensional ℂ D]
    [IsManifold 𝓘(ℂ,D) 1 X] (hs : J = standardJ D X) {x : X} (he : f x ∈ e.e.source) :
    ContMDiffAt 𝓘(ℂ,D) 𝓘(ℂ,G) ∞ (e.e ∘ f) x := by
  subst J
  have hc : x ∈ (chartAt D x).source := mem_chart_source _ _
  have h := chart_smooth (preferred D x) e hf hJ hc he
  apply (h.comp_contMDiffAt (preferred_smooth x x hc)).congr_of_eventuallyEq
  filter_upwards [(chartAt D x).open_source.mem_nhds hc] with t ht
  simp [preferred,(chartAt D x).left_inv ht]

end NonlinearBKNMorphism.Subfibrations.Adapted
