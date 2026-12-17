import ComplexFiberBundle.Geometry.ChernConnections.ChernTangentGluing

/-! # The global tangent splitting specified by a compatible unitary atlas -/

noncomputable section
open Filter Complex TopologicalSpace
open scoped Manifold Topology ContDiff

namespace NonlinearHodge.PaperGeometry.ChernConnection

open ComplexConnections

variable {X S E B V ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V]
    [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace S] [ChartedSpace B S]
    {K : Submodule ℝ (V → V)} (direct : ∀ b : K, I • b.val ∈ K → b = 0)
    {f : X → S}

/-- Compatible unitary product charts carrying one prescribed Dolbeault operator. -/
structure TangentUnitaryAtlas (ι : Type*) (f : X → S) where
  charts : ι → RealProductChart f E B V
  chart_smooth : ∀ i, ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,B × V) ∞ (charts i).chart (charts i).chart.source
  chart_inverse_smooth : ∀ i, ContMDiffOn 𝓘(ℝ,B × V) 𝓘(ℝ,E) ∞
    (charts i).chart.symm (charts i).chart.target
  base_smooth : ∀ i, ContMDiffOn 𝓘(ℝ,B) 𝓘(ℝ,B) ∞ (charts i).base (charts i).base.source
  base_inverse_smooth : ∀ i, ContMDiffOn 𝓘(ℝ,B) 𝓘(ℝ,B) ∞ (charts i).base.symm (charts i).base.target
  covers : ∀ x, ∃ i, x ∈ (charts i).chart.source
  coeff : ι → OperatorCoefficients B K
  overlaps : ∀ i j x hi hj,
    Nonempty (UnitaryOverlap direct (charts i) (charts j) (coeff i) (coeff j) x hi hj)
  differentiable : MDifferentiable 𝓘(ℝ,E) 𝓘(ℝ,B) f

variable (A : TangentUnitaryAtlas (E := E) (B := B) direct ι f)

/-- The horizontal space is a splitting of the derivative in the actual tangent bundle. -/
def TangentUnitaryAtlas.horizontal (x : X) :
    TangentSpace 𝓘(ℝ,B) (f x) →ₗ[ℝ] TangentSpace 𝓘(ℝ,E) x :=
  let i := Classical.choose (A.covers x)
  (A.charts i).localHorizontal direct (A.coeff i) ⟨x,Classical.choose_spec (A.covers x)⟩

theorem TangentUnitaryAtlas.horizontal_eq_local (i : ι) (x : (A.charts i).chart.source) :
    A.horizontal direct x.val = (A.charts i).localHorizontal direct (A.coeff i) x := by
  let j := Classical.choose (A.covers x.val)
  have hj : x.val ∈ (A.charts j).chart.source := Classical.choose_spec (A.covers x.val)
  exact UnitaryOverlap.localHorizontal_agrees direct (A.charts i) A.differentiable
    (A.overlaps j i x.val hj x.property).some

theorem TangentUnitaryAtlas.horizontal_chart (i : ι) (x : (A.charts i).chart.source) (b : B) :
    (A.charts i).jac x (A.horizontal direct x.val b) =
      realProductLift direct (A.coeff i) ((A.charts i).chart x.val) ((A.charts i).baseJac x b) := by
  rw [A.horizontal_eq_local direct i x]
  exact ((A.charts i).jac x).apply_symm_apply _

theorem TangentUnitaryAtlas.horizontal_projects (x : X) (b : B) :
    mfderiv 𝓘(ℝ,E) 𝓘(ℝ,B) f x (A.horizontal direct x b) = b := by
  obtain ⟨i,hi⟩ := A.covers x
  rw [A.horizontal_eq_local direct i ⟨x,hi⟩]
  exact (A.charts i).localHorizontal_projects direct A.differentiable (A.coeff i) ⟨x,hi⟩ b

theorem TangentUnitaryAtlas.unique_horizontal :
    ∃! H : (x : X) → TangentSpace 𝓘(ℝ,B) (f x) →ₗ[ℝ] TangentSpace 𝓘(ℝ,E) x,
      ∀ i (x : (A.charts i).chart.source) b, (A.charts i).jac x (H x.val b) =
        realProductLift direct (A.coeff i) ((A.charts i).chart x.val) ((A.charts i).baseJac x b) := by
  refine ⟨A.horizontal direct, A.horizontal_chart direct, ?_⟩
  intro H h
  funext x
  ext b
  obtain ⟨i,hi⟩ := A.covers x
  exact ((A.charts i).jac ⟨x,hi⟩).injective
    ((h i ⟨x,hi⟩ b).trans (A.horizontal_chart direct i ⟨x,hi⟩ b).symm)

/-- Compatibility of charts in two atlases identifies their global tangent splittings. -/
theorem TangentUnitaryAtlas.horizontal_eq_of_cross_overlaps
    (A' : TangentUnitaryAtlas (E := E) (B := B) direct κ f)
    (cross : ∀ i j x hi hj, Nonempty (UnitaryOverlap direct (A.charts i) (A'.charts j)
      (A.coeff i) (A'.coeff j) x hi hj)) :
    A.horizontal direct = A'.horizontal direct := by
  funext x
  obtain ⟨i,hi⟩ := A.covers x
  obtain ⟨j,hj⟩ := A'.covers x
  rw [A.horizontal_eq_local direct i ⟨x,hi⟩, A'.horizontal_eq_local direct j ⟨x,hj⟩]
  exact UnitaryOverlap.localHorizontal_agrees direct (A'.charts j) A.differentiable (cross i j x hi hj).some

/-- Smoothness of a tangent-valued lift measured in the actual source and base
Jacobians of the atlas, with both the point and the tangent input varying. -/
def TangentUnitaryAtlas.ChartSmooth
    (H : (x : X) → TangentSpace 𝓘(ℝ,B) (f x) →ₗ[ℝ] TangentSpace 𝓘(ℝ,E) x) : Prop :=
  ∀ i, ∃ G : (B × V) × B → B × V,
    ContDiffOn ℝ ∞ G ((A.charts i).chart.target ×ˢ Set.univ) ∧
      ∀ (x : (A.charts i).chart.source) b,
        (A.charts i).jac x (H x.val b) = G ((A.charts i).chart x.val,(A.charts i).baseJac x b)

/-- It suffices to check smoothness of the vertical coefficient in each unitary chart. -/
theorem TangentUnitaryAtlas.horizontal_chartSmooth
    (h : ∀ i, ContDiffOn ℝ ∞
      (fun z : (B × V) × B => realHorizontalCoefficient K direct
        (fun s => spanValue (A.coeff i) s z.2) z.1) ((A.charts i).chart.target ×ˢ Set.univ)) :
    A.ChartSmooth direct (A.horizontal direct) := by
  intro i
  refine ⟨fun z => realProductLift direct (A.coeff i) z.1 z.2, ?_, A.horizontal_chart direct i⟩
  exact contDiffOn_snd.prodMk (h i)

end NonlinearHodge.PaperGeometry.ChernConnection
