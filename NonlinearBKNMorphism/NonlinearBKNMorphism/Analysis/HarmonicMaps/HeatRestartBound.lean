import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatFiniteDistance
import NonlinearBKNMorphism.Analysis.HarmonicMaps.HadamardSquaredDistanceHessian

noncomputable section
open Set Filter MeasureTheory Manifold
open scoped Manifold ContDiff Topology
open NonlinearHodge.PaperGeometry NonlinearHodge.PaperGeometry.Suspension
namespace ComplexFiberBundle.Analysis.HarmonicMaps.LiftedSource
open HeatFlow HeatFlow.Parabolic CompactRealFormMetricDescent
open Hadamard.GeodesicallyComplete

set_option maxHeartbeats 2400000
set_option maxSynthPendingDepth 6

section Restart
universe u
variable {X : ComplexManifold.{u}} {D : Type u} [TopologicalSpace D] {π : D → X.carrier}
  [NormedSpace ℝ X.model] [IsScalarTower ℝ ℂ X.model] [CompactSpace X.carrier]
  {Y F : Type*} [TopologicalSpace Y] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [ChartedSpace F Y] [IsManifold 𝓘(ℝ,F) ∞ Y] [FiniteDimensional ℝ F]
local instance restartBoundModelDim : FiniteDimensional ℝ X.model := FiniteDimensional.trans ℝ ℂ X.model

omit [CompactSpace X.carrier] in
private theorem scalarSliceContinuous {b : X.carrier × ℝ → ℝ} {a c : ℝ}
    (h : ∀ y, ScalarHeatPoint X c b y a) :
    Continuous (fun y : X.carrier => b (y,a)) := by
    rw [continuous_iff_continuousAt]
    intro x
    obtain ⟨w,Γ,e,hx,hd,_⟩ := h x
    let d := chartAt X.model w
    have h₁ : ContinuousAt (fun y : X.carrier => (d y,a)) x :=
      (d.continuousAt hx).prodMk continuousAt_const
    have h₂ : ContinuousAt (fun y : X.carrier => b (d.symm (d y),a)) x :=
      hd.continuousAt.comp (g := fun z : X.model × ℝ => b (d.symm z.1,z.2))
        (f := fun y : X.carrier => (d y,a)) h₁
    apply h₂.congr
    filter_upwards [d.open_source.mem_nhds hx] with y hy
    rw [d.left_inv hy]

/-- Both scalar quantities of a lifted solution are continuous on the compact base
at any time in its lifespan. -/
theorem heatSliceContinuous (hπ : IsCoveringMap π) (surj : Function.Surjective π)
    {g : D → Bil X.model} {h : Y → Bil F} :
    letI : ChartedSpace X.model D := liftedChartedSpace (S := X) hπ.isLocalHomeomorph
    letI := realManifold (S := X) hπ
    IsSmoothRiemannianMetric X.model g → Hadamard.NPC h →
    ∀ (T : ℝ) (u : D × ℝ → Y) (e q : X.carrier × ℝ → ℝ),
      MetricHeatFlowOn g h u (fun z => e (π z.1,z.2)) (fun z => q (π z.1,z.2)) (Ioo 0 T) →
      ∀ a ∈ Ioo 0 T, Continuous (fun y => e (y,a)) ∧ Continuous (fun y => q (y,a)) := by
  let : ChartedSpace X.model D := liftedChartedSpace (S := X) hπ.isLocalHomeomorph
  let : IsManifold 𝓘(ℝ,X.model) ∞ D := realManifold (S := X) hπ
  intro hg hn T u e q H a ha
  obtain ⟨_,_,hb⟩ := heatFiniteBochner (S := X) hπ surj hg hn
  exact ⟨scalarSliceContinuous (X := X) (fun y => (hb T u e q H y a ha).1),
    scalarSliceContinuous (X := X) (fun y => (hb T u e q H y a ha).2)⟩

private theorem compactScalarUpper {B : Type*} [TopologicalSpace B] [CompactSpace B]
    {f : B → ℝ} (hf : Continuous f) : ∃ M : ℝ, 0 ≤ M ∧ ∀ x, f x ≤ M := by
  obtain ⟨M,hM⟩ := isCompact_univ.bddAbove_image hf.continuousOn
  exact ⟨max M 0,le_max_right _ _,fun y =>
    (hM (mem_image_of_mem _ (mem_univ y))).trans (le_max_left _ _)⟩

/-- A single restart bound works for every solution sharing the same early
slice data, with arbitrary lifespan below the time horizon. -/
theorem heatRestartBound (hπ : IsCoveringMap π) (surj : Function.Surjective π)
    {g : D → Bil X.model} {h : Y → Bil F} :
    letI : ChartedSpace X.model D := liftedChartedSpace (S := X) hπ.isLocalHomeomorph
    letI := realManifold (S := X) hπ
    IsSmoothRiemannianMetric X.model g → Hadamard.NPC h →
    ∀ (A a : ℝ) (f : D → Y) (e₀ q₀ : X.carrier → ℝ),
      0 < a → Continuous e₀ → Continuous q₀ →
      ∃ R : ℝ, 0 ≤ R ∧ ∀ (T : ℝ) (u : D × ℝ → Y) (e q : X.carrier × ℝ → ℝ),
        T ≤ A →
        MetricHeatFlowOn g h u (fun z => e (π z.1,z.2)) (fun z => q (π z.1,z.2)) (Ioo 0 T) →
        (∀ x, u (x,a) = f x) → (∀ y, e (y,a) = e₀ y) → (∀ y, q (y,a) = q₀ y) →
        ∀ t ∈ Ico a T, (∀ y, e (y,t) ≤ R ∧ q (y,t) ≤ R) ∧
          (∀ x, distance h (u (x,t)) (f x) ≤ R) := by
  let : ChartedSpace X.model D := liftedChartedSpace (S := X) hπ.isLocalHomeomorph
  let : IsManifold 𝓘(ℝ,X.model) ∞ D := realManifold (S := X) hπ
  intro hg hn A a f e₀ q₀ ha he₀ hq₀
  obtain ⟨M,hM₀,hM⟩ := compactScalarUpper he₀
  obtain ⟨N,hN₀,hN⟩ := compactScalarUpper hq₀
  obtain ⟨k,hk,hk'⟩ := heatFiniteMaximum (X := X) hπ surj hg hn
  refine ⟨max (M * Real.exp (k*(A-a))) (max N (Real.sqrt N * (A-a))),
    hN₀.trans ((le_max_left _ _).trans (le_max_right _ _)),?_⟩
  intro T u e q hT H hf he hq t ht
  have hE (y) : e (y,a) ≤ M := (he y).le.trans (hM y)
  have hQ (y) : q (y,a) ≤ N := (hq y).le.trans (hN y)
  have htA := ht.2.le.trans hT
  constructor
  · intro y
    obtain ⟨h₁,h₂⟩ := hk' T u e q H a t M N ha ht.1 ht.2 hE hQ y
    refine ⟨h₁.trans (le_max_of_le_left ?_), h₂.trans (le_max_of_le_right (le_max_left _ _))⟩
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (sub_le_sub_right htA _) hk)) hM₀
  intro x
  rw [← hf x]
  have hd := heatFiniteDistance (X := X) hπ surj hg hn T u e q H a M N ha hE hQ t ht x
  exact (hd.trans (mul_le_mul_of_nonneg_left (sub_le_sub_right htA _)
    (Real.sqrt_nonneg _))).trans (le_max_of_le_right (le_max_right _ _))

end Restart

end ComplexFiberBundle.Analysis.HarmonicMaps.LiftedSource
end
