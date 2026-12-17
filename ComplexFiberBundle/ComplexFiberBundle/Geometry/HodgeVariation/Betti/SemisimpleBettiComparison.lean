import ComplexFiberBundle.Geometry.HodgeVariation.Dolbeault.SemisimpleFramedComparison
import ComplexFiberBundle.Geometry.Hitchin.Moduli.HitchinSemisimpleBetti

/-! # The relative comparison in Betti invariant coordinates -/

noncomputable section

open Filter
open scoped Manifold Topology ContDiff

namespace NonlinearHodge.PaperGeometry.SemisimpleEnergy

open RelativeHolonomy

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {E B V X S W C ι : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace S] [ChartedSpace B S]
  [TopologicalSpace W] [ChartedSpace V W]
  [NormedAddCommGroup C] [NormedSpace ℝ C] [CompleteSpace C]
  [Fintype ι] [DecidableEq ι]

local notation "IX" => 𝓘(ℝ,E)
local notation "IB" => 𝓘(ℝ,B)
local notation "IF" => 𝓘(ℝ,V)
local notation "IP" => ModelWithCorners.prod IB IF
local notation "Mat" => Matrix ι ι ℂ

/-- In a smooth Betti chart the coordinate change from regular invariants
has a local analytic extension. The chart identity relates framed
parallel transport to the actual relative comparison homeomorphism. -/
structure InvariantBettiComparisonAt
    (F : X ≃ₜ S × W) (x : X) (H : Subgroup Matˣ) (g : ℕ) (C : Type*)
    [NormedAddCommGroup C] [NormedSpace ℝ C] [CompleteSpace C] where
  base : E → B
  base_analytic : AnalyticAt ℝ base (chartAt E x x)
  connection : E → C
  connection_analytic : AnalyticAt ℝ connection (chartAt E x x)
  representation : E → RepresentedSurface (A := Mat) g H
  loops : Fin g × Bool → List (C →L[ℝ] C(Time, Mat))
  framing : ∀ j, (fun t => ((representation t).val j).val.val) =ᶠ[𝓝 (chartAt E x x)]
    fun t => pathTransport ((loops j).map fun restrict => restrict (connection t))
  coordinateCount : ℕ
  invariantCoordinates : Fin coordinateCount → subgroupSurfaceInvariantAlgebra (ι := ι) H g
  chartExtension : (Fin coordinateCount → ℂ) → V
  chartExtension_analytic : AnalyticAt ℝ chartExtension (fun i =>
    subgroupSurfaceBettiPoint (ι := ι) (representation (chartAt E x x)) (invariantCoordinates i))
  chart_eq : (chartAt (ModelProd B V) (F x) ∘ F ∘ (chartAt E x).symm) =ᶠ[𝓝 (chartAt E x x)]
    fun t => (base t,chartExtension (fun i => subgroupSurfaceBettiPoint (ι := ι) (representation t)
      (invariantCoordinates i)))

omit [FiniteDimensional ℝ E] in
/-- The framed analytic family yields analyticity of the relative
comparison in charts obtained from the Betti invariant algebra. -/
theorem InvariantBettiComparisonAt.contMDiffAt
    {F : X ≃ₜ S × W} {x : X} {H : Subgroup Matˣ} {g : ℕ}
    (d : InvariantBettiComparisonAt (E := E) (B := B) (V := V) F x H g C) : ContMDiffAt IX IP ω F x := by
  have analyticValues : AnalyticAt ℝ (fun t i =>
      subgroupSurfaceBettiPoint (ι := ι) (d.representation t) (d.invariantCoordinates i)) (chartAt E x x) :=
    AnalyticAt.pi fun i => analyticAt_subgroupSurfaceBettiPoint_apply_of_framedTransport
      (ι := ι) d.representation d.loops d.connection_analytic d.framing (d.invariantCoordinates i)
  exact contMDiffAt_of_analytic_comparison_chart d.base_analytic
    (d.chartExtension_analytic.comp analyticValues) d.chart_eq

/-- The relative homeomorphism of Lemma 6.31 has a real-analytic inverse
when its smooth Betti charts arise from framed monodromy, the base
projection is a submersion, and the fiber differential is invertible. -/
def analyticBundleComparison_of_invariantBettiMonodromy {H : Subgroup Matˣ} {g : ℕ}
    (f : X → S) (F : X ≃ₜ S × W) (over : ∀ x, (F x).1 = f x)
    (localData : ∀ x, InvariantBettiComparisonAt (E := E) (B := B) (V := V) F x H g C)
    (onto : ∀ x, Function.Surjective (mfderiv IX IB f x))
    (fiber : ∀ x, Function.Bijective (fun v : LinearMap.ker (mfderiv IX IB f x).toLinearMap =>
      (mfderiv IX IP F x v.val).2)) :
    Diffeomorph IX IP X (S × W) ω :=
  analyticBundleComparison f F over (fun x => (localData x).contMDiffAt) onto fiber

end NonlinearHodge.PaperGeometry.SemisimpleEnergy