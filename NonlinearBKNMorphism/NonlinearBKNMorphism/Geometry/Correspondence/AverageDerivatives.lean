import NonlinearBKNMorphism.Geometry.Correspondence.AverageBounds
import NonlinearBKNMorphism.Geometry.Correspondence.AverageRegularity
import NonlinearBKNMorphism.Analysis.Vanishing.ScalarEnergy

/-!
# Antilinear differentials of smooth averages

The antilinear projection is continuous and real linear on the space of
differentials. It therefore commutes with the average of the differential.
-/

noncomputable section

open Filter Set Metric MeasureTheory
open scoped ContDiff Topology Pointwise

namespace NonlinearBKNMorphism.Vanishing.Scalar

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [IsScalarTower ℝ ℂ E]

/-- The antilinear projection as a continuous real linear operator. -/
def barPartCLM : (E →L[ℝ] ℂ) →L[ℝ] (E →L[ℝ] ℂ) :=
  (2 : ℝ)⁻¹ • (ContinuousLinearMap.id ℝ (E →L[ℝ] ℂ) +
    Complex.I • (ContinuousLinearMap.compL ℝ E E ℂ).flip
      ((Complex.I • ContinuousLinearMap.id ℂ E).restrictScalars ℝ))

theorem barPartCLM_apply (L : E →L[ℝ] ℂ) : barPartCLM L = barPart L := rfl

end NonlinearBKNMorphism.Vanishing.Scalar

namespace NonlinearBKNMorphism.ProjectiveMonodromy

open Vanishing.Scalar

namespace AveragingKernel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [IsScalarTower ℝ ℂ E] [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {r : ℝ} (k : AveragingKernel μ r)
    {K : Set E} {g : E → ℂ}

local instance finiteRealBar : FiniteDimensional ℝ E := Module.Finite.trans (R := ℝ) ℂ E

theorem bar_fderiv_avg (hr : 0 < r) (h : ∀ y ∈ K + closedBall 0 r, ContDiffAt ℝ 1 g y)
    {x : E} (hx : x ∈ K) :
    barPart (fderiv ℝ (k.avg g) x) = ∫ w, k.φ w • barPart (fderiv ℝ g (x + w)) ∂μ := by
  let G (w : E) := k.φ w • fderiv ℝ g (x + w)
  have hG : ContinuousOn G (closedBall 0 (r / 2)) := by
    apply k.smooth.continuous.continuousOn.smul
    intro w hw
    have hz : x + w ∈ K + closedBall 0 r :=
      ⟨x,hx,w,closedBall_subset_closedBall (half_le_self hr.le) hw,rfl⟩
    have hc := ((h _ hz).fderiv_right (m := 0) (by simp)).continuousAt
    exact (hc.comp (continuousAt_const.add continuousAt_id)).continuousWithinAt
  have hi := hG.integrableOn_compact (μ := μ) (isCompact_closedBall _ _)
  rw [k.fderiv_avg hr h hx,k.integral_eq_ball (fderiv ℝ g),
    k.integral_eq_ball (fun z => barPart (fderiv ℝ g z)), ← barPartCLM_apply,
    ← barPartCLM.integral_comp_comm hi]
  simp only [G,map_smul,barPartCLM_apply]

theorem norm_bar_le (hr : 0 < r) (hK : IsCompact K)
    (h : ∀ y ∈ K + closedBall 0 r, ContDiffAt ℝ 1 g y) {x : E} (hx : x ∈ K) :
    ‖barPart (fderiv ℝ (k.avg g) x)‖ ≤
      k.bound * ∫ z in K + closedBall 0 r, ‖barPart (fderiv ℝ g z)‖ ∂μ := by
  rw [k.bar_fderiv_avg hr h hx]
  refine k.norm_integral_le (G := fun z => barPart (fderiv ℝ g z)) hr hK ?_ hx
  intro z hz
  have hc := ((h _ hz).fderiv_right (m := 0) (by simp)).continuousAt
  exact (barPartCLM.continuous.continuousAt.comp hc).continuousWithinAt

end AveragingKernel

end NonlinearBKNMorphism.ProjectiveMonodromy
