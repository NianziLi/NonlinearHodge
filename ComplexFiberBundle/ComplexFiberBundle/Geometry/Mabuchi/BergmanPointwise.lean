import ComplexFiberBundle.Geometry.Mabuchi.BergmanInnerWeight
import ComplexFiberBundle.Geometry.Mabuchi.BergmanWeightDomain
import ComplexFiberBundle.Geometry.Mabuchi.BergmanLimits

noncomputable section
open Set Filter Metric Topology
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open ComplexFiberBundle.Geometry.KahlerFibrations.CscK
open Complex (I)

namespace ComplexFiberBundle.Geometry.Mabuchi.Bergman

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

open MeasureTheory

/-- At a point of second spatial differentiability the rescaled kernel
has a limit given by the weighted disk integral of the Levi model. -/
theorem familyWeight_kernel_limit {n : ℕ} {z : Coord n} {r R : ℝ}
    {φ : ℝ × Coord n → ℝ} {p : ℝ × Coord n} {D : Set (Coord n)}
    (hr : 0 < r) (hR : 1 ≤ R)
    (hc : ContinuousOn φ (Icc (0:ℝ) 1 ×ˢ closedBall z (2*r)))
    (hp : p ∈ Icc (0:ℝ) 1 ×ˢ closedBall z r)
    (hD : D ∈ 𝓝 p.2) (hd : DifferentiableOn ℝ (fun w => φ (p.1,w)) D)
    (hx : DifferentiableAt ℝ (fderiv ℝ (fun w => φ (p.1,w))) p.2)
    {C : ℝ} (hC : 0 < C) :
    Tendsto (fun N : ℕ =>
      Real.exp ((logKernel (familyWeight R N φ p) + Real.log C) - (N:ℝ)^2*φ p)) atTop
      (𝓝 (C / (∫ w in disk n R, Real.exp (-(curv (fun z => φ (p.1,z)) p.2 w (I • w) / 2))))) := by
  let f := fun w => φ (p.1,w)
  let H := fun w => curv f p.2 w (I • w) / 2
  let F := fun (N : ℕ) (w : Coord n) => φ (p.1,p.2 + (N:ℝ)⁻¹ • w)
  let χ := fun N => familyWeight R N φ p
  have hk : IsCompact (Icc (0:ℝ) 1 ×ˢ closedBall z (2*r)) :=
    isCompact_Icc.prod (isCompact_closedBall _ _)
  obtain ⟨M,hM⟩ := hk.bddAbove_image hc.abs
  have hb (q) (hq : q ∈ Icc (0:ℝ) 1 ×ˢ closedBall z (2*r)) : |φ q| ≤ M :=
    hM (mem_image_of_mem _ hq)
  have hF : ∀ᶠ N : ℕ in atTop, ∀ w ∈ closedBall (0 : Coord n) (R+2), |F N w| ≤ M := by
    filter_upwards [domain_scale R hr] with N hn w hw
    exact hb _ (domain_point hr hn hp hw)
  have hχ : ∀ᶠ N : ℕ in atTop, Continuous (χ N) :=
    (familyWeight_continuous hr hR hc hb).mono fun _ h => h p hp
  have hl : ∀ᶠ N : ℕ in atTop, ∀ w, (N:ℝ)^4 * (radiusSq w - R^2) ≤ χ N w :=
    Eventually.of_forall fun N w => cutoff_ge R N (F N) w
  obtain ⟨P,hP,h0,⟨B,_,hB⟩,ht⟩ := exists_taylorPhase hD hd hx
  have hI : Continuous (fun w : Coord n => I • w) := (continuous_id : Continuous (id : Coord n → Coord n)).const_smul I
  have hH : Continuous H := ((curv f p.2).continuous.clm_apply hI).div_const 2
  obtain ⟨⟨L,hL⟩,hu⟩ :=
    inner_weight_limit (P := P) (c := φ p) hF hH (ht (R+2))
  exact kernel_limit (B := B) (M := L) (c := φ p) (χ := χ) hR hP h0 hχ hl
    (Eventually.of_forall hB) hL hH (curv_phase_invariant f p.2) hu hC

end ComplexFiberBundle.Geometry.Mabuchi.Bergman
end
