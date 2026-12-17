import ComplexFiberBundle.Geometry.Mabuchi.ShiftDerivatives
import ComplexFiberBundle.Geometry.Mabuchi.StripWeight
import ComplexFiberBundle.Geometry.Mabuchi.StripApproximation

noncomputable section
open Filter Set Topology
open scoped Manifold ContDiff
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
namespace ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
    [MeasurableSpace Y] {Ω : Forms n Y} {u v : Y → ℝ}

open Real

variable {x d : SpaceTime n} {K L M a b : ℝ} {f g B U : SpaceTime n → ℝ}

theorem slopePair_time [BorelSpace Y] [IsManifold 𝓘(ℂ,Coord n) ∞ Y]
    {A : ℝ → Y → ℝ} (c : Patch n Y) (ha : Controlled Ω u v M A)
    (hx : x+d ∈ Ioo (0:ℝ) 1 ×ˢ c.dom) (g : SpaceTime n → ℝ) :
    |slopePair 1 0 (localPath c A) g x d (1,0)| ≤ M := by
  have hs := (ha.subgeodesic.smooth c).contDiffAt ((isOpen_Ioo.prod c.openDom).mem_nhds hx)
  have h : HasDerivAt (fun r => A r (c.param (x+d).2))
      (fderiv ℝ (localPath c A) (x+d) (1,0)) (x+d).1 :=
    by
      let R := fun r : ℝ => (r,(x+d).2)
      have hr : HasDerivAt R (1,0) (x+d).1 :=
        (hasDerivAt_id' _).prodMk (hasDerivAt_const _ _)
      have hd : HasFDerivAt (localPath c A) (fderiv ℝ (localPath c A) (x+d)) (R (x+d).1) :=
        (hs.differentiableAt (by simp)).hasFDerivAt
      exact hd.comp_hasDerivAt _ hr
  simpa only [slopePair,one_smul,zero_smul,add_zero,h.deriv] using
    ha.deriv_bound hx.1 (c.param (x+d).2)

/-- At a contact from below, a one-sided incremental bound on the
obstacle controls the full operator norm of the test differential. -/
theorem derivative_at_contact {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] {G H : E → ℝ} {p : E} {D : E →L[ℝ] ℝ}
    (hd : HasFDerivAt G D p) (hm : IsLocalMax (fun q => G q - H q) p)
    (hH : ∀ᶠ q in 𝓝 p, H q - H p ≤ L * ‖q - p‖) : ‖D‖ ≤ L := by
  have upper (v : E) : D v ≤ L * ‖v‖ := by
    apply le_of_tendsto (hd.hasLineDerivAt v).tendsto_slope_zero_right
    have hc : Continuous (fun r : ℝ => p + r • v) := by fun_prop
    have ht : Tendsto (fun r : ℝ => p + r • v) (𝓝[>] 0) (𝓝 p) := by
      simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    have he : ∀ᶠ q in 𝓝 p, G q - H q ≤ G p - H p := hm
    filter_upwards [ht.eventually he, ht.eventually hH, self_mem_nhdsWithin] with t h₁ h₂ h₃
    have hpos : 0 < t := h₃
    rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hpos] at h₂
    rw [smul_eq_mul,inv_mul_le_iff₀ hpos]
    linarith only [h₁,h₂]
  have h (v : E) : ‖D v‖ ≤ L * ‖v‖ := by
    rw [Real.norm_eq_abs,abs_le]
    have hl := upper (-v)
    rw [map_neg,norm_neg] at hl
    exact ⟨by linarith only [hl],upper v⟩
  obtain ⟨v,hv⟩ := exists_ne (0 : E)
  exact D.opNorm_le_bound (nonneg_of_mul_nonneg_left
    ((norm_nonneg _).trans (h v)) (norm_pos_iff.mpr hv)) h

theorem pairedValue_deriv (hf : ContDiffAt ℝ ∞ f (x+d)) (hg : ContDiffAt ℝ ∞ g (x-d))
    (a b : ℝ) : HasFDerivAt (fun q => pairedValue a b f g q d) (slopePair a b f g x d) x := by
  have h₁ : HasFDerivAt (fun q => f (q+d)) (fderiv ℝ f (x+d)) x :=
    (hf.differentiableAt (by simp)).hasFDerivAt.comp x ((hasFDerivAt_id x).add_const d)
  have h₂ : HasFDerivAt (fun q => g (q-d)) (fderiv ℝ g (x-d)) x :=
    (hg.differentiableAt (by simp)).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const d)
  exact (h₁.const_smul a).add (h₂.const_smul b)

/-- Differentiate the defining penalty equation at the contact point
to recover the derivative of the unpenalized pair. -/
theorem slopePair_norm (hK : 0 < K)
    (hf : ContDiffAt ℝ ∞ f (x+d)) (hg : ContDiffAt ℝ ∞ g (x-d))
    (hB : ContDiffAt ℝ ∞ B x)
    (hm : IsLocalMax (fun q => weightRoot K (exp (B q)) (pairedValue a b f g q d) - U q) x)
    (hU : ∀ᶠ q in 𝓝 x, U q - U x ≤ L * ‖q - x‖) :
    let P := exp (B x + K * weightRoot K (exp (B x)) (pairedValue a b f g x d))
    ‖slopePair a b f g x d‖ ≤ (1+K*P)*L + P*‖fderiv ℝ B x‖ := by
  let F := fun q => pairedValue a b f g q d
  let G := fun q => weightRoot K (exp (B q)) (F q)
  let P := exp (B x + K*G x)
  have hp : 0 < P := exp_pos _
  have hF : HasFDerivAt F (slopePair a b f g x d) x := pairedValue_deriv hf hg a b
  have hb := hB.differentiableAt (by simp)
  let R := fun q => (exp (B q),F q)
  have hr : DifferentiableAt ℝ R x := hb.exp.prodMk hF.differentiableAt
  have hw : DifferentiableAt ℝ (fun p : ℝ × ℝ => weightRoot K p.1 p.2) (R x) :=
    (contDiffAt_weightRoot hK (exp_pos (B x)) (F x)).differentiableAt (by simp)
  have hG : DifferentiableAt ℝ G x := hw.comp x hr
  have hD : ‖fderiv ℝ G x‖ ≤ L := derivative_at_contact hG.hasFDerivAt hm hU
  have e : F = fun q => G q + exp (B q + K*G q) := by
    funext q
    rw [exp_add]
    exact (weightRoot_eq hK (exp_pos (B q)).le (F q)).symm
  have he : HasFDerivAt F (fderiv ℝ G x + P • (fderiv ℝ B x + K • fderiv ℝ G x)) x := by
    rw [e]
    exact hG.hasFDerivAt.add (hb.hasFDerivAt.add (hG.hasFDerivAt.const_smul K)).exp
  have hEq : slopePair a b f g x d = (1+K*P) • fderiv ℝ G x + P • fderiv ℝ B x := by
    rw [hF.unique he,smul_add,smul_smul,add_smul,one_smul,mul_comm P K]
    abel
  change ‖slopePair a b f g x d‖ ≤ (1+K*P)*L + P*‖fderiv ℝ B x‖
  rw [hEq]
  apply (norm_add_le _ _).trans
  have hkp : 0 < 1+K*P := by positivity
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hp,abs_of_pos hkp]
  exact add_le_add (mul_le_mul_of_nonneg_left hD hkp.le) le_rfl

end ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic
end
