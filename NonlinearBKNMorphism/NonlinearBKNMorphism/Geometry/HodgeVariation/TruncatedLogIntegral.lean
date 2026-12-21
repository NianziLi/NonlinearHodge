import NonlinearBKNMorphism.Geometry.HodgeVariation.LogNormPotential
import NonlinearBKNMorphism.Geometry.HodgeVariation.PlaneCauchyResidue
import NonlinearBKNMorphism.Geometry.HodgeVariation.PlanarDolbeault

noncomputable section
open Set Filter MeasureTheory Complex
open scoped ComplexConjugate Topology ContDiff
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open NonlinearHodge.PaperGeometry
open NonlinearHodge.PaperGeometry.CauchyTransform
namespace ComplexFiberBundle.Geometry.HodgeVariation.LineCurvature

set_option maxHeartbeats 2400000

private lemma log_smooth {a z : ℂ} (hz : z ≠ a) :
    ContDiffAt ℝ ∞ (fun w => Real.log (‖w - a‖ ^ 2)) z :=
  ((contDiffAt_id.sub contDiffAt_const).norm_sq ℂ).log
    (pow_ne_zero _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hz)))

private lemma del_product {f g : ℂ → ℝ} {z : ℂ}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    del (fun w => f w * g w) z =
      del f z * (g z : ℂ) + (f z : ℂ) * del g z := by
  have df : DifferentiableAt ℝ (fun w => (f w : ℂ)) z :=
    Complex.ofRealCLM.differentiableAt.comp z hf
  have dg : DifferentiableAt ℝ (fun w => (g w : ℂ)) z :=
    Complex.ofRealCLM.differentiableAt.comp z hg
  unfold del
  simp only [ofReal_mul]
  change conj (PlanarDolbeault.dbar _ z) = _
  rw [PlanarDolbeault.dbar_mul df dg,map_add,map_mul,map_mul,conj_ofReal,conj_ofReal]
  rfl

private def cutoffPart (a : ℂ) (χ : ℂ → ℝ) (z : ℂ) : ℂ :=
  del χ z * (Real.log (‖z - a‖ ^ 2) : ℂ)

/-- The derivative of the cutoff vanishes on a neighborhood of the pole,
so this part is smooth across the pole. -/
private lemma cutoff_regular (a : ℂ) (χ : ℂ → ℝ) (hs : ContDiff ℝ ∞ χ)
    (hc : HasCompactSupport χ) (he : ∀ᶠ z in 𝓝 a, χ z = 1) :
    ContDiff ℝ ∞ (cutoffPart a χ) ∧ HasCompactSupport (cutoffPart a χ) := by
  have hs' : ContDiff ℝ ∞ (fun w => (χ w : ℂ)) := Complex.ofRealCLM.contDiff.comp hs
  have hc' : HasCompactSupport (fun w => (χ w : ℂ)) :=
    hc.comp_left (g := Complex.ofReal) (by simp)
  have hd := hs'.fderiv_right (m := ∞) (by simp)
  have hd' : ContDiff ℝ ∞ (del χ) := Complex.conjCLE.contDiff.comp
    (contDiff_const.mul ((hd.clm_apply contDiff_const).add
      (contDiff_const.mul (hd.clm_apply contDiff_const))))
  have hd'' : HasCompactSupport (del χ) :=
    (hc'.fderiv ℝ).comp_left (g := fun A : ℂ →L[ℝ] ℂ =>
      conj ((2 : ℂ)⁻¹ * (A 1 + I * A I))) (by simp)
  refine ⟨contDiff_iff_contDiffAt.mpr ?_,hd''.mul_right⟩
  intro z
  by_cases hz : z = a
  · subst z
    apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
    filter_upwards [eventually_eventually_nhds.mpr he] with z hz
    have hz' : χ =ᶠ[𝓝 z] (fun _ => 1) := hz
    unfold cutoffPart
    rw [del_congr hz']
    simp [del,delBar]
  · exact hd'.contDiffAt.mul
      (Complex.ofRealCLM.contDiff.contDiffAt.comp z (log_smooth hz))

private lemma cutoff_lap (a : ℂ) (χ : ℂ → ℝ) (hs : ContDiff ℝ ∞ χ) {z : ℂ}
    (hz : z ≠ a) (hr : ContDiff ℝ ∞ (cutoffPart a χ)) :
    lap (fun w => χ w * Real.log (‖w - a‖ ^ 2)) z =
      delBar (cutoffPart a χ) z + delBar (fun w => (χ w : ℂ)) z * (z - a)⁻¹ := by
  have h : del (fun w => χ w * Real.log (‖w - a‖ ^ 2)) =ᶠ[𝓝 z]
      (fun w => cutoffPart a χ w + (χ w : ℂ) * (w - a)⁻¹) := by
    filter_upwards [eventually_ne_nhds hz] with w hw
    rw [del_product (hs.differentiable (by simp) w)
      ((log_smooth hw).differentiableAt (by simp)),del_log_norm_sq a w hw]
    rfl
  have df : DifferentiableAt ℝ (fun w => (χ w : ℂ)) z :=
    Complex.ofRealCLM.differentiableAt.comp z (hs.differentiable (by simp) z)
  have dg : DifferentiableAt ℂ (fun w => (w - a)⁻¹) z :=
    (differentiableAt_id.sub_const a).inv (sub_ne_zero.mpr hz)
  change PlanarDolbeault.dbar (del _) z = _
  rw [PlanarDolbeault.dbar_congr h,
    PlanarDolbeault.dbar_add (g := fun w => (χ w : ℂ) * (w - a)⁻¹)
      (hr.differentiable (by simp) z) (df.mul (dg.restrictScalars ℝ)),
    PlanarDolbeault.dbar_mul df (dg.restrictScalars ℝ),PlanarDolbeault.dbar_hol dg,mul_zero,
    add_zero]
  rfl

/-- The mixed derivative is integrated as an ordinary function, so its
value at the pole is immaterial. All of the mass comes from the Cauchy
kernel against the derivative of the cutoff. -/
theorem truncated_log_integral (a : ℂ) (χ : ℂ → ℝ) (hs : ContDiff ℝ ∞ χ)
    (hc : HasCompactSupport χ) (he : ∀ᶠ z in 𝓝 a, χ z = 1) :
    (∫ z, lap (fun w => χ w * Real.log (‖w - a‖ ^ 2)) z) = -(Real.pi : ℂ) := by
  obtain ⟨hr,ht⟩ := cutoff_regular a χ hs hc he
  obtain ⟨hi,h0⟩ := plane_exact _ hr ht
  let g := fun w => (χ w : ℂ)
  have hg : ContDiff ℝ 1 g := Complex.ofRealCLM.contDiff.comp (hs.of_le (by simp))
  have hgc : HasCompactSupport g := hc.comp_left (g := Complex.ofReal) (by simp)
  have hres := plane_cauchy_residue g hg hgc a
  have ha : g a = 1 := by simp [g,he.self_of_nhds]
  rw [ha,mul_one] at hres
  have hgi : Integrable (fun z => delBar g z * (z - a)⁻¹) volume := by
    by_contra h
    rw [integral_undef h] at hres
    exact (neg_ne_zero.mpr (by exact_mod_cast Real.pi_ne_zero : (Real.pi : ℂ) ≠ 0))
      hres.symm
  have hne : ∀ᵐ z : ℂ ∂volume, z ≠ a := by
    rw [ae_iff]
    simp
  calc
    _ = ∫ z, delBar (cutoffPart a χ) z + delBar g z * (z - a)⁻¹ :=
      integral_congr_ae (hne.mono fun _ hz => cutoff_lap a χ hs hz hr)
    _ = _ := by rw [integral_add hi hgi,h0,hres,zero_add]

end ComplexFiberBundle.Geometry.HodgeVariation.LineCurvature
