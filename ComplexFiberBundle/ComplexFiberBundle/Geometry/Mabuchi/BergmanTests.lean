import ComplexFiberBundle.Geometry.Mabuchi.KernelProjection
import ComplexFiberBundle.Geometry.Mabuchi.BergmanAdjoint
import Mathlib.Analysis.Complex.Liouville
noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff Topology ComplexConjugate BigOperators
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback

namespace ComplexFiberBundle.Geometry.Mabuchi.Bergman

set_option maxHeartbeats 2400000

variable {n : ℕ}

open scoped ENNReal InnerProductSpace
variable {φ : Coord n → ℝ} {u v f : Coord n → ℂ}

theorem bar_sum (j : Fin n) (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) :
    bar j (fun z => u z + v z) = (fun z => bar j u z + bar j v z) := by
  funext z
  simp only [bar, fderiv_fun_add (hu.differentiable (by simp) z)
    (hv.differentiable (by simp) z), add_apply]
  ring

theorem bar_scalar (j : Fin n) (c : ℂ) (hu : ContDiff ℝ ∞ u) :
    bar j (fun z => c * u z) = (fun z => c * bar j u z) := by
  funext z
  simp only [bar, fderiv_const_mul (hu.differentiable (by simp) z), smul_apply, smul_eq_mul]
  ring

theorem dz_sum (j : Fin n) (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) :
    dz j (fun z => u z + v z) = (fun z => dz j u z + dz j v z) := by
  funext z
  simp only [dz, fderiv_fun_add (hu.differentiable (by simp) z)
    (hv.differentiable (by simp) z), add_apply]
  ring

theorem dz_scalar (j : Fin n) (c : ℂ) (hu : ContDiff ℝ ∞ u) :
    dz j (fun z => c * u z) = (fun z => c * dz j u z) := by
  funext z
  simp only [dz, fderiv_const_mul (hu.differentiable (by simp) z), smul_apply, smul_eq_mul]
  ring

theorem laplacian_sum (φ : Coord n → ℝ) (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
    (z : Coord n) :
    laplacian φ (fun w => u w + v w) z = laplacian φ u z + laplacian φ v z := by
  unfold laplacian
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold adj
  rw [bar_sum j hu hv, dz_sum j (smooth_bar j hu) (smooth_bar j hv)]
  ring

theorem laplacian_scalar (φ : Coord n → ℝ) (c : ℂ) (hu : ContDiff ℝ ∞ u)
    (z : Coord n) : laplacian φ (fun w => c * u w) z = c * laplacian φ u z := by
  unfold laplacian
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold adj
  rw [bar_scalar j c hu, dz_scalar j c (smooth_bar j hu)]
  ring

theorem span_tests_subset (φ : Coord n → ℝ) {x : Lp ℂ 2 (wVol φ)}
    (hx : x ∈ Submodule.span ℂ (tests φ)) : x ∈ tests φ := by
  induction hx using Submodule.span_induction with
  | mem _ h => exact h
  | zero =>
    refine ⟨fun _ => 0, contDiff_const, HasCompactSupport.zero, ?_⟩
    have hx : ⇑(0 : Lp ℂ 2 (wVol φ)) =ᵐ[wVol φ] (fun _ => (0 : ℂ)) :=
      Lp.coeFn_zero ℂ 2 (wVol φ)
    refine hx.trans (Eventually.of_forall ?_)
    intro z
    have hb (j : Fin n) : bar j (fun _ => (0 : ℂ)) = fun _ => 0 := by
      funext w
      simp [bar]
    simp [laplacian, adj, hb, dz]
  | add x y _ _ hx hy =>
    obtain ⟨u,hu,hcu,hx⟩ := hx
    obtain ⟨v,hv,hcv,hy⟩ := hy
    refine ⟨fun z => u z + v z, hu.add hv, hcu.add hcv, ?_⟩
    filter_upwards [Lp.coeFn_add x y,hx,hy] with z he h₁ h₂
    rw [he, Pi.add_apply, h₁, h₂, laplacian_sum φ hu hv]
  | smul c x _ hx =>
    obtain ⟨u,hu,hcu,hx⟩ := hx
    refine ⟨fun z => c * u z, contDiff_const.mul hu, hcu.mul_left (f := fun _ => c), ?_⟩
    filter_upwards [Lp.coeFn_smul c x,hx] with z he h₁
    rw [he, Pi.smul_apply, h₁, laplacian_scalar φ c hu, smul_eq_mul]

theorem mem_span_tests_iff (φ : Coord n → ℝ) (v : Lp ℂ 2 (wVol φ)) :
    v ∈ Submodule.span ℂ (tests φ) ↔ v ∈ tests φ :=
  ⟨span_tests_subset φ, fun h => Submodule.subset_span h⟩

theorem bar_hol_zero (j : Fin n) (hf : Differentiable ℂ f) (z : Coord n) :
    bar j f z = 0 := by
  rw [bar, (hf z).fderiv_restrictScalars ℝ]
  change (fderiv ℂ f z (axis j) + Complex.I * fderiv ℂ f z (Complex.I • axis j)) / 2 = 0
  simp only [map_smul, smul_eq_mul,
    ← mul_assoc, Complex.I_mul_I, neg_one_mul, add_neg_cancel, zero_div]

/-- The one-variable Cauchy estimate gives continuity of each directional
derivative, even when only complex differentiability of f has been assumed. -/
theorem hol_dir_continuous (a : Coord n) (hf : Differentiable ℂ f) :
    Continuous (fun z => fderiv ℝ f z a) := by
  let F := fun (z : Coord n) (t : ℂ) => f (z + t • a)
  have hd (z : Coord n) : Differentiable ℂ (F z) :=
    hf.comp (show Differentiable ℂ (fun t : ℂ => z + t • a) by fun_prop)
  have he (z : Coord n) : HasDerivAt (F z) (fderiv ℝ f z a) 0 := by
    have h : HasDerivAt (fun t : ℂ => z + t • a) a 0 := by
      simpa using (((hasDerivAt_id' (0 : ℂ)).smul_const a).const_add z)
    rw [(hf z).fderiv_restrictScalars ℝ]
    change HasDerivAt (F z) (fderiv ℂ f z a) 0
    simpa only [F, zero_smul, add_zero, Function.comp_def] using
      (hf (z + (0 : ℂ) • a)).hasFDerivAt.comp_hasDerivAt (0 : ℂ) h
  apply Metric.continuous_iff.mpr
  intro z ε hε
  have hp : 0 < ε / 2 := half_pos hε
  have hk := (isCompact_closedBall z 1).prod (isCompact_sphere (0 : ℂ) 1)
  have hF : Continuous (fun p : Coord n × ℂ => F p.1 p.2) :=
    hf.continuous.comp (continuous_fst.add (continuous_snd.smul continuous_const))
  obtain ⟨δ,hδ,huniform⟩ := Metric.uniformContinuousOn_iff.mp
    (hk.uniformContinuousOn_of_continuous hF.continuousOn) (ε / 2) hp
  refine ⟨min 1 δ, lt_min zero_lt_one hδ, ?_⟩
  intro w hw
  have hw' := lt_min_iff.mp hw
  have h₀ : w ∈ Metric.closedBall z 1 := Metric.mem_closedBall.mpr hw'.1.le
  have h₁ : z ∈ Metric.closedBall z 1 := Metric.mem_closedBall_self zero_le_one
  have hb (t : ℂ) (ht : t ∈ Metric.sphere (0 : ℂ) 1) :
      ‖(F w - F z) t‖ ≤ ε / 2 := by
    rw [Pi.sub_apply, ← dist_eq_norm]
    refine (huniform (x := (w,t)) ⟨h₀,ht⟩ (y := (z,t)) ⟨h₁,ht⟩ ?_).le
    simpa [Prod.dist_eq, max_lt_iff,hδ] using hw'.2
  have hh := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le zero_lt_one
    ((hd w).sub (hd z)).diffContOnCl hb
  rw [((he w).sub (he z)).deriv, div_one] at hh
  rw [dist_eq_norm]
  exact hh.trans_lt (half_lt_self hε)

theorem integral_hol_bar_zero (j : Fin n) (hf : Differentiable ℂ f)
    (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u) :
    (∫ z, f z * bar j u z) = 0 := by
  let G := fun z => f z * u z
  have hf' := hf.restrictScalars ℝ
  have hu' := hu.differentiable (by simp)
  have hG : Differentiable ℝ G := hf'.mul hu'
  have hcG : HasCompactSupport G := hc.mul_left
  have hi (a : Coord n) : Integrable (fun z => fderiv ℝ G z a) := by
    refine Continuous.integrable_of_hasCompactSupport ?_ (hcG.fderiv_apply ℝ a)
    simp only [G, fderiv_fun_mul (hf' _) (hu' _), add_apply, smul_apply, smul_eq_mul]
    exact (hf.continuous.mul (smooth_dir a hu).continuous).add
      (hu.continuous.mul (hol_dir_continuous a hf))
  have h0 (a : Coord n) : (∫ z, fderiv ℝ G z a) = 0 := by
    have h1 : Integrable (fun z => fderiv ℝ (fun _ : Coord n => (1 : ℂ)) z a * G z) := by simp
    have h2 : Integrable (fun z => (1 : ℂ) * fderiv ℝ G z a) := by simpa using hi a
    have h3 : Integrable (fun z => (1 : ℂ) * G z) := by
      simpa using hG.continuous.integrable_of_hasCompactSupport (μ := volume) hcG
    simpa using integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable h1 h2 h3
      (fun _ _ => differentiableAt_const _) (fun z _ => hG z)
  have he (z) : f z * bar j u z = bar j G z := by
    unfold G
    rw [bar_mul j (hf' z) (hu' z), bar_hol_zero j hf]
    simp
  simp_rw [he]
  unfold bar
  rw [integral_div, integral_add (hi _) ((hi _).const_mul _), integral_const_mul, h0, h0]
  simp

theorem inner_pairing_test (hφ : ContDiff ℝ ∞ φ) {x y : Lp ℂ 2 (wVol φ)}
    (hx : x =ᵐ[wVol φ] u) (hy : y =ᵐ[wVol φ] v) :
    ⟪x,y⟫_ℂ = pairing φ v u := by
  rw [L2.inner_def]
  have hm : Measurable (weight φ) := (smooth_weight hφ).continuous.measurable
  calc
    _ = ∫ z, v z * conj (u z) ∂wVol φ := by
      apply integral_congr_ae
      filter_upwards [hx,hy] with z hx' hy'
      rw [hx',hy']
      simp [RCLike.inner_apply]
    _ = _ := by
      unfold wVol pairing
      rw [integral_withDensity_eq_integral_toReal_smul hm.ennreal_ofReal
        (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
      simp only [ENNReal.toReal_ofReal (weight_pos φ _).le, Complex.real_smul, mul_comm]

theorem hol_test_zero (hφ : ContDiff ℝ ∞ φ) (hf : Differentiable ℂ f)
    (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u) :
    pairing φ f (laplacian φ u) = 0 := by
  have hj (j) : Integrable (fun z => f z * conj (adj φ j (bar j u) z) * (weight φ z : ℂ)) :=
    ((hf.continuous.mul (smooth_conj (smooth_adj j hφ (smooth_bar j hu))).continuous).mul
      (smooth_real (smooth_weight hφ)).continuous).integrable_of_hasCompactSupport
      (((compact_conj (compact_adj φ j (compact_bar j hc))).mul_left (f := f)).mul_right
        (f' := fun z => (weight φ z : ℂ)))
  unfold pairing laplacian
  simp_rw [map_sum, Finset.mul_sum, Finset.sum_mul]
  rw [integral_finsetSum Finset.univ (fun j _ => hj j)]
  refine Finset.sum_eq_zero fun j _ => ?_
  have h := integral_hol_bar_zero j hf ((smooth_conj (smooth_bar j hu)).mul
    (smooth_real (smooth_weight hφ))) ((compact_conj (compact_bar j hc)).mul_right)
  simp_rw [bar_weighted_conj j hφ (smooth_bar j hu), mul_neg, integral_neg, ← mul_assoc] at h
  exact neg_eq_zero.mp h

theorem hol_mem_bergman (hφ : ContDiff ℝ ∞ φ) (hf : Differentiable ℂ f)
    (u : Lp ℂ 2 (wVol φ)) (hu : u =ᵐ[wVol φ] f) : u ∈ bergman φ := by
  rw [hol_criterion]
  rintro v ⟨g,hg,hc,hv⟩
  rw [inner_pairing_test hφ hv hu]
  exact hol_test_zero hφ hf hg hc


end ComplexFiberBundle.Geometry.Mabuchi.Bergman
end
