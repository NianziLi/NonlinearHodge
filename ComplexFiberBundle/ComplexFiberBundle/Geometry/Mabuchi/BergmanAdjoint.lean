import ComplexFiberBundle.Geometry.Mabuchi.BergmanCalculus
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff Topology ComplexConjugate BigOperators
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback

namespace ComplexFiberBundle.Geometry.Mabuchi.Bergman

set_option maxHeartbeats 2400000

variable {n : ℕ}

variable {u v : Coord n → ℂ} {φ : Coord n → ℝ}

theorem compact_conj (hu : HasCompactSupport u) :
    HasCompactSupport (fun z => conj (u z)) :=
  hu.comp_left (g := conj) (by simp)

theorem compact_pair_mul (hc : HasCompactSupport u ∨ HasCompactSupport v) :
    HasCompactSupport (fun z => u z * v z) :=
  hc.elim (fun h => h.mul_right) (fun h => h.mul_left)

theorem integral_dir_zero (a : Coord n) (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u) :
    (∫ z, fderiv ℝ u z a) = 0 := by
  have h1 : Integrable (fun z => fderiv ℝ (fun _ : Coord n => (1 : ℂ)) z a * u z) := by simp
  have h2 : Integrable (fun z => (1 : ℂ) * fderiv ℝ u z a) := by
    simpa only [one_mul] using
      (smooth_dir a hu).continuous.integrable_of_hasCompactSupport (μ := volume)
        (hc.fderiv_apply ℝ a)
  have h3 : Integrable (fun z => (1 : ℂ) * u z) := by
    simpa only [one_mul] using hu.continuous.integrable_of_hasCompactSupport (μ := volume) hc
  simpa using integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable h1 h2 h3
    (fun _ _ => differentiableAt_const _) (fun z _ => hu.differentiable (by simp) z)

theorem integral_bar_zero (j : Fin n) (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u) :
    (∫ z, bar j u z) = 0 := by
  have hi (a : Coord n) : Integrable (fun z => fderiv ℝ u z a) :=
    (smooth_dir a hu).continuous.integrable_of_hasCompactSupport (hc.fderiv_apply ℝ a)
  unfold bar
  rw [integral_div, integral_add (hi _) ((hi _).const_mul _), integral_const_mul,
    integral_dir_zero _ hu hc, integral_dir_zero _ hu hc]
  simp

theorem ibp_bar (j : Fin n) (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
    (hc : HasCompactSupport u ∨ HasCompactSupport v) :
    (∫ z, bar j u z * v z) = - ∫ z, u z * bar j v z := by
  have h := integral_bar_zero j (hu.mul hv) (compact_pair_mul hc)
  have h₁ : Integrable (fun z => bar j u z * v z) :=
    ((smooth_bar j hu).continuous.mul hv.continuous).integrable_of_hasCompactSupport
      (compact_pair_mul (hc.imp_left (compact_bar j)))
  have h₂ : Integrable (fun z => u z * bar j v z) :=
    (hu.continuous.mul (smooth_bar j hv).continuous).integrable_of_hasCompactSupport
      (compact_pair_mul (hc.imp_right (compact_bar j)))
  simp_rw [bar_mul j (hu.differentiable (by simp) _) (hv.differentiable (by simp) _)] at h
  rw [integral_add h₁ h₂] at h
  exact eq_neg_of_add_eq_zero_left h

theorem bar_weight (j : Fin n) (hφ : ContDiff ℝ ∞ φ) (z : Coord n) :
    bar j (fun w => (weight φ w : ℂ)) z =
      -(conj (dz j (fun w => (φ w : ℂ)) z) * (weight φ z : ℂ)) := by
  have h := (hφ.differentiable (by simp) z).hasFDerivAt
  have h₁ := (Complex.ofRealCLM.hasFDerivAt.comp z h).fderiv
  have h₂ := (Complex.ofRealCLM.hasFDerivAt.comp z h.neg.exp).fderiv
  change fderiv ℝ (fun w => (φ w : ℂ)) z = _ at h₁
  change fderiv ℝ (fun w => (weight φ w : ℂ)) z = _ at h₂
  rw [← bar_conj j ((smooth_real hφ).differentiable (by simp) z)]
  simp only [bar, Complex.conj_ofReal, h₁, h₂]
  simp [weight]
  ring

theorem bar_weighted_conj (j : Fin n) (hφ : ContDiff ℝ ∞ φ)
    (hv : ContDiff ℝ ∞ v) (z : Coord n) :
    bar j (fun w => conj (v w) * (weight φ w : ℂ)) z =
      -(conj (adj φ j v z) * (weight φ z : ℂ)) := by
  rw [bar_mul j ((smooth_conj hv).differentiable (by simp) z)
      ((smooth_real (smooth_weight hφ)).differentiable (by simp) z),
    bar_conj j (hv.differentiable (by simp) z), bar_weight j hφ z]
  simp only [adj, map_add, map_neg, map_mul]
  ring

theorem weighted_adjoint (φ : Coord n → ℝ) (j : Fin n) (u v : Coord n → ℂ)
    (hφ : ContDiff ℝ ∞ φ) (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
    (hc : HasCompactSupport u ∨ HasCompactSupport v) :
    (∫ z, bar j u z * conj (v z) * (weight φ z : ℂ)) =
      ∫ z, u z * conj (adj φ j v z) * (weight φ z : ℂ) := by
  have h := ibp_bar j hu ((smooth_conj hv).mul (smooth_real (smooth_weight hφ)))
    (hc.imp_right (fun hs => (compact_conj hs).mul_right))
  simp_rw [bar_weighted_conj j hφ hv, mul_neg, integral_neg, neg_neg, ← mul_assoc] at h
  exact h

def pairing (φ : Coord n → ℝ) (u v : Coord n → ℂ) : ℂ :=
  ∫ z, u z * conj (v z) * (weight φ z : ℂ)

theorem integrable_pairing (hφ : ContDiff ℝ ∞ φ) (hu : ContDiff ℝ ∞ u)
    (hv : ContDiff ℝ ∞ v) (hc : HasCompactSupport u ∨ HasCompactSupport v) :
    Integrable (fun z => u z * conj (v z) * (weight φ z : ℂ)) :=
  ((hu.mul (smooth_conj hv)).mul (smooth_real (smooth_weight hφ))).continuous
    |>.integrable_of_hasCompactSupport ((compact_pair_mul (hc.imp_right compact_conj)).mul_right
      (f' := fun z => (weight φ z : ℂ)))

theorem pairing_conj (φ : Coord n → ℝ) (u v : Coord n → ℂ) :
    conj (pairing φ u v) = pairing φ v u := by
  unfold pairing
  rw [← integral_conj]
  apply integral_congr_ae
  filter_upwards with z
  simp [mul_comm]

theorem pairing_sum_left (u : Fin n → Coord n → ℂ) (hφ : ContDiff ℝ ∞ φ)
    (hu : ∀ j, ContDiff ℝ ∞ (u j)) (hv : ContDiff ℝ ∞ v)
    (hc : ∀ j, HasCompactSupport (u j) ∨ HasCompactSupport v) :
    pairing φ (fun z => ∑ j, u j z) v = ∑ j, pairing φ (u j) v := by
  unfold pairing
  simp_rw [Finset.sum_mul]
  exact integral_finsetSum _ fun j _ => integrable_pairing hφ (hu j) hv (hc j)

theorem pairing_sum_right (v : Fin n → Coord n → ℂ) (hφ : ContDiff ℝ ∞ φ)
    (hu : ContDiff ℝ ∞ u) (hv : ∀ j, ContDiff ℝ ∞ (v j))
    (hc : ∀ j, HasCompactSupport u ∨ HasCompactSupport (v j)) :
    pairing φ u (fun z => ∑ j, v j z) = ∑ j, pairing φ u (v j) := by
  have h := congrArg (conj : ℂ → ℂ)
    (pairing_sum_left v hφ hv hu (fun j => (hc j).symm))
  simpa only [pairing_conj,map_sum] using h

theorem pairing_add_left {w : Coord n → ℂ} (hφ : ContDiff ℝ ∞ φ)
    (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) (hw : ContDiff ℝ ∞ w)
    (hc : HasCompactSupport w) :
    pairing φ (fun z => u z + v z) w = pairing φ u w + pairing φ v w := by
  unfold pairing
  simp_rw [add_mul]
  exact integral_add (integrable_pairing hφ hu hw (.inr hc))
    (integrable_pairing hφ hv hw (.inr hc))

theorem pairing_adj (j : Fin n) (hφ : ContDiff ℝ ∞ φ)
    (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
    (hc : HasCompactSupport u ∨ HasCompactSupport v) :
    pairing φ u (adj φ j v) = pairing φ (bar j u) v :=
  (weighted_adjoint φ j u v hφ hu hv hc).symm

theorem adj_pairing (j : Fin n) (hφ : ContDiff ℝ ∞ φ)
    (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
    (hc : HasCompactSupport u ∨ HasCompactSupport v) :
    pairing φ (adj φ j u) v = pairing φ u (bar j v) := by
  simpa only [pairing_conj] using
    congrArg (conj : ℂ → ℂ) (pairing_adj j hφ hv hu hc.symm)

theorem pairing_laplacian (hφ : ContDiff ℝ ∞ φ)
    (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
    (hc : HasCompactSupport u ∨ HasCompactSupport v) :
    pairing φ u (laplacian φ v) = ∑ j, pairing φ (bar j u) (bar j v) := by
  rw [show laplacian φ v = (fun z => ∑ j, adj φ j (bar j v) z) from rfl,
    pairing_sum_right (fun j => adj φ j (bar j v)) hφ hu
      (fun j => smooth_adj j hφ (smooth_bar j hv))
      (fun j => hc.imp_right fun h => compact_adj φ j (compact_bar j h))]
  exact Finset.sum_congr rfl fun j _ =>
    pairing_adj j hφ hu (smooth_bar j hv) (hc.imp_right (compact_bar j))

theorem laplacian_adjoint (φ : Coord n → ℝ) (u v : Coord n → ℂ)
    (hφ : ContDiff ℝ ∞ φ) (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
    (hc : HasCompactSupport u ∨ HasCompactSupport v) :
    (∫ z, u z * conj (laplacian φ v z) * (weight φ z : ℂ)) =
      ∫ z, ∑ j, bar j u z * conj (bar j v z) * (weight φ z : ℂ) := by
  change pairing φ u (laplacian φ v) = _
  rw [pairing_laplacian hφ hu hv hc]
  exact (integral_finsetSum _ fun j _ => integrable_pairing hφ (smooth_bar j hu)
    (smooth_bar j hv) (hc.imp (compact_bar j) (compact_bar j))).symm

theorem selfadjoint_laplacian (hφ : ContDiff ℝ ∞ φ)
    (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
    (hc : HasCompactSupport u ∨ HasCompactSupport v) :
    pairing φ (laplacian φ u) v = pairing φ u (laplacian φ v) := by
  rw [pairing_laplacian hφ hu hv hc]
  simpa only [pairing_conj,map_sum] using
    congrArg (conj : ℂ → ℂ) (pairing_laplacian hφ hv hu hc.symm)

theorem weak_smooth_laplacian (φ : Coord n → ℝ) (F : Coord n → ℂ)
    (hφ : ContDiff ℝ ∞ φ) (hF : ContDiff ℝ ∞ F)
    (hw : ∀ g : Coord n → ℂ, ContDiff ℝ ∞ g → HasCompactSupport g →
      (∫ z, F z * conj (laplacian φ g z) * (weight φ z : ℂ)) = 0) :
    ∀ z, laplacian φ F z = 0 := by
  let G := fun z => laplacian φ F z * (weight φ z : ℂ)
  have hG : Continuous G :=
    ((smooth_laplacian hφ hF).mul (smooth_real (smooth_weight hφ))).continuous
  have hzero : G =ᵐ[volume] (fun _ => 0) := by
    apply ae_eq_zero_of_integral_contDiff_smul_eq_zero hG.locallyIntegrable
    intro g hg hc
    have hc' : HasCompactSupport (fun z => (g z : ℂ)) :=
      hc.comp_left (g := Complex.ofReal) (by simp)
    have hh : pairing φ (laplacian φ F) (fun z => (g z : ℂ)) = 0 := by
      rw [selfadjoint_laplacian hφ hF (smooth_real hg) (.inr hc')]
      exact hw _ (smooth_real hg) hc'
    refine Eq.trans ?_ hh
    unfold pairing
    apply integral_congr_ae
    filter_upwards with z
    simp only [G, Complex.real_smul, Complex.conj_ofReal]
    ring
  intro z
  have he : G z = 0 := congrFun ((hG.ae_eq_iff_eq volume continuous_const).mp hzero) z
  exact (mul_eq_zero.mp he).resolve_right (Complex.ofReal_ne_zero.mpr (weight_pos φ z).ne')

end ComplexFiberBundle.Geometry.Mabuchi.Bergman
end
