import ComplexFiberBundle.Geometry.Mabuchi.BergmanCutoff
import ComplexFiberBundle.Geometry.Mabuchi.BergmanAdjoint
import Mathlib.MeasureTheory.Function.L2Space

noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff Topology ComplexConjugate BigOperators
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback

namespace ComplexFiberBundle.Geometry.Mabuchi.Bergman

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ}

/-- The real differential is complex linear when all the
antiholomorphic coordinate derivatives vanish. -/
theorem holomorphic_of_bar_zero (u : Coord n → ℂ) (hu : Differentiable ℝ u)
    (h : ∀ j z, bar j u z = 0) : Differentiable ℂ u := by
  intro z
  let D := fderiv ℝ u z
  have hi (j : Fin n) : D (Complex.I • axis j) = Complex.I * D (axis j) := by
    have e : (D (axis j) + Complex.I * D (Complex.I • axis j)) / 2 = 0 := h j z
    have he := (div_eq_zero_iff.mp e).resolve_right (by norm_num)
    calc
      _ = Complex.I * (D (axis j) -
          (D (axis j) + Complex.I * D (Complex.I • axis j))) := by
        rw [sub_add_cancel_left, mul_neg, ← mul_assoc, Complex.I_mul_I]
        ring
      _ = _ := by rw [he,sub_zero]
  have he (j : Fin n) (a : ℂ) : D (a • axis j) = D (axis j) * a := by
    have eq : a • axis j = a.re • axis j + a.im • (Complex.I • axis j) := by
      ext i
      simp only [Pi.smul_apply,Pi.add_apply,Complex.real_smul,smul_eq_mul]
      rw [← mul_assoc,← add_mul,Complex.re_add_im]
    rw [eq,map_add,map_smul,map_smul,hi,Complex.real_smul,Complex.real_smul]
    conv_rhs => rw [← Complex.re_add_im a]
    ring
  let T : Coord n →L[ℂ] ℂ :=
    ∑ j, D (axis j) • (ContinuousLinearMap.proj j : Coord n →L[ℂ] ℂ)
  have hT : T.restrictScalars ℝ = D := by
    apply ContinuousLinearMap.ext
    intro w
    change T w = D w
    change (∑ j, D (axis j) • (ContinuousLinearMap.proj j : Coord n →L[ℂ] ℂ)) w = _
    rw [sum_apply]
    change ∑ j, D (axis j) * w j = D w
    simp_rw [← he]
    rw [← map_sum]
    congr 1
    ext i
    simp [Finset.sum_apply,axis_apply]
  exact (hasFDerivAt_of_restrictScalars ℝ (f' := T) (hu z).hasFDerivAt hT).differentiableAt

theorem bar_real_bound (η : Coord n → ℝ) (hη : Differentiable ℝ η)
    (R : ℝ) (hR : ∀ z w, ‖fderiv ℝ η z w‖ ≤ R * ‖w‖) (j : Fin n) (z : Coord n) :
    ‖bar j (fun x => (η x : ℂ)) z‖ ≤ R := by
  have hd := (Complex.ofRealCLM.hasFDerivAt.comp z (hη z).hasFDerivAt).fderiv
  change fderiv ℝ (fun x => (η x : ℂ)) z = _ at hd
  have ha : ‖axis j‖ = 1 := by simp [axis,Pi.norm_single]
  have he : ‖fderiv ℝ η z (axis j)‖ ≤ R := by simpa [ha] using hR z (axis j)
  have hi : ‖fderiv ℝ η z (Complex.I • axis j)‖ ≤ R := by
    simpa [norm_smul,ha] using hR z (Complex.I • axis j)
  rw [bar,hd,norm_div]
  simp only [ContinuousLinearMap.comp_apply,Complex.ofRealCLM_apply,Complex.norm_ofNat]
  apply (div_le_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Complex.norm_real]
  linarith

def barEnergy (φ : Coord n → ℝ) (f : Coord n → ℂ) (z : Coord n) : ℝ :=
  (∑ j, ‖bar j f z‖ ^ 2) * weight φ z

def cutoffTest (η : Coord n → ℝ) (f : Coord n → ℂ) (z : Coord n) : ℂ :=
  (η z : ℂ) * (η z : ℂ) * f z

def barPair (φ : Coord n → ℝ) (u f : Coord n → ℂ) (z : Coord n) : ℂ :=
  (∑ j, bar j u z * conj (bar j f z)) * (weight φ z : ℂ)

theorem cutoff_smooth {η : Coord n → ℝ} {f : Coord n → ℂ}
    (hη : ContDiff ℝ ∞ η) (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (cutoffTest η f) :=
  ((smooth_real hη).mul (smooth_real hη)).mul hf

theorem cutoff_compact {η : Coord n → ℝ} (f : Coord n → ℂ) (hc : HasCompactSupport η) :
    HasCompactSupport (cutoffTest η f) :=
  ((hc.comp_left (g := Complex.ofReal) (by simp)).mul_right
    (f' := fun z => (η z : ℂ))).mul_right (f' := f)

theorem barPair_integrable {φ : Coord n → ℝ} {u f : Coord n → ℂ}
    (hφ : ContDiff ℝ ∞ φ) (hu : ContDiff ℝ ∞ u) (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport u) : Integrable (barPair φ u f) := by
  let b (j : Fin n) := fun z => bar j u z * conj (bar j f z)
  have hb (j : Fin n) : Continuous (b j) :=
    ((smooth_bar j hu).mul (smooth_conj (smooth_bar j hf))).continuous
  have he (j : Fin n) : HasCompactSupport (b j) :=
    (compact_bar j hc).mul_right (f' := fun z => conj (bar j f z))
  have hs : Continuous (∑ j, b j) := by
    rw [show (∑ j, b j) = (fun z => ∑ j, b j z) by funext z; rw [Finset.sum_apply]]
    exact continuous_finsetSum _ (fun j _ => hb j)
  have hsc : HasCompactSupport (∑ j, b j) := HasCompactSupport.finset_sum fun j _ => he j
  have hw := (smooth_real (smooth_weight hφ)).continuous
  have eq : barPair φ u f = (∑ j, b j) * (fun z => (weight φ z : ℂ)) := by
    funext z
    simp only [barPair,b,Pi.mul_apply,Finset.sum_apply]
  rw [eq]
  exact (hs.mul hw).integrable_of_hasCompactSupport hsc.mul_right

private theorem scalar_estimate (a : ℝ) (u b v : ℂ) :
    a ^ 2 * ‖u‖ ^ 2 ≤
      2 * ((((b * a + a * b) * v + a * a * u) * conj u)).re + 4 * ‖b‖ ^ 2 * ‖v‖ ^ 2 := by
  calc
    _ ≤ a ^ 2 * ‖u‖ ^ 2 + ‖(a : ℂ) * u + 2 * b * v‖ ^ 2 :=
      le_add_of_nonneg_right (sq_nonneg _)
    _ = _ := by
      simp [Complex.sq_norm,Complex.normSq_apply,Complex.mul_re,Complex.mul_im]
      ring

theorem barEnergy_estimate (φ : Coord n → ℝ) {f : Coord n → ℂ}
    (hf : ContDiff ℝ ∞ f) {η : Coord n → ℝ} (hη : ContDiff ℝ ∞ η)
    (R : ℝ) (hR : ∀ z w, ‖fderiv ℝ η z w‖ ≤ R * ‖w‖) (z : Coord n) :
    η z ^ 2 * barEnergy φ f z ≤
      2 * (barPair φ (cutoffTest η f) f z).re +
      (n * (4 * R ^ 2)) * (‖f z‖ ^ 2 * weight φ z) := by
  let a := fun z => (η z : ℂ)
  have da : DifferentiableAt ℝ a z := (smooth_real hη).differentiable (by simp) z
  have h (j : Fin n) : η z ^ 2 * ‖bar j f z‖ ^ 2 ≤
      2 * (bar j (cutoffTest η f) z * conj (bar j f z)).re + 4 * R ^ 2 * ‖f z‖ ^ 2 := by
    have h₁ := bar_real_bound η (hη.differentiable (by simp)) R hR j z
    change _ ≤ 2 * (bar j (fun x => (a x * a x) * f x) z * _).re + _
    rw [bar_mul j (show DifferentiableAt ℝ (fun x => a x * a x) z from da.mul da) (hf.differentiable (by simp) z),bar_mul j da da]
    refine (scalar_estimate (η z) (bar j f z) (bar j a z) (f z)).trans ?_
    apply add_le_add le_rfl
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h₁ 2) (by norm_num))
      (sq_nonneg _)
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun j _ => h j)
  rw [← Finset.mul_sum,Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hs
  unfold barEnergy
  rw [← mul_assoc]
  refine (mul_le_mul_of_nonneg_right hs (weight_pos φ z).le).trans ?_
  simp only [barPair,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,
    Complex.re_sum]
  exact le_of_eq (by ring)


theorem barEnergy_continuous {φ : Coord n → ℝ} {f : Coord n → ℂ}
    (hφ : ContDiff ℝ ∞ φ) (hf : ContDiff ℝ ∞ f) : Continuous (barEnergy φ f) := by
  unfold barEnergy
  refine Continuous.mul ?_ (smooth_weight hφ).continuous
  exact continuous_finsetSum (f := fun j z => ‖bar j f z‖ ^ 2) Finset.univ
    (fun j _ => (smooth_bar j hf).continuous.norm.pow 2)

theorem barEnergy_nonneg (φ : Coord n → ℝ) (f : Coord n → ℂ) (z : Coord n) :
    0 ≤ barEnergy φ f z :=
  mul_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (weight_pos φ z).le

/-- Test the weighted equation against η² f. The energy inequality
uses only integrability of f itself with the given weight. -/
theorem laplacian_cutoff_bound (φ : Coord n → ℝ) (f : Coord n → ℂ)
    (hφ : ContDiff ℝ ∞ φ) (hf : ContDiff ℝ ∞ f)
    (hL : Integrable (fun z => ‖f z‖ ^ 2 * weight φ z))
    (h0 : ∀ z, laplacian φ f z = 0)
    (η : Coord n → ℝ) (hη : ContDiff ℝ ∞ η) (hc : HasCompactSupport η)
    (R : ℝ) (hR : ∀ z w, ‖fderiv ℝ η z w‖ ≤ R * ‖w‖) :
    (∫ z, η z ^ 2 * barEnergy φ f z) ≤ R ^ 2 * (4 * n * ∫ z, ‖f z‖ ^ 2 * weight φ z) := by
  let u := cutoffTest η f
  have hu := cutoff_smooth hη hf
  have huc := cutoff_compact f hc
  have hI : Integrable (barPair φ u f) := barPair_integrable hφ hu hf huc
  have he : (∫ z, barPair φ u f z) = 0 := by
    have h := laplacian_adjoint φ u f hφ hu hf (.inl huc)
    simpa only [barPair,Finset.sum_mul,h0,map_zero,mul_zero,zero_mul,integral_zero] using h.symm
  have hr : (∫ z, (barPair φ u f z).re) = 0 :=
    (integral_re hI).trans (by rw [he]; rfl)
  have ha : Integrable (fun z => η z ^ 2 * barEnergy φ f z) := by
    have hs : HasCompactSupport (fun z => η z ^ 2 * barEnergy φ f z) :=
      (hc.comp_left (g := fun r : ℝ => r^2) (by simp)).mul_right (f' := barEnergy φ f)
    exact ((hη.continuous.pow 2).mul (barEnergy_continuous hφ hf)).integrable_of_hasCompactSupport hs
  have hb : Integrable (fun z => 2 * (barPair φ u f z).re) := hI.re.const_mul 2
  have hd := hL.const_mul ((n : ℝ) * (4 * R ^ 2))
  refine (integral_mono ha (hb.add hd) (fun z => barEnergy_estimate φ hf hη R hR z)).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add hb hd, integral_const_mul, integral_const_mul, hr]
  exact le_of_eq (by ring)

/-- The smooth square-integrable kernel of the weighted scalar
Dolbeault Laplacian consists of holomorphic functions. -/
theorem laplacian_holomorphic (φ : Coord n → ℝ) (f : Coord n → ℂ)
    (hφ : ContDiff ℝ ∞ φ) (hf : ContDiff ℝ ∞ f)
    (hL : Integrable (fun z => ‖f z‖ ^ 2 * weight φ z))
    (h0 : ∀ z, laplacian φ f z = 0) :
    Differentiable ℂ f := by
  apply holomorphic_of_bar_zero f (hf.differentiable (by simp))
  intro j z
  have hz := vanishing_of_cutoff_bound (barEnergy φ f)
    (barEnergy_continuous hφ hf) (barEnergy_nonneg φ f)
    (4 * n * ∫ z, ‖f z‖ ^ 2 * weight φ z)
    (fun η hη hc R _ => laplacian_cutoff_bound φ f hφ hf hL h0 η hη hc R) z
  unfold barEnergy at hz
  have hs := (mul_eq_zero.mp hz).resolve_right (weight_pos φ z).ne'
  have hj := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg ‖bar i f z‖)).mp
    hs j (Finset.mem_univ j)
  simpa using hj

theorem laplacian_holomorphic_memLp (φ : Coord n → ℝ) (f : Coord n → ℂ)
    (hφ : ContDiff ℝ ∞ φ) (hf : ContDiff ℝ ∞ f)
    (hL : MemLp f 2 (volume.withDensity (fun z => ENNReal.ofReal (weight φ z))))
    (h0 : ∀ z, laplacian φ f z = 0) :
    Differentiable ℂ f := by
  refine laplacian_holomorphic φ f hφ hf ?_ h0
  have hw : Measurable (fun z => ENNReal.ofReal (weight φ z)) :=
    (smooth_weight hφ).continuous.measurable.ennreal_ofReal
  have hi := (integrable_withDensity_iff hw (μ := volume)
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)).mp
      ((show MemLp f (↑(2 : ℕ)) (volume.withDensity (fun z => ENNReal.ofReal (weight φ z)))
        by simpa using hL).integrable_norm_pow (by norm_num))
  simpa only [ENNReal.toReal_ofReal (weight_pos φ _).le] using hi

end ComplexFiberBundle.Geometry.Mabuchi.Bergman
end
