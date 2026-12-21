import NonlinearBKNMorphism.Analysis.ChernLu.NormalSchwarz

/-!
# Covariant derivatives under holomorphic changes to normal frames

The first jet of the change of frame recovers the Chern symbol in
the original chart. In the Kähler case symmetry of this first jet
comes from the chart Hessian and the symmetry at the normal centre.
-/

noncomputable section
namespace NonlinearBKNMorphism.ChernLu.Normal

open Complex Filter
open scoped Topology ContDiff

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]


section Gram

variable {M G T : V → (V →L[ℂ] V)} {p : V}

theorem gram_operator (M G T : (V →L[ℂ] V))
    (he : ∀ a b, inner ℂ (M a) b = inner ℂ (G (T a)) (T b)) :
    M = star T * G * T := by
  apply ContinuousLinearMap.ext
  intro a
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  rw [inner_sub_left, he]
  change inner ℂ (G (T a)) _ - inner ℂ (ContinuousLinearMap.adjoint T (G (T a))) _ = _
  rw [ContinuousLinearMap.adjoint_inner_left, sub_self]

set_option maxHeartbeats 650000 in
theorem gram_derivative (hg : HasFDerivAt G (0 : V →L[ℝ] (V →L[ℂ] V)) p) (h₀ : G p = 1)
    (ht : DifferentiableAt ℂ T p)
    (he : ∀ᶠ z in 𝓝 p, M z = star (T z) * G z * T z) (v : V) :
    fderiv ℝ M p v = star (T p) * fderiv ℂ T p v + star (fderiv ℂ T p v) * T p := by
  have h := ht.hasFDerivAt.restrictScalars ℝ
  have h' := (h.star.mul' hg).mul' h
  have hj := (h'.congr_of_eventuallyEq (f₁ := M) he).fderiv
  rw [hj]
  simp only [_root_.add_apply, _root_.smul_apply, _root_.zero_apply, Pi.mul_apply,
    h₀, mul_one, smul_eq_mul, mul_zero, zero_add, MulOpposite.op_one, one_smul]
  rfl

theorem gram_linearPart (hg : HasFDerivAt G (0 : V →L[ℝ] (V →L[ℂ] V)) p) (h₀ : G p = 1)
    (ht : DifferentiableAt ℂ T p)
    (he : ∀ᶠ z in 𝓝 p, M z = star (T z) * G z * T z) (v : V) :
    linearPart (fderiv ℝ M p) v = star (T p) * fderiv ℂ T p v := by
  change (2 : ℂ)⁻¹ • (fderiv ℝ M p v - I • fderiv ℝ M p (I • v)) = _
  rw [gram_derivative hg h₀ ht he, gram_derivative hg h₀ ht he,
    map_smul, star_smul, star_def, conj_I, mul_smul_comm, smul_mul_assoc]
  simp only [smul_add, smul_smul, I_mul_I, mul_neg, neg_neg, neg_one_smul, one_smul]
  module

theorem symbol_change [FiniteDimensional ℂ V] (hg : HasFDerivAt G (0 : V →L[ℝ] (V →L[ℂ] V)) p) (h₀ : G p = 1)
    (ht : DifferentiableAt ℂ T p)
    (he : ∀ᶠ z in 𝓝 p, M z = star (T z) * G z * T z)
    (hi : IsUnit (M p)) (v w a : V)
    (ha : M p a = linearPart (fderiv ℝ M p) v w) :
    T p a = fderiv ℂ T p v w := by
  have hu := he.self_of_nhds
  rw [h₀, mul_one] at hu
  rw [gram_linearPart hg h₀ ht he, hu] at ha
  rw [hu] at hi
  have hs : Function.Surjective (star (T p)).toLinearMap := by
    intro y
    exact ⟨T p (Ring.inverse (star (T p) * T p) y), DFunLike.congr_fun
      (Ring.mul_inverse_cancel _ hi) y⟩
  exact (LinearMap.injective_iff_surjective (f := (star (T p)).toLinearMap)).mpr hs ha

end Gram

section Change

variable {z : V → V} {M : V → (V →L[ℂ] V)} {p : V}

/-- Tangent coordinates in the normal frame at the centre of a second chart. -/
def change (M : V → (V →L[ℂ] V)) (z : V → V) (p x : V) : (V →L[ℂ] V) :=
  normalGauge M (z p) (z x) * fderiv ℂ z x

theorem change_center :
    change M z p p = fderiv ℂ z p := by rw [change, normalGauge_center, one_mul]

theorem change_smooth (hz : ContDiffAt ℂ 3 z p) :
    ContDiffAt ℂ 2 (change M z p) p :=
  (normalGauge_hol.comp _ (hz.of_le (by norm_num))).mul (hz.fderiv_right le_rfl)

set_option maxHeartbeats 650000 in
theorem change_deriv (hz : ContDiffAt ℂ 3 z p) (a b : V) :
    fderiv ℂ (change M z p) p a b =
      fderiv ℂ (fderiv ℂ z) p a b +
      linearPart (fderiv ℝ M (z p)) (fderiv ℂ z p a) (fderiv ℂ z p b) := by
  let L := linearPart (fderiv ℝ M (z p))
  have hq : HasFDerivAt (normalGauge M (z p)) L (z p) := by
    have h : normalGauge M (z p) = fun x => (1 - L (z p)) + L x := by
      funext x
      rw [normalGauge, map_sub]
      change 1 + (L x - L (z p)) = _
      abel
    rw [h]
    exact L.hasFDerivAt.const_add _
  have hdz := (hz.fderiv_right (m := 2) le_rfl).differentiableAt (by simp)
  have h := (hq.comp p (hz.differentiableAt (by simp)).hasFDerivAt).mul' hdz.hasFDerivAt
  change fderiv ℂ ((normalGauge M (z p) ∘ z) * fderiv ℂ z) p a b = _
  rw [h.fderiv]
  simp only [_root_.add_apply, _root_.smul_apply, Function.comp_apply, normalGauge_center,
    one_smul, ContinuousLinearMap.comp_apply]
  rfl

theorem gauge_symmetric (hm : ContDiffAt ℝ 2 M (z p)) (he : M (z p) = 1)
    (hstar : ∀ᶠ w in 𝓝 (z p), star (M w) = M w)
    (hc : Kahler.ClosedAt (Kahler.realGram M) (z p)) (a b : V) :
    linearPart (fderiv ℝ M (z p)) a b = linearPart (fderiv ℝ M (z p)) b a := by
  let y := z p
  let L := linearPart (fderiv ℝ M y)
  have hf : Kahler.AffineFrame (Kahler.realGram M)
      (Kahler.realGram (normalized M y)) y (normalGauge M y) L := by
    refine ⟨normalGauge_center, ?_, ?_⟩
    · have h : normalGauge M y = fun x => (1 - L y) + L x := by
        funext x
        rw [normalGauge, map_sub]
        change 1 + (L x - L y) = _
        abel
      rw [h]
      exact Eventually.of_forall fun _ => L.hasFDerivAt.const_add _
    · filter_upwards [normalized_gram (M := M) (x := y)] with x hx
      exact fun c d => (hx d c).symm
  have hs : ∀ᶠ w in 𝓝 y, star (normalized M y w) = normalized M y w := by
    filter_upwards [hstar] with w hw
    simp only [normalized, star_mul, star_star, hw, mul_assoc]
  exact hf.symmetric (normalized_normalAt hm he hstar) (Kahler.hermitianNear_of_star hs)
    ((ContinuousLinearMap.restrictScalarsL ℂ V V ℝ ℝ).contDiff.contDiffAt.comp _
      (hm.of_le (by norm_num))) hc a b

theorem change_symmetric (hz : ContDiffAt ℂ 3 z p)
    (hm : ContDiffAt ℝ 2 M (z p)) (he : M (z p) = 1)
    (hstar : ∀ᶠ w in 𝓝 (z p), star (M w) = M w)
    (hc : Kahler.ClosedAt (Kahler.realGram M) (z p)) (a b : V) :
    fderiv ℂ (change M z p) p a b = fderiv ℂ (change M z p) p b a := by
  rw [change_deriv hz, change_deriv hz, hz.isSymmSndFDerivAt (by norm_num) a b,
    gauge_symmetric hm he hstar hc]

end Change

end NonlinearBKNMorphism.ChernLu.Normal
