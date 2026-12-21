import NonlinearBKNMorphism.Analysis.Schwarz.Royden

/-!
# From real curvature operators to the Kähler curvature tensor

For a real curvature operator commuting with the complex structure, pair
symmetry transfers the complex structure to the first pair of variables.
Projecting the first variable onto its complex-linear part then gives
the curvature convention used in Royden's inequality.
-/

noncomputable section
namespace NonlinearBKNMorphism.ChernLu.Normal

open Schwarz Complex
open scoped ComplexConjugate InnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (R : V →L[ℝ] V →L[ℝ] V →L[ℝ] V)
    (anti : ∀ a b, R a b = -R b a)
    (jacobi : ∀ a b c, R a b c = R a c b - R b c a)
    (complex : ∀ a b c, R a b (I • c) = I • R a b c)
    (skew : ∀ a b x y, (⟪x,R a b y⟫_ℂ + ⟪R a b x,y⟫_ℂ).re = 0)

section Real
attribute [local instance] InnerProductSpace.complexToReal

private def realCurv (a b x y : V) : ℝ := ⟪y,R a b x⟫_ℝ

include skew in
private theorem realCurv_skew (a b x y : V) :
    realCurv R a b x y = -realCurv R a b y x := by
  unfold realCurv
  rw [real_inner_comm (R a b y) x,real_inner_eq_re_inner ℂ,real_inner_eq_re_inner ℂ]
  have h := skew a b y x
  rw [Complex.add_re] at h
  exact eq_neg_of_add_eq_zero_left h

include jacobi skew in
private theorem realCurv_pair (a b x y : V) :
    realCurv R a b x y = realCurv R x y a b := by
  have h (i j k l : V) : realCurv R i j k l = realCurv R i k j l - realCurv R j k i l := by
    rw [realCurv,jacobi,inner_sub_right]
    rfl
  have s := realCurv_skew R skew
  linarith only [h a b x y,h a x y b,h b x y a,h a b y x,
    s a x b y,s b x a y,s a y x b,s b y x a,s x y b a,s a b x y]

include jacobi complex skew in
/-- Pair symmetry and complex linearity in the third variable imply type (1,1). -/
theorem cartanHermitian (a b : V) : R (I • a) b = R (I • b) a := by
  ext x
  apply ext_inner_left ℝ
  intro y
  change realCurv R (I • a) b x y = realCurv R (I • b) a x y
  rw [realCurv_pair R jacobi skew (I • a),realCurv_pair R jacobi skew (I • b),
    realCurv_skew R skew x y (I • b)]
  unfold realCurv
  rw [complex,real_inner_eq_re_inner ℂ,real_inner_eq_re_inner ℂ,inner_smul_right,
    inner_smul_left,conj_I,neg_mul,map_neg,neg_neg]

end Real

private def cartanPart (a b x y : V) : ℂ :=
  (⟪y,R a b x⟫_ℂ - I * ⟪y,R (I • a) b x⟫_ℂ) / 2

include complex skew in
private theorem cartan_skew_conj (a b x y : V) :
    conj ⟪x,R a b y⟫_ℂ = -⟪y,R a b x⟫_ℂ := by
  rw [inner_conj_symm]
  apply eq_neg_of_add_eq_zero_left
  rw [add_comm]
  apply Complex.ext
  · exact skew a b y x
  · have h := skew a b y (I • x)
    rw [complex,inner_smul_right,inner_smul_right,← mul_add,I_mul_re] at h
    exact neg_eq_zero.mp h

include complex in
private theorem cartan_complex (a b : V) (z : ℂ) (x : V) :
    R a b (z • x) = z • R a b x := by
  rw [← z.re_add_im,add_smul,add_smul,mul_smul,mul_smul]
  simp only [Complex.coe_smul,map_add,map_smul,complex]

include anti jacobi complex skew

private theorem cartanPart_conj (a b x y : V) :
    cartanPart R a b x y = conj (cartanPart R b a y x) := by
  simp only [cartanPart,map_div₀,map_ofNat,map_sub,map_mul,conj_I,
    cartan_skew_conj R complex skew]
  rw [anti b a,neg_apply,inner_neg_right,cartanHermitian R jacobi complex skew b a]
  ring

private theorem cartanPart_symm (a b x y : V) :
    cartanPart R a b x y = cartanPart R x b a y := by
  have hi := cartanHermitian R jacobi complex skew
  unfold cartanPart
  rw [hi a b,hi x b,jacobi a b x,jacobi (I • b) a x,anti b x,neg_apply,complex]
  simp only [inner_sub_right,inner_neg_right,inner_smul_right,mul_sub,← mul_assoc,I_mul_I]
  ring

private theorem cartanPart_add (u v b x y : V) :
    cartanPart R (u+v) b x y = cartanPart R u b x y + cartanPart R v b x y := by
  have hs := cartanPart_symm R anti jacobi complex skew
  rw [hs (u+v),hs u,hs v]
  simp only [cartanPart,map_add,inner_add_right]
  ring

private theorem cartanPart_mul (z : ℂ) (a b x y : V) :
    cartanPart R (z • a) b x y = z * cartanPart R a b x y := by
  have hs := cartanPart_symm R anti jacobi complex skew
  rw [hs (z • a),hs a]
  simp only [cartanPart,cartan_complex R complex,inner_smul_right]
  ring

/-- The complex-linear part in the first argument of the lowered Cartan
curvature. The real skew-adjointness assumption suffices. -/
def cartanTensor : KahlerTensor V where
  R := cartanPart R
  add₁ := cartanPart_add R anti jacobi complex skew
  add₂ u v a c d := by
    have h := cartanPart_conj R anti jacobi complex skew
    rw [h a (u+v),cartanPart_add R anti jacobi complex skew,map_add,h a u,h a v]
  mul₁ := cartanPart_mul R anti jacobi complex skew
  mul₂ s a b c d := by
    have h := cartanPart_conj R anti jacobi complex skew
    rw [h a (s • b),cartanPart_mul R anti jacobi complex skew,map_mul,h a b]
  symm₁ := cartanPart_symm R anti jacobi complex skew
  symm₂ a b c d := by
    have h := cartanPart_conj R anti jacobi complex skew
    rw [h a b,cartanPart_symm R anti jacobi complex skew b,h a d]

theorem cartanTensor_apply (a b x y : V) :
    (cartanTensor R anti jacobi complex skew).R a b x y =
      (⟪y,R a b x⟫_ℂ - I * ⟪y,R (I • a) b x⟫_ℂ) / 2 := rfl

/-- Alternating the first two arguments recovers the real curvature operator. -/
theorem cartanTensor_tensor (a b x y : V) :
    ⟪y,R a b x⟫_ℂ = (cartanTensor R anti jacobi complex skew).R a b x y -
      (cartanTensor R anti jacobi complex skew).R b a x y := by
  rw [cartanTensor_apply,cartanTensor_apply,anti b a,neg_apply,inner_neg_right,
    cartanHermitian R jacobi complex skew b a]
  ring

end NonlinearBKNMorphism.ChernLu.Normal
