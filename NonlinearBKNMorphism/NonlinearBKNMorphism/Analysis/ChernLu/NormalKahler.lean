import NonlinearBKNMorphism.Analysis.ChernLu.NormalLinear
import NonlinearBKNMorphism.Analysis.ChernLu.NormalRaw

/-!
# The Kähler curvature tensor in a normal coordinate chart

Mathlib takes the inner product to be linear in the second argument.
We use the coefficients ⟨G d, c⟩, with holomorphic slot c.  The sign
agrees with the negative of the lowered Chern curvature used by Royden.
-/

noncomputable section
namespace NonlinearBKNMorphism.ChernLu.Normal

open Complex Filter Schwarz
open scoped Topology ComplexConjugate

namespace Kahler

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    {G : V → V →L[ℝ] V} {y : V}

/-- Coefficients with the holomorphic index first. -/
def coeff (G : V → V →L[ℝ] V) (c d z : V) : ℂ := inner ℂ (G z d) c

private theorem dir_coeff (h : DifferentiableAt ℝ G y) (a c d : V) :
    dir (coeff G c d) a y = inner ℂ (dir G a y d) c := by
  unfold dir coeff
  rw [fderiv_inner_apply ℂ (h.clm_apply (differentiableAt_const d)) (differentiableAt_const c),
    fderiv_clm_apply h (differentiableAt_const d)]
  simp

private theorem dir_dir {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {x : E} (h : ContDiffAt ℝ 2 f x) (a b : E) :
    dir (dir f a) b x = fderiv ℝ (fderiv ℝ f) x b a := by
  have hd := (h.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have e := (hd.hasFDerivAt.clm_apply (hasFDerivAt_const a x)).fderiv
  rw [ContinuousLinearMap.comp_zero, zero_add] at e
  exact DFunLike.congr_fun e b

/-- Twice a holomorphic derivative of a metric coefficient. -/
def partialCoeff (G : V → V →L[ℝ] V) (a c d z : V) : ℂ :=
  coeff (dir G a) c d z - I * coeff (dir G (I • a)) c d z

private def H (G : V → V →L[ℝ] V) (y a b c d : V) : ℂ :=
  inner ℂ (fderiv ℝ (fderiv ℝ G) y b a d) c

private theorem dp (h : ContDiffAt ℝ 2 G y) (a b c d : V) :
    dir (partialCoeff G a c d) b y = H G y a b c d - I * H G y (I • a) b c d := by
  have hd (v : V) : DifferentiableAt ℝ (dir G v) y :=
    ((h.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).clm_apply
      (differentiableAt_const v)
  have hc (v : V) : DifferentiableAt ℝ (coeff (dir G v) c d) y :=
    ((hd v).clm_apply (differentiableAt_const d)).inner ℂ (differentiableAt_const c)
  unfold partialCoeff
  rw [dir, fderiv_fun_sub (hc a) ((hc _).const_mul I), fderiv_const_mul (hc (I • a))]
  change dir (coeff (dir G a) c d) b y - I * dir (coeff (dir G (I • a)) c d) b y = _
  rw [dir_coeff (hd _), dir_coeff (hd _), dir_dir h, dir_dir h]
  rfl

/-- The two Wirtinger derivatives of the Gram matrix, in a normal frame. -/
def R (G : V → V →L[ℝ] V) (y a b c d : V) : ℂ :=
  (H G y a b c d - I * H G y (I • a) b c d +
    I * (H G y a (I • b) c d - I * H G y (I • a) (I • b) c d)) / 4

private theorem R_deriv (h : ContDiffAt ℝ 2 G y) (a b c d : V) :
    R G y a b c d =
      (dir (partialCoeff G a c d) b y + I * dir (partialCoeff G a c d) (I • b) y) / 4 := by
  rw [dp h, dp h]
  rfl

/-- Hermitian symmetry of the Gram pairing throughout a neighborhood. -/
def HermitianNear (G : V → V →L[ℝ] V) (y : V) : Prop :=
  ∀ᶠ z in 𝓝 y, ∀ c d, coeff G c d z = conj (coeff G d c z)

private theorem dHermitian (h : DifferentiableAt ℝ G y) (hh : HermitianNear G y)
    (a c d : V) :
    coeff (dir G a) c d y = conj (coeff (dir G a) d c y) := by
  have he : coeff G c d =ᶠ[𝓝 y] conjCLE.toContinuousLinearMap ∘ coeff G d c := by
    filter_upwards [hh] with z hz
    exact hz c d
  have hd : DifferentiableAt ℝ (coeff G d c) y :=
    (h.clm_apply (differentiableAt_const c)).inner ℂ (differentiableAt_const d)
  change inner ℂ (dir G a y d) c = conj (inner ℂ (dir G a y c) d)
  rw [← dir_coeff h, ← dir_coeff h, dir, he.fderiv_eq,
    fderiv_comp _ conjCLE.toContinuousLinearMap.differentiableAt hd,
    ContinuousLinearMap.fderiv]
  rfl

private theorem d2Hermitian (h : ContDiffAt ℝ 2 G y) (hh : HermitianNear G y)
    (a b c d : V) :
    H G y a b c d = conj (H G y a b d c) := by
  have hd : DifferentiableAt ℝ (dir G a) y :=
    ((h.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).clm_apply
      (differentiableAt_const a)
  have he : HermitianNear (dir G a) y := by
    filter_upwards [h.eventually (by simp), hh.eventually_nhds] with z hz h'
    exact dHermitian (hz.differentiableAt (by norm_num)) h' a
  have eq := dHermitian hd he b c d
  unfold coeff at eq
  rw [dir_dir h] at eq
  exact eq

private theorem R_hermitian (h : ContDiffAt ℝ 2 G y) (hh : HermitianNear G y)
    (a b c d : V) :
    R G y a b c d = conj (R G y b a d c) := by
  have hs (r s : V) : H G y r s d c = H G y s r d c := by
    unfold H
    rw [h.isSymmSndFDerivAt (by simp) s r]
  have he (r s : V) : H G y r s c d = conj (H G y s r d c) := by
    rw [d2Hermitian h hh, hs]
  simp only [R, he, map_div₀, map_ofNat, map_add, map_sub, map_mul, conj_I]
  ring

/-- Vanishing of the (2,1) part of the exterior derivative, written in
constant complex coordinate directions throughout a neighborhood. -/
def ClosedAt (G : V → V →L[ℝ] V) (y : V) : Prop :=
  ∀ a c d, partialCoeff G a c d =ᶠ[𝓝 y] partialCoeff G c a d

private def JetSymmetric (G : V → V →L[ℝ] V) (y : V) : Prop :=
  ∀ a c d, fderiv ℝ (partialCoeff G a c d) y = fderiv ℝ (partialCoeff G c a d) y

private theorem R_symm (h : ContDiffAt ℝ 2 G y) (hk : JetSymmetric G y)
    (a b c d : V) : R G y a b c d = R G y c b a d := by
  rw [R_deriv h, R_deriv h]
  simp only [dir, hk a c d]

private theorem R_add (h : ContDiffAt ℝ 2 G y) (hk : JetSymmetric G y)
    (u v b c d : V) : R G y (u + v) b c d = R G y u b c d + R G y v b c d := by
  rw [R_symm h hk (u+v), R_symm h hk u, R_symm h hk v]
  simp only [R, H, inner_add_right]
  ring

private theorem R_mul (h : ContDiffAt ℝ 2 G y) (hk : JetSymmetric G y)
    (s : ℂ) (a b c d : V) : R G y (s • a) b c d = s * R G y a b c d := by
  rw [R_symm h hk (s • a), R_symm h hk a]
  simp only [R, H, inner_smul_right]
  ring

private def tensorOfJet (h : NormalAt G y) (hh : HermitianNear G y) (hk : JetSymmetric G y) :
    KahlerTensor V where
  R := R G y
  add₁ := R_add h.smooth hk
  add₂ u v a c d := by
    rw [R_hermitian h.smooth hh a (u+v), R_add h.smooth hk, map_add,
      R_hermitian h.smooth hh a u, R_hermitian h.smooth hh a v]
  mul₁ := R_mul h.smooth hk
  mul₂ s a b c d := by
    rw [R_hermitian h.smooth hh a (s • b), R_mul h.smooth hk, map_mul,
      R_hermitian h.smooth hh a b]
  symm₁ := R_symm h.smooth hk
  symm₂ a b c d := by
    rw [R_hermitian h.smooth hh a b, R_symm h.smooth hk b, R_hermitian h.smooth hh a d]

/-- The negative of the lowered curvature tensor at the center of
a normal Kähler chart. -/
def tensor (h : NormalAt G y) (hh : HermitianNear G y) (hk : ClosedAt G y) :
    KahlerTensor V :=
  tensorOfJet h hh fun a c d => (hk a c d).fderiv_eq

private theorem R_diag (h : ContDiffAt ℝ 2 G y) (r b : V) :
    R G y r r b b = (inner ℂ (second G y r b) b +
      inner ℂ (second G y (I • r) b) b) / 4 := by
  have he : H G y (I • r) r b b = H G y r (I • r) b b := by
    unfold H
    rw [h.isSymmSndFDerivAt (by simp) r (I • r)]
  rw [R, he, mul_sub, ← mul_assoc I I, I_mul_I, neg_one_mul, sub_neg_eq_add]
  simp only [second, dir_dir h, H]
  ring

/-- The trace over the two real directions equals twice the complex
bisectional term. The factor of two is the one used in Corollary 3.22. -/
theorem fiberTerm_eq (h : NormalAt G y) (hh : HermitianNear G y) (hk : ClosedAt G y)
    (r b : V) : fiberTerm G y r b = 2 * (tensor h hh hk).K r b := by
  change fiberTerm G y r b = 2 * (R G y r r b b).re
  rw [R_diag h.smooth, div_ofNat_re, add_re, fiberTerm]
  ring

/-- Closedness of the fundamental form implies the coordinate symmetry.
The metric convention is ω(d,c) = Im ⟨G d,c⟩. -/
theorem closedAt_of_closed (h : ContDiffAt ℝ 1 G y) (hh : HermitianNear G y)
    (ω : V → Coupling.TwoForm V)
    (hω : ∀ᶠ z in 𝓝 y, DifferentiableAt ℝ ω z ∧ extDeriv ω z = 0)
    (he : ∀ᶠ z in 𝓝 y, ∀ d c, ω z ![d,c] = (coeff G c d z).im) :
    ClosedAt G y := by
  intro a c d
  filter_upwards [h.eventually (by simp), hh.eventually_nhds, hω, he.eventually_nhds]
      with z hz hh' hw he'
  have hd := hz.differentiableAt one_ne_zero
  let D := fun r s t : V => coeff (dir G r) s t z
  have dω (r s t : V) : fderiv ℝ (fun w => ω w ![s,t]) z r = (D r t s).im := by
    have e : (fun w => ω w ![s,t]) =ᶠ[𝓝 z] imCLM ∘ coeff G t s := by
      filter_upwards [he'] with w hw
      exact hw s t
    have hst : DifferentiableAt ℝ (coeff G t s) z :=
      (hd.clm_apply (differentiableAt_const s)).inner ℂ (differentiableAt_const t)
    rw [e.fderiv_eq, fderiv_comp _ imCLM.differentiableAt hst, imCLM.fderiv]
    change (dir (coeff G t s) r z).im = (inner ℂ (dir G r z s) t).im
    rw [dir_coeff hd]
  have cd (r s t : V) : (D r t s).im - (D s t r).im + (D t s r).im = 0 := by
    have e := Coupling.extDeriv_constant_triple z hw.1 r s t
    rw [hw.2, dω, dω, dω] at e
    exact e.symm
  have hi (r s t : V) : D r (I • s) t = I * D r s t := inner_smul_right _ _ _
  have hj (r s t : V) : D r s (I • t) = -I * D r s t := by
    have hc (r s t : V) : D r s t = conj (D r t s) := dHermitian hd hh' r s t
    rw [hc r s, hi, map_mul, conj_I, ← hc]
  have e₁ := cd d c a
  have e₂ := cd d (I • c) (I • a)
  have e₃ := cd d c (I • a)
  have e₄ := cd d (I • c) a
  change D a c d - I * D (I • a) c d = D c a d - I * D (I • c) a d
  simp only [hi, hj, mul_im, mul_re, neg_re, neg_im, I_re, I_im] at e₂ e₃ e₄
  apply Complex.ext
  · simp only [sub_re, mul_re, I_re, I_im]
    linarith only [e₃, e₄]
  · simp only [sub_im, mul_im, I_re, I_im]
    linarith only [e₁, e₂]

section Change

variable {M : V → V →L[ℝ] V} {Q : V → V →L[ℂ] V} {L : V →L[ℂ] V →L[ℂ] V}

private theorem dQ (hq : HasFDerivAt Q L y) (a c : V) :
    dir (fun z => Q z c) a y = L a c := by
  have e := ((hq.clm_apply (hasFDerivAt_const c y)).restrictScalars ℝ).fderiv
  rw [ContinuousLinearMap.comp_zero, zero_add] at e
  exact DFunLike.congr_fun e a

private theorem dcoeffQ (hg : DifferentiableAt ℝ G y)
    (hq : HasFDerivAt Q L y)
    (a c d : V) :
    dir (fun z => coeff G (Q z c) (Q z d) z) a y =
      coeff G (L a c) (Q y d) y + (coeff G (Q y c) (L a d) y +
        coeff (dir G a) (Q y c) (Q y d) y) := by
  have hd (v : V) : DifferentiableAt ℝ (fun z => Q z v) y :=
    (hq.clm_apply (hasFDerivAt_const v y)).differentiableAt.restrictScalars ℝ
  unfold coeff
  rw [dir, fderiv_inner_apply ℂ (hg.clm_apply (hd d)) (hd c),
    fderiv_clm_apply hg (hd d)]
  change inner ℂ (G y (Q y d)) (dir (fun z => Q z c) a y) +
    inner ℂ (G y (dir (fun z => Q z d) a y) + dir G a y (Q y d)) (Q y c) = _
  rw [dQ hq, dQ hq, inner_add_left]

private theorem dchange (hm : DifferentiableAt ℝ M y) (hg : DifferentiableAt ℝ G y)
    (hq : HasFDerivAt Q L y)
    (he : ∀ᶠ z in 𝓝 y, ∀ c d, coeff M c d z = coeff G (Q z c) (Q z d) z) (a c d : V) :
    coeff (dir M a) c d y =
      coeff G (L a c) (Q y d) y + (coeff G (Q y c) (L a d) y +
        coeff (dir G a) (Q y c) (Q y d) y) := by
  have e : coeff M c d =ᶠ[𝓝 y] fun z => inner ℂ (G z (Q z d)) (Q z c) := by
    filter_upwards [he] with z hz
    exact hz c d
  change inner ℂ (dir M a y d) c = _
  rw [← dir_coeff hm, dir, e.fderiv_eq]
  exact dcoeffQ hg hq a c d

private theorem pchange (hm : DifferentiableAt ℝ M y) (hg : DifferentiableAt ℝ G y)
    (hh : ∀ c d, coeff G c d y = conj (coeff G d c y))
    (hq : HasFDerivAt Q L y)
    (he : ∀ᶠ z in 𝓝 y, ∀ c d, coeff M c d z = coeff G (Q z c) (Q z d) z) (a c d : V) :
    partialCoeff M a c d y = partialCoeff G a (Q y c) (Q y d) y +
      2 * coeff G (L a c) (Q y d) y := by
  have hi (u v : V) : coeff G (I • u) v y = I * coeff G u v y := inner_smul_right _ _ _
  have hj (u v : V) : coeff G u (I • v) y = -I * coeff G u v y := by
    rw [hh u, hi, map_mul, conj_I, ← hh]
  rw [partialCoeff, dchange hm hg hq he, dchange hm hg hq he,
    map_smul, _root_.smul_apply, _root_.smul_apply, hi, hj,
    partialCoeff]
  simp only [mul_add, ← mul_assoc, mul_neg, I_mul_I]
  ring

/-- The holomorphic frame need not consist of coordinate vector fields.
At a zero of a matrix field its first derivative is unchanged by a
change of frame equal to the identity there. -/
private theorem dcoeffQ_zero (hg : DifferentiableAt ℝ G y) (h0 : G y = 0)
    (hq : HasFDerivAt Q L y) (hc : Q y = ContinuousLinearMap.id ℂ V) (c d : V) :
    fderiv ℝ (fun z => coeff G (Q z c) (Q z d) z) y = fderiv ℝ (coeff G c d) y := by
  apply ContinuousLinearMap.ext
  intro a
  change dir (fun z => coeff G (Q z c) (Q z d) z) a y = dir (coeff G c d) a y
  rw [dcoeffQ hg hq, dir_coeff hg]
  simp [coeff, h0, hc]

private theorem dpartialQ (h : NormalAt G y)
    (hq : HasFDerivAt Q L y) (hc : Q y = ContinuousLinearMap.id ℂ V) (a c d : V) :
    fderiv ℝ (fun z => partialCoeff G a (Q z c) (Q z d) z) y =
      fderiv ℝ (partialCoeff G a c d) y := by
  have hd (v : V) : DifferentiableAt ℝ (dir G v) y :=
    ((h.smooth.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).clm_apply
      (differentiableAt_const v)
  have hq' (v : V) : DifferentiableAt ℝ (fun z => Q z v) y :=
    (hq.clm_apply (hasFDerivAt_const v y)).differentiableAt.restrictScalars ℝ
  have hu (v : V) : DifferentiableAt ℝ (fun z => coeff (dir G v) (Q z c) (Q z d) z) y :=
    ((hd v).clm_apply (hq' d)).inner ℂ (hq' c)
  have hv (v : V) : DifferentiableAt ℝ (coeff (dir G v) c d) y :=
    ((hd v).clm_apply (differentiableAt_const d)).inner ℂ (differentiableAt_const c)
  have hz (v : V) : dir G v y = 0 := by simp [dir, h.flat]
  unfold partialCoeff
  rw [fderiv_fun_sub (hu a) ((hu _).const_mul I), fderiv_const_mul (hu (I • a)),
    fderiv_fun_sub (hv a) ((hv _).const_mul I), fderiv_const_mul (hv (I • a)),
    dcoeffQ_zero (hd _) (hz _) hq hc, dcoeffQ_zero (hd _) (hz _) hq hc]

/-- A holomorphic change of frame affine in the position variable,
expressed by its constant derivative and the metric pairing. -/
structure AffineFrame (M G : V → V →L[ℝ] V) (y : V)
    (Q : V → V →L[ℂ] V) (L : V →L[ℂ] V →L[ℂ] V) : Prop where
  center : Q y = ContinuousLinearMap.id ℂ V
  deriv : ∀ᶠ z in 𝓝 y, HasFDerivAt Q L z
  gram : ∀ᶠ z in 𝓝 y, ∀ c d, coeff M c d z = coeff G (Q z c) (Q z d) z

private theorem pchange_near (h : NormalAt G y) (hh : HermitianNear G y)
    (hm : ContDiffAt ℝ 1 M y) (hf : AffineFrame M G y Q L) :
    ∀ᶠ z in 𝓝 y, ∀ a c d, partialCoeff M a c d z = partialCoeff G a (Q z c) (Q z d) z +
      2 * coeff G (L a c) (Q z d) z := by
  filter_upwards [h.smooth.eventually (by simp), hh, hm.eventually (by simp),
      hf.deriv, hf.gram.eventually_nhds] with z hg hh' hm' hq he
  exact pchange (hm'.differentiableAt one_ne_zero) (hg.differentiableAt (by norm_num)) hh' hq he

/-- Symmetry of the derivative of the change of frame follows from the
coordinate Kähler equation and the vanishing first jet of G. -/
theorem AffineFrame.symmetric (hf : AffineFrame M G y Q L)
    (h : NormalAt G y) (hh : HermitianNear G y)
    (hm : ContDiffAt ℝ 1 M y) (hk : ClosedAt M y) (a c : V) :
    L a c = L c a := by
  have hp := (pchange_near h hh hm hf).self_of_nhds
  have he (d : V) : inner ℂ d (L a c) = inner ℂ d (L c a) := by
    have e := (hk a c d).self_of_nhds
    rw [hp, hp] at e
    simpa [partialCoeff, coeff, dir, h.flat, h.value, hf.center] using e
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  rw [inner_sub_right, he, sub_self]

private theorem jet_of_affine (h : NormalAt G y) (hh : HermitianNear G y)
    (hm : ContDiffAt ℝ 1 M y) (hk : ClosedAt M y) (hf : AffineFrame M G y Q L) :
    JetSymmetric G y := by
  intro a c d
  have he : (fun z => partialCoeff G a (Q z c) (Q z d) z) =ᶠ[𝓝 y]
      (fun z => partialCoeff G c (Q z a) (Q z d) z) := by
    filter_upwards [pchange_near h hh hm hf, hk a c d] with z hp he
    rw [hp, hp, hf.symmetric h hh hm hk a c] at he
    exact add_right_cancel he
  rw [← dpartialQ h hf.deriv.self_of_nhds hf.center,
    ← dpartialQ h hf.deriv.self_of_nhds hf.center, he.fderiv_eq]

/-- The tensor attached to a normal frame obtained from a Kähler
coordinate metric by a holomorphic affine change of frame. -/
def AffineFrame.tensor (hf : AffineFrame M G y Q L)
    (h : NormalAt G y) (hh : HermitianNear G y)
    (hm : ContDiffAt ℝ 1 M y) (hk : ClosedAt M y) : KahlerTensor V :=
  tensorOfJet h hh (jet_of_affine h hh hm hk hf)

theorem AffineFrame.fiberTerm_eq (hf : AffineFrame M G y Q L)
    (h : NormalAt G y) (hh : HermitianNear G y)
    (hm : ContDiffAt ℝ 1 M y) (hk : ClosedAt M y) (r b : V) :
    fiberTerm G y r b = 2 * (hf.tensor h hh hm hk).K r b := by
  change fiberTerm G y r b = 2 * (R G y r r b b).re
  rw [R_diag h.smooth, div_ofNat_re, add_re, fiberTerm]
  ring

end Change

section Normalization

variable [CompleteSpace V] {M : V → V →L[ℂ] V}

/-- The coordinate metric as a real-linear operator field. -/
abbrev realGram (M : V → V →L[ℂ] V) : V → V →L[ℝ] V :=
  fun z => (M z).restrictScalars ℝ

omit [CompleteSpace V] in
private theorem realGram_smooth (hm : ContDiffAt ℝ 2 M y) :
    ContDiffAt ℝ 1 (realGram M) y :=
  (ContinuousLinearMap.restrictScalarsL ℂ V V ℝ ℝ).contDiff.contDiffAt.comp _
    (hm.of_le (by norm_num))

theorem hermitianNear_of_star (hh : ∀ᶠ z in 𝓝 y, star (M z) = M z) :
    HermitianNear (realGram M) y := by
  filter_upwards [hh] with z hz
  intro c d
  change inner ℂ (M z d) c = conj (inner ℂ (M z c) d)
  rw [inner_conj_symm, ← ContinuousLinearMap.adjoint_inner_left]
  change inner ℂ (M z d) c = inner ℂ (star (M z) d) c
  rw [hz]

private theorem normalized_hermitian (hh : ∀ᶠ z in 𝓝 y, star (M z) = M z) :
    HermitianNear (realGram (normalized M y)) y := by
  apply hermitianNear_of_star
  filter_upwards [hh] with z hz
  simp only [normalized, star_mul, star_star, hz, mul_assoc]

private theorem gauge_affine :
    AffineFrame (realGram M) (realGram (normalized M y)) y
      (normalGauge M y) (linearPart (fderiv ℝ M y)) where
  center := normalGauge_center
  deriv := by
    let A := linearPart (fderiv ℝ M y)
    have e : normalGauge M y = fun z => (1 - A y) + A z := by
      funext z
      rw [normalGauge, map_sub]
      change 1 + (A z - A y) = _
      abel
    rw [e]
    exact Eventually.of_forall fun _ => A.hasFDerivAt.const_add _
  gram := by
    filter_upwards [normalized_gram (M := M) (x := y)] with z hz
    exact fun c d => (hz d c).symm

/-- The coordinate Kähler condition is imposed on M before normalization.
The normal frame itself need not be a coordinate frame. -/
def normalizedTensor (hm : ContDiffAt ℝ 2 M y) (he : M y = 1)
    (hh : ∀ᶠ z in 𝓝 y, star (M z) = M z) (hk : ClosedAt (realGram M) y) :
    KahlerTensor V :=
  gauge_affine.tensor (normalized_normalAt hm he hh) (normalized_hermitian hh)
    (realGram_smooth hm) hk

theorem normalized_fiberTerm_eq (hm : ContDiffAt ℝ 2 M y) (he : M y = 1)
    (hh : ∀ᶠ z in 𝓝 y, star (M z) = M z) (hk : ClosedAt (realGram M) y) (r b : V) :
    fiberTerm (realGram (normalized M y)) y r b =
      2 * (normalizedTensor hm he hh hk).K r b :=
  gauge_affine.fiberTerm_eq (normalized_normalAt hm he hh) (normalized_hermitian hh)
    (realGram_smooth hm) hk r b

end Normalization

section Charts

open Bochner Coupling.Global
open scoped Manifold ContDiff

variable {B S : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    [FiniteDimensional ℂ B] [TopologicalSpace S] [ChartedSpace B S]
    [IsManifold 𝓘(ℂ,B) 1 S]
    (Ω : Subfibrations.TwoForm B S) (hΩ : Subfibrations.Hermitian (baseComplex B S) Ω)
    (hd : Subfibrations.ClosedTwo Ω)

local instance : IsManifold 𝓘(ℝ,B) ∞ S := Graphs.realBaseSmooth B S

/-- The pointwise unitary identification preserves the fundamental form. -/
theorem unitary_im (s : S) (v w : B) :
    val Ω s ![v,w] = (inner ℂ (unitary Ω hΩ s v) (unitary Ω hΩ s w)).im := by
  let g := (baseMetric Ω hΩ).form s
  have he (p : B) : ‖unitary Ω hΩ s p‖ ^ 2 = g p p := unitary_norm Ω hΩ s p
  have hr (p q : B) : g p q = (inner ℂ (unitary Ω hΩ s p) (unitary Ω hΩ s q)).re := by
    have h := he (p + q)
    rw [map_add, norm_add_sq (𝕜 := ℂ), RCLike.re_to_complex, he, he,
      map_add, map_add g] at h
    change g p p + 2 * (inner ℂ (unitary Ω hΩ s p) (unitary Ω hΩ s q)).re +
      g q q = g p p + g q p + (g p q + g q q) at h
    have hs : g p q = g q p := (baseMetric Ω hΩ).symm s p q
    linarith
  have h := hr (I • v) w
  rw [map_smul (unitary Ω hΩ s), inner_smul_left, conj_I, neg_mul, neg_re, I_mul_re, neg_neg] at h
  exact (baseMetric_form Ω hΩ s v w).symm.trans h

private theorem rawMetric_im (s : S) (z : Model B)
    (hz : (unitary Ω hΩ s).symm z ∈ (chartAt B s).target) (d a : Model B) :
    plot Ω ((chartAt B s).symm ∘ (unitary Ω hΩ s).symm) z ![d,a] =
      (coeff (realGram (rawMetric Ω hΩ s)) a d z).im := by
  let c := chartAt B s
  let e := (unitary Ω hΩ s).symm.toContinuousLinearMap.restrictScalars ℝ
  let x := e z
  have hp : MDifferentiableAt 𝓘(ℝ,B) 𝓘(ℝ,B) c.symm (e z) :=
    ((contMDiffOn_chart_symm (n := ∞)).contMDiffAt
      (c.open_target.mem_nhds hz)).mdifferentiableAt (by simp)
  change plot Ω (c.symm ∘ e) z ![d,a] =
    (inner ℂ (ContinuousLinearMap.adjoint (rawMap Ω hΩ s z) (rawMap Ω hΩ s z d)) a).im
  rw [plot_comp Ω hp (e.differentiable z), e.fderiv, ContinuousLinearMap.adjoint_inner_left]
  change val Ω (c.symm x) (D B B c.symm x ∘ e ∘ ![d,a]) =
    (inner ℂ (unitary Ω hΩ (c.symm x) (backD s x (e d)))
      (unitary Ω hΩ (c.symm x) (backD s x (e a)))).im
  rw [← unitary_im]
  congr 1
  funext i
  simp only [Function.comp_apply, backD_real s x hz, c]
  fin_cases i <;> rfl

include hd in
/-- The actual closed form in an arbitrary holomorphic chart yields the
Kähler equation for the metric before changing the tangent frame. -/
theorem rawMetric_closed (s : S) :
    ClosedAt (realGram (rawMetric Ω hΩ s)) (position Ω hΩ s s) := by
  let c := chartAt B s
  let e := (unitary Ω hΩ s).symm.toContinuousLinearMap.restrictScalars ℝ
  let U := e ⁻¹' c.target
  have ho : IsOpen U := c.open_target.preimage e.continuous
  have hx : position Ω hΩ s s ∈ U := by
    change (unitary Ω hΩ s).symm (unitary Ω hΩ s (c s)) ∈ c.target
    rw [ContinuousLinearEquiv.symm_apply_apply]
    exact c.map_source (mem_chart_source B s)
  have hp : ContMDiffOn 𝓘(ℝ,Model B) 𝓘(ℝ,B) ∞ (c.symm ∘ e) U :=
    contMDiffOn_chart_symm.comp e.contDiff.contMDiff.contMDiffOn (fun _ hz => hz)
  obtain ⟨hs, hc⟩ := smooth_closed_plot hΩ.1 hd ho hp
  refine closedAt_of_closed (realGram_smooth (rawMetric_smooth Ω hΩ s))
    (hermitianNear_of_star (Eventually.of_forall (rawMetric_star Ω hΩ s)))
    (plot Ω (c.symm ∘ e)) ?_ ?_
  · filter_upwards [ho.mem_nhds hx] with z hz
    exact ⟨(hs.contDiffAt (ho.mem_nhds hz)).differentiableAt (by simp), hc z hz⟩
  · filter_upwards [ho.mem_nhds hx] with z hz
    exact rawMetric_im Ω hΩ s z hz

/-- The tensor for Royden's estimate, constructed from a Kähler form
and the same affine gauge used for the normal holomorphic frames. -/
def rawTensor (hd : Subfibrations.ClosedTwo Ω) (s : S) : KahlerTensor (Model B) :=
  normalizedTensor (rawMetric_smooth Ω hΩ s) (rawMetric_center Ω hΩ s)
    (Eventually.of_forall (rawMetric_star Ω hΩ s)) (rawMetric_closed Ω hΩ hd s)

theorem raw_fiberTerm_eq (s : S) (r b : Model B) :
    fiberTerm (realGram (normalized (rawMetric Ω hΩ s) (position Ω hΩ s s)))
      (position Ω hΩ s s) r b = 2 * (rawTensor Ω hΩ hd s).K r b :=
  normalized_fiberTerm_eq (rawMetric_smooth Ω hΩ s) (rawMetric_center Ω hΩ s)
    (Eventually.of_forall (rawMetric_star Ω hΩ s)) (rawMetric_closed Ω hΩ hd s) r b

end Charts

end Kahler
end NonlinearBKNMorphism.ChernLu.Normal
