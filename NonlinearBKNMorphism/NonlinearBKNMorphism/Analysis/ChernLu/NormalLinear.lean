import NonlinearBKNMorphism.Analysis.ChernLu.NormalMetric

/-!
# First-order normalization of a Hermitian metric

The complex-linear part of the first jet determines a holomorphic
change of frame. Its inverse and adjoint cancel the first jet on both
sides of the resulting metric matrix.
-/

noncomputable section
namespace NonlinearBKNMorphism.ChernLu.Normal

open Filter Complex
open scoped ContDiff Topology

section LinearPart
variable {V F : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup F] [NormedSpace ℂ F]

def linearPart (L : V →L[ℝ] F) : V →L[ℂ] F where
  toFun v := (2:ℂ)⁻¹ • (L v - I • L (I • v))
  map_add' := by intro u v; simp only [smul_add, map_add]; module
  map_smul' := by
    intro z v
    change _ = z • _
    have hl (w : V) : L (z • w) = (z.re : ℂ) • L w + (z.im : ℂ) • L (I • w) := by
      conv_lhs => rw [← z.re_add_im, add_smul, mul_smul]
      rw [map_add, Complex.coe_smul, Complex.coe_smul, map_smul, map_smul,
        Complex.coe_smul, Complex.coe_smul]
    rw [smul_comm I z, hl, hl, smul_smul I I, I_mul_I, neg_one_smul, map_neg]
    conv_rhs => rw [← z.re_add_im]
    match_scalars <;> ring_nf
    simp [Complex.I_sq]
    ring
  cont := by fun_prop

end LinearPart

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    {M : V → V →L[ℂ] V} {x : V}

local notation "EndC" => V →L[ℂ] V

/-- Coordinates in the normalized frame, as a function of the original
coordinates. -/
def normalGauge (M : V → EndC) (x z : V) : EndC :=
  1 + linearPart (fderiv ℝ M x) (z - x)

theorem normalGauge_center : normalGauge M x x = 1 := by simp [normalGauge]

theorem normalGauge_hol : ContDiffAt ℂ 2 (normalGauge M x) x := by
  unfold normalGauge
  fun_prop

theorem normalGauge_jet : HasFDerivAt (normalGauge M x)
    ((linearPart (fderiv ℝ M x)).restrictScalars ℝ) x := by
  let A := linearPart (fderiv ℝ M x)
  have e : normalGauge M x = fun z => (1 - A x) + A z := by
    funext z
    rw [normalGauge, map_sub]
    change 1 + (A z - A x) = _
    abel
  rw [e]
  exact ((A.hasFDerivAt.restrictScalars ℝ).const_add _)

private theorem derivative_hermitian (h : ∀ᶠ z in 𝓝 x, star (M z) = M z) (v : V) :
    star (fderiv ℝ M x v) = fderiv ℝ M x v := by
  have he := (show (fun z => star (M z)) =ᶠ[𝓝 x] M from h).fderiv_eq (𝕜 := ℝ)
  rw [fderiv_star] at he
  exact DFunLike.congr_fun he v

theorem jet_split (h : ∀ᶠ z in 𝓝 x, star (M z) = M z) (v : V) :
    let A := linearPart (fderiv ℝ M x) v
    star A + A = fderiv ℝ M x v := by
  change star ((2:ℂ)⁻¹ • (fderiv ℝ M x v - I • fderiv ℝ M x (I • v))) +
    (2:ℂ)⁻¹ • (fderiv ℝ M x v - I • fderiv ℝ M x (I • v)) = _
  rw [star_smul, star_sub, star_smul, derivative_hermitian h, derivative_hermitian h]
  simp only [Complex.star_def, map_inv₀, map_ofNat, conj_I]
  module

theorem unit_near {E : Type*} [TopologicalSpace E] {f : E → EndC} {y : E}
    (hf : ContinuousAt f y) (he : f y = 1) : ∀ᶠ z in 𝓝 y, IsUnit (f z) :=
  hf.tendsto.eventually (Units.isOpen.mem_nhds (he.symm ▸ isUnit_one))

theorem inverse_hol {f : V → EndC} (hf : ContDiffAt ℂ 2 f x) (he : f x = 1) :
    ContDiffAt ℂ 2 (fun z => Ring.inverse (f z)) x := by
  have hi : ContDiffAt ℂ 2 Ring.inverse (f x) := by
    rw [he]
    exact contDiffAt_ringInverse ℂ (1 : (EndC)ˣ)
  exact hi.comp _ hf

theorem inverse_smooth {f : V → EndC} (hf : ContDiffAt ℝ 2 f x) (he : f x = 1) :
    ContDiffAt ℝ 2 (fun z => Ring.inverse (f z)) x := by
  have hi : ContDiffAt ℝ 2 Ring.inverse (f x) := by
    rw [he]
    exact contDiffAt_ringInverse ℝ (1 : (EndC)ˣ)
  exact hi.comp _ hf

theorem inverse_jet {f : V → EndC} {L : V →L[ℝ] EndC} (hf : HasFDerivAt f L x) (he : f x = 1) :
    HasFDerivAt (fun z => Ring.inverse (f z)) (-L) x := by
  have hi : HasFDerivAt Ring.inverse (-(ContinuousLinearMap.id ℝ (EndC))) (f x) := by
    rw [he]
    have h := hasFDerivAt_ringInverse (𝕜 := ℝ) (1 : (EndC)ˣ)
    convert h using 1
    ext v w
    simp
  exact hi.comp x hf

def normalized (M : V → EndC) (x z : V) : EndC :=
  let R := Ring.inverse (normalGauge M x z)
  star R * M z * R

theorem normalized_center (he : M x = 1) : normalized M x x = 1 := by
  simp [normalized, normalGauge_center, he]

theorem normalized_smooth (hm : ContDiffAt ℝ 2 M x) :
    ContDiffAt ℝ 2 (normalized M x) x := by
  have hq : ContDiffAt ℂ 2 (normalGauge M x) x := normalGauge_hol
  have hr := inverse_smooth (hq.restrict_scalars ℝ) normalGauge_center
  have hs : ContDiffAt ℝ 2 (fun z => star (Ring.inverse (normalGauge M x z))) x :=
    (starL' ℝ : (EndC) ≃L[ℝ] (EndC)).contDiff.contDiffAt.comp x hr
  exact (hs.mul hm).mul hr

omit [CompleteSpace V] in
private theorem jet_product {R : Type*} [NormedRing R] [NormedAlgebra ℝ R]
    {f g : V → R} {D E : V →L[ℝ] R}
    (hf : HasFDerivAt f D x) (hg : HasFDerivAt g E x) (ef : f x = 1) (eg : g x = 1) :
    HasFDerivAt (f * g) (E + D) x := by
  have h := hf.mul' hg
  rw [ef,eg,MulOpposite.op_one,one_smul,one_smul] at h
  exact h

private theorem jet_cancel {R : Type*} [AddCommGroup R] (a b d : R) (h : b + a = d) : 0 = -a + (d + -b) := by
  rw [← h]
  abel

theorem normalized_jet (hm : ContDiffAt ℝ 2 M x) (he : M x = 1)
    (hh : ∀ᶠ z in 𝓝 x, star (M z) = M z) :
    HasFDerivAt (normalized M x) (0 : V →L[ℝ] EndC) x := by
  have hq : HasFDerivAt (normalGauge M x)
      ((linearPart (fderiv ℝ M x)).restrictScalars ℝ) x := normalGauge_jet
  have hr := inverse_jet hq normalGauge_center
  have e : star (Ring.inverse (normalGauge M x x)) = 1 := by
    rw [normalGauge_center, Ring.inverse_one, star_one]
  have h₁ := jet_product hr.star (hm.differentiableAt (by norm_num)).hasFDerivAt e he
  have h := jet_product h₁ hr (by rw [Pi.mul_apply, e, he, one_mul])
    (by rw [normalGauge_center, Ring.inverse_one])
  convert h using 1
  · rfl
  apply ContinuousLinearMap.ext
  intro v
  change 0 = -linearPart (fderiv ℝ M x) v +
    (fderiv ℝ M x v + star (-linearPart (fderiv ℝ M x) v))
  rw [star_neg]
  exact jet_cancel _ _ _ (jet_split hh v)

theorem normalized_gram :
    ∀ᶠ z in 𝓝 x, ∀ v w, inner ℂ (normalized M x z (normalGauge M x z v))
      (normalGauge M x z w) = inner ℂ (M z v) w := by
  have hq : ContDiffAt ℂ 2 (normalGauge M x) x := normalGauge_hol
  filter_upwards [unit_near hq.continuousAt normalGauge_center] with z hz
  intro v w
  let Q := normalGauge M x z
  let R := Ring.inverse Q
  have h (b : V) : R (Q b) = b :=
    DFunLike.congr_fun (Ring.inverse_mul_cancel Q hz) b
  change inner ℂ (ContinuousLinearMap.adjoint R (M z (R (Q v)))) (Q w) = _
  rw [ContinuousLinearMap.adjoint_inner_left,h,h]

theorem normalized_normalAt (hm : ContDiffAt ℝ 2 M x) (he : M x = 1)
    (hh : ∀ᶠ z in 𝓝 x, star (M z) = M z) :
    NormalAt (fun z => (normalized M x z).restrictScalars ℝ) x := by
  let L := ContinuousLinearMap.restrictScalarsL ℂ V V ℝ ℝ
  refine ⟨L.contDiff.contDiffAt.comp _ (normalized_smooth hm),?_,?_⟩
  · rw [normalized_center he]
    rfl
  · exact (L.hasFDerivAt.comp x (normalized_jet hm he hh)).fderiv.trans
      (by ext; simp)

end NonlinearBKNMorphism.ChernLu.Normal

