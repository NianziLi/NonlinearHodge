import NonlinearBKNMorphism.Geometry.ParallelTransport.VerticalSmoothedCorrection
import NonlinearBKNMorphism.Geometry.ParallelTransport.UniformQuadraticImage

noncomputable section
open Set Metric Filter ContinuousLinearMap
open scoped ContDiff Topology NNReal

namespace NzLean.HolomorphicConnections.RealBundleTransport.Beltrami

section Jets

variable {E F G Z : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] {x : E} {a b : ℝ}

theorem first_post {f : E → F} (hf : DifferentiableAt ℝ f x)
    (hj : JetAt 1 a f x) (L : F →L[ℝ] G) (hL : ‖L‖ ≤ b) :
    JetAt 1 (b*a) (L ∘ f) x := by
  rw [jet_one] at hj ⊢
  have hb := (norm_nonneg _).trans hL
  rw [Function.comp_apply, fderiv_comp _ L.differentiableAt hf,L.hasFDerivAt.fderiv]
  exact ⟨(L.le_opNorm _).trans (mul_le_mul hL hj.1 (norm_nonneg _) hb),
    (L.opNorm_comp_le _).trans (mul_le_mul hL hj.2 (norm_nonneg _) hb)⟩

theorem first_pull {f : E → F} {g : F → G} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g (f x)) (hj : JetAt 1 a g (f x))
    (h₀ : 1 ≤ b) (h₁ : ‖fderiv ℝ f x‖ ≤ b) : JetAt 1 (a*b) (g ∘ f) x := by
  rw [jet_one] at hj ⊢
  have ha := (norm_nonneg _).trans hj.1
  rw [Function.comp_apply,fderiv_comp x hg hf]
  exact ⟨hj.1.trans (le_mul_of_one_le_right ha h₀),
    ((fderiv ℝ g _).opNorm_comp_le _).trans (mul_le_mul hj.2 h₁ (norm_nonneg _) ha)⟩

theorem JetAt.raise {j : ℕ} {f : E → F} (hj : JetAt j a f x) (h : a ≤ b) : JetAt j b f x :=
  fun i hi => (hj i hi).trans h

theorem first_comp {F₁ : E → G →L[ℝ] Z} {F₂ : E → F →L[ℝ] G}
    (hf : DifferentiableAt ℝ F₁ x) (hg : DifferentiableAt ℝ F₂ x)
    (hj : JetAt 1 a F₁ x) (hk : JetAt 1 b F₂ x) :
    JetAt 1 (2*(a*b)) (fun y => (F₁ y).comp (F₂ y)) x := by
  rw [jet_one] at hj hk ⊢
  have ha := (norm_nonneg _).trans hj.1
  have hb := (norm_nonneg _).trans hk.1
  rw [two_mul]
  refine ⟨((F₁ x).opNorm_comp_le _).trans
    ((mul_le_mul hj.1 hk.1 (norm_nonneg _) ha).trans (le_add_of_nonneg_right (by positivity))),?_⟩
  rw [(hf.hasFDerivAt.clm_comp hg.hasFDerivAt).fderiv]
  apply ContinuousLinearMap.opNorm_le_bound
  · positivity
  intro w
  rw [add_mul]
  have hd₁ := ((fderiv ℝ F₁ x).le_opNorm w).trans
    (mul_le_mul_of_nonneg_right hj.2 (norm_nonneg _))
  have hd₂ := ((fderiv ℝ F₂ x).le_opNorm w).trans
    (mul_le_mul_of_nonneg_right hk.2 (norm_nonneg _))
  have hm := ((F₁ x).opNorm_comp_le _).trans
    (mul_le_mul hj.1 hd₂ (norm_nonneg _) ha)
  have hn := ((fderiv ℝ F₁ x w).opNorm_comp_le _).trans
    (mul_le_mul hd₁ hk.1 (norm_nonneg _) (by positivity))
  rw [← mul_assoc] at hm
  rw [mul_right_comm] at hn
  simp only [add_apply,comp_apply,flip_apply,compL_apply]
  exact (norm_add_le _ _).trans (add_le_add hm hn)

theorem first_inverse [CompleteSpace F]
    {B : E → F →L[ℝ] F} (hb : DifferentiableAt ℝ B x)
    (hj : JetAt 1 3 B x) (hi : (B x).IsInvertible)
    (hl : ‖(B x).inverse‖ ≤ 2) :
    DifferentiableAt ℝ (fun y => (B y).inverse) x ∧
      JetAt 1 12 (fun y => (B y).inverse) x := by
  let V := fun y => (B y).inverse
  have hv : DifferentiableAt ℝ V x :=
    ((hi.contDiffAt_map_inverse (n := 1)).differentiableAt (by simp)).comp x hb
  have hi' : (fun y => (B y).comp (V y)) =ᶠ[𝓝 x] (fun _ => ContinuousLinearMap.id ℝ F) := by
    filter_upwards [hb.continuousAt.eventually hi.eventually_nhds] with y hy
    exact ContinuousLinearMap.ext hy.self_apply_inverse
  have h := (hb.hasFDerivAt.clm_comp hv.hasFDerivAt).unique
    ((hasFDerivAt_const (ContinuousLinearMap.id ℝ F) x (𝕜 := ℝ)).congr_of_eventuallyEq hi')
  refine ⟨hv,jet_one.mpr ⟨hl.trans (by norm_num),?_⟩⟩
  refine (fderiv ℝ V x).opNorm_le_bound (by norm_num) ?_
  intro w
  have eq : (B x).comp (fderiv ℝ V x w) = -(fderiv ℝ B x w).comp (V x) :=
    eq_neg_of_add_eq_zero_left (congrArg (fun q : E →L[ℝ] F →L[ℝ] F => q w) h)
  have he : fderiv ℝ V x w = (V x).comp (-(fderiv ℝ B x w).comp (V x)) := by
    rw [← eq]
    exact ContinuousLinearMap.ext (fun v => (hi.inverse_apply_self _).symm)
  rw [he]
  have bound : ‖V x‖ ≤ 2 := hl
  have bd := ((fderiv ℝ B x).le_opNorm w).trans
    (mul_le_mul_of_nonneg_right (jet_one.mp hj).2 (norm_nonneg _))
  refine ((V x).opNorm_comp_le _).trans ?_
  rw [norm_neg]
  refine (mul_le_mul bound (((fderiv ℝ B x w).opNorm_comp_le _).trans
    (mul_le_mul bd bound (norm_nonneg _) (by positivity))) (norm_nonneg _) zero_le_two).trans ?_
  exact le_of_eq (by ring)

end Jets

variable {m n : ℕ} {x : TotalModel n m} {u : TotalModel n m → Coord m}
    {A : Field n m} {a d p : ℝ}

def delta (u : TotalModel n m → Coord m) (x : TotalModel n m) := -verticalD u x

def extractD (n m : ℕ) : (TotalModel n m →L[ℝ] Coord m) →L[ℝ] EndR m :=
  -(compL ℝ (Coord m) (TotalModel n m) (Coord m)).flip
    (ContinuousLinearMap.inr ℝ (Coord n) (Coord m))

theorem norm_extractD (n m : ℕ) : ‖extractD n m‖ ≤ 1 := by
  refine (extractD n m).opNorm_le_bound zero_le_one ?_
  intro B
  change ‖-B.comp (ContinuousLinearMap.inr ℝ (Coord n) (Coord m))‖ ≤ _
  rw [norm_neg,one_mul]
  refine (B.comp _).opNorm_le_bound (norm_nonneg _) ?_
  intro v
  simpa only [Prod.norm_def,norm_zero,max_eq_right (norm_nonneg _)] using! B.le_opNorm (0,v)

theorem delta_bound (hu : ContDiff ℝ ∞ u) (hd : JetAt 2 d u x) :
    DifferentiableAt ℝ (delta u) x ∧ JetAt 1 d (delta u) x := by
  have hj : JetAt 1 d (fderiv ℝ u) x := by
    intro j h
    rw [norm_iteratedFDeriv_fderiv]
    exact hd _ (Nat.succ_le_succ h)
  have hf := (contDiff_infty_iff_fderiv.mp hu).2.differentiable (by simp) x
  have h := first_post hf hj _ (norm_extractD n m)
  rw [one_mul] at h
  exact ⟨(extractD n m).differentiableAt.comp x hf,h⟩

def doubleI (m : ℕ) : EndR m →L[ℝ] EndR m :=
  (compL ℝ (Coord m) (Coord m) (Coord m) (standard m)).comp
    ((compL ℝ (Coord m) (Coord m) (Coord m)).flip (standard m))

def holCLM (m : ℕ) := (2:ℝ)⁻¹ • (ContinuousLinearMap.id ℝ (EndR m) - doubleI m)

def antiCLM (m : ℕ) := (2:ℝ)⁻¹ • (ContinuousLinearMap.id ℝ (EndR m) + doubleI m)

theorem standard_factor (m : ℕ) : 1 + ‖standard m‖^2 ≤ 2 := by
  have := pow_le_pow_left₀ (norm_nonneg _) (standard_norm m) 2
  linarith

theorem norm_holCLM (m : ℕ) : ‖holCLM m‖ ≤ 2 := by
  refine (holCLM m).opNorm_le_bound zero_le_two ?_
  intro D
  exact (le_add_of_nonneg_right (norm_nonneg (antiPart (standard m) D))).trans
    ((parts_bound _ _).trans (mul_le_mul_of_nonneg_right (standard_factor m) (norm_nonneg _)))

theorem norm_antiCLM (m : ℕ) : ‖antiCLM m‖ ≤ 2 := by
  refine (antiCLM m).opNorm_le_bound zero_le_two ?_
  intro D
  exact (le_add_of_nonneg_left (norm_nonneg (holPart (standard m) D))).trans
    ((parts_bound _ _).trans (mul_le_mul_of_nonneg_right (standard_factor m) (norm_nonneg _)))

def denominator (A : Field n m) (u : TotalModel n m → Coord m) : Field n m :=
  fun y => shift (error (standard m) (A y) (delta u y))

def numerator (A : Field n m) (u : TotalModel n m → Coord m) : Field n m :=
  fun y => residue (standard m) (A y) (delta u y)

def newCoeff (A : Field n m) (u : TotalModel n m → Coord m) : Field n m :=
  fun y => (numerator A u y).comp (denominator A u y).inverse

/-- Bounds in the source coordinates before composing with the inverse.
The numerator is controlled by the first-order error and one product.
The inverse of the denominator has a uniform C¹ bound. -/
theorem newCoeff_first (ha : DifferentiableAt ℝ A x)
    (hu : ContDiff ℝ ∞ u) (ja : JetAt 1 a A x) (jd : JetAt 2 d u x)
    (hp : JetAt 1 p (preError A u) x) (ha₁ : a ≤ 1) (hd₁ : d ≤ 1/4)
    (hi : (denominator A u x).IsInvertible) (hn : ‖(denominator A u x).inverse‖ ≤ 2) :
    DifferentiableAt ℝ (newCoeff A u) x ∧
      JetAt 1 (24 * (p + 4*d*a)) (newCoeff A u) x := by
  obtain ⟨dd,jd'⟩ := delta_bound hu jd
  let C := holCLM m ∘ delta u
  let W := antiCLM m ∘ delta u
  have dc : DifferentiableAt ℝ C x := (holCLM m).differentiableAt.comp x dd
  have dw : DifferentiableAt ℝ W x := (antiCLM m).differentiableAt.comp x dd
  have jc : JetAt 1 (2*d) C x := first_post dd jd' _ (norm_holCLM m)
  have jw : JetAt 1 (2*d) W x := first_post dd jd' _ (norm_antiCLM m)
  let H := fun y => (W y).comp (A y)
  let G := fun y => (C y).comp (A y)
  have dh : DifferentiableAt ℝ H x := dw.clm_comp ha
  have dg : DifferentiableAt ℝ G x := dc.clm_comp ha
  have jh : JetAt 1 (2*(2*d*a)) H x := first_comp dw ha jw ja
  have jg : JetAt 1 (2*(2*d*a)) G x := first_comp dc ha jc ja
  let L := fun _ : TotalModel n m => ContinuousLinearMap.id ℝ (Coord m)
  have jl : JetAt 1 1 L x := by
    rw [jet_one]
    refine ⟨norm_id_le,?_⟩
    rw [(hasFDerivAt_const _ _ (𝕜 := ℝ)).fderiv,norm_zero]
    exact zero_le_one
  have dl : DifferentiableAt ℝ L x := differentiableAt_const _
  have jd'' : JetAt 1 3 (denominator A u) x := by
    have d₀ := (norm_nonneg _).trans (jet_one.mp jd').1
    have hda := mul_le_mul_of_nonneg_left ha₁ d₀
    have lt : 1 + (2*d + 2*(2*d*a)) ≤ 3 := by linarith
    exact (jl.add (jc.add jh dc dh) dl (dc.add dh)).raise lt
  have dif : DifferentiableAt ℝ (denominator A u) x := dl.add (dc.add dh)
  obtain ⟨dv,jv⟩ := first_inverse dif jd'' hi hn
  have ne : numerator A u = preError A u + G := by
    funext y
    change A y + antiPart (standard m) (-verticalD u y) + G y =
      A y - antiPart (standard m) (verticalD u y) + G y
    rw [anti_minus,sub_eq_add_neg]
  have dₚ := preError_diff ha hu
  have dn : DifferentiableAt ℝ (numerator A u) x := ne.symm ▸ dₚ.add dg
  have jn : JetAt 1 (p + 2*(2*d*a)) (numerator A u) x := ne.symm ▸ hp.add jg dₚ dg
  refine ⟨dn.clm_comp dv,?_⟩
  rw [show 24 * (p + 4*d*a) = 2 * ((p + 2*(2*d*a))*12) by ring]
  exact first_comp dn dv jn jv


end NzLean.HolomorphicConnections.RealBundleTransport.Beltrami
