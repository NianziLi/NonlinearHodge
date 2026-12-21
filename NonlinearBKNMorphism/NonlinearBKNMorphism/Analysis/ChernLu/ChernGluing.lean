import NonlinearBKNMorphism.Analysis.ChernLu.TorsionIntegral

/-!
# Chern connections on overlapping unitary charts

Represent a common holomorphic frame by the matrices J and K in two
unitary trivializations. Differentiating its Gram matrix along X and iX
recovers both pairings involving the covariant derivative separately.
This gives the connection transformation law without assuming it.
-/

noncomputable section
namespace NonlinearBKNMorphism.ChernLu

open Complex Filter MeasureTheory
open scoped Manifold Topology ContDiff

namespace Chern

variable {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W]

local notation "MatrixFrame" => (E → W ≃L[ℂ] W)

def realMatrix (J : MatrixFrame) (x : E) : W →L[ℝ] W :=
  (J x).toContinuousLinearMap.restrictScalars ℝ

def gram (J : MatrixFrame) (x : E) (a b : W) : ℂ :=
  inner ℂ (J x a) (J x b)

/-- Covariant derivative of a constant column of a holomorphic frame. -/
def column (J : MatrixFrame) (A : E → W → W) (x X : E) (a : W) : W :=
  fderiv ℝ (realMatrix J) x X a + A X (J x a)

/-- The two defining properties of the Chern connection at x, with
the connection written in unitary coordinates. -/
structure At (J : MatrixFrame) (A : E → W → W) (x : E) : Prop where
  diff : DifferentiableAt ℝ (realMatrix J) x
  metric : ∀ X a b, inner ℂ (A X a) b + inner ℂ a (A X b) = 0
  hol : ∀ X a, column J A x (I • X) a = I • column J A x X a

variable {J K : E → W ≃L[ℂ] W} {A B : E → W → W} {x : E}

theorem At.gram_derivative (h : At J A x) (X : E) (a b : W) :
    fderiv ℝ (fun y => gram J y a b) x X =
      inner ℂ (column J A x X a) (J x b) + inner ℂ (J x a) (column J A x X b) := by
  have ha := h.diff.hasFDerivAt.clm_apply (hasFDerivAt_const a x)
  have hb := h.diff.hasFDerivAt.clm_apply (hasFDerivAt_const b x)
  change fderiv ℝ (fun y => inner ℂ (realMatrix J y a) (realMatrix J y b)) x X = _
  rw [(ha.inner ℂ hb).fderiv]
  simp only [column, inner_add_left, inner_add_right, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply, fderivInnerCLM_apply, _root_.add_apply, ContinuousLinearMap.flip_apply,
    _root_.zero_apply, map_zero, zero_add]
  change inner ℂ (J x a) (fderiv ℝ (realMatrix J) x X b) +
    inner ℂ (fderiv ℝ (realMatrix J) x X a) (J x b) = _
  rw [add_add_add_comm, h.metric, add_zero, add_comm]

private theorem separate {a b c d : ℂ} (h : a + b = c + d)
    (hI : -I * a + I * b = -I * c + I * d) : a = c := by
  apply mul_left_cancel₀ (show (2 : ℂ) * I ≠ 0 by simp)
  linear_combination I * h - hI

/-- The Gram matrix determines the pairing with every covariant
derivative of the common holomorphic frame. -/
theorem pairing (hJ : At J A x) (hK : At K B x) (he : gram J =ᶠ[𝓝 x] gram K)
    (X : E) (a b : W) :
    inner ℂ (column J A x X a) (J x b) = inner ℂ (column K B x X a) (K x b) := by
  have h : (fun y => gram J y a b) =ᶠ[𝓝 x] (fun y => gram K y a b) :=
    he.mono fun _ hy => congrFun (congrFun hy _) _
  have d (Z : E) := DFunLike.congr_fun (h.fderiv_eq (𝕜 := ℝ)) Z
  simp only [hJ.gram_derivative, hK.gram_derivative] at d
  refine separate (d X) ?_
  simpa only [hJ.hol, hK.hol, inner_smul_left, inner_smul_right, conj_I] using d (I • X)

private def unitaryAt (J K : MatrixFrame) (y : E) (h : gram J y = gram K y) :
    W ≃ₗᵢ[ℂ] W where
  toLinearEquiv := ((J y).symm.trans (K y)).toLinearEquiv
  norm_map' a := by
    have he : inner ℂ (J y ((J y).symm a)) (J y ((J y).symm a)) =
        inner ℂ (K y ((J y).symm a)) (K y ((J y).symm a)) :=
      congrFun (congrFun h _) _
    rw [(J y).apply_symm_apply] at he
    change ‖K y ((J y).symm a)‖ = ‖a‖
    rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), norm_eq_sqrt_re_inner (𝕜 := ℂ) a, he]

/-- The unitary transition K J⁻¹ on the overlap. -/
def unitary (J K : MatrixFrame) (y : E) : W ≃ₗᵢ[ℂ] W := by
  classical
  exact if h : gram J y = gram K y then unitaryAt J K y h else .refl ℂ W

omit [NormedAddCommGroup E] [NormedSpace ℂ E] in
theorem unitary_apply {y : E} (h : gram J y = gram K y) (b : W) :
    unitary J K y b = K y ((J y).symm b) := by
  classical
  rw [unitary, dite_eq_left h]
  rfl

omit [NormedAddCommGroup E] [NormedSpace ℂ E] in
theorem unitary_column {y : E} (h : gram J y = gram K y) (b : W) :
    unitary J K y (J y b) = K y b := by rw [unitary_apply h, (J y).symm_apply_apply]

theorem column_change (hJ : At J A x) (hK : At K B x) (he : gram J =ᶠ[𝓝 x] gram K)
    (X : E) (a : W) :
    unitary J K x (column J A x X a) = column K B x X a := by
  apply ext_inner_right ℂ
  intro z
  obtain ⟨b,rfl⟩ := (K x).surjective z
  rw [← unitary_column he.self_of_nhds b, (unitary J K x).inner_map_map,
    unitary_column he.self_of_nhds b]
  exact pairing hJ hK he X a b

def unitaryMatrix (J K : MatrixFrame) (y : E) : W →L[ℝ] W :=
  (unitary J K y).toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ

variable [CompleteSpace W]

theorem unitary_diff (hJ : At J A x) (hK : At K B x) (he : gram J =ᶠ[𝓝 x] gram K) :
    DifferentiableAt ℝ (unitaryMatrix J K) x := by
  have hi : DifferentiableAt ℝ ContinuousLinearMap.inverse (realMatrix J x) :=
    (contDiffAt_map_inverse (n := 1) ((J x).restrictScalars ℝ)).differentiableAt one_ne_zero
  apply (hK.diff.clm_comp (hi.comp _ hJ.diff)).congr_of_eventuallyEq
  filter_upwards [he] with y hy
  ext b
  change unitary J K y b = K y ((ContinuousLinearMap.inverse
    (((J y).restrictScalars ℝ).toContinuousLinearMap)) b)
  rw [unitary_apply hy, ContinuousLinearMap.inverse_equiv]
  rfl

/-- The inhomogeneous connection law follows by differentiating K = UJ. -/
theorem change (hJ : At J A x) (hK : At K B x) (he : gram J =ᶠ[𝓝 x] gram K)
    (X : E) (b : W) :
    fderiv ℝ (unitaryMatrix J K) x X b + B X (unitary J K x b) =
      unitary J K x (A X b) := by
  obtain ⟨a,rfl⟩ := (J x).surjective b
  have hw : realMatrix K =ᶠ[𝓝 x] fun y => (unitaryMatrix J K y).comp (realMatrix J y) := by
    filter_upwards [he] with y hy
    ext w
    exact (unitary_column hy w).symm
  have hu := (unitary_diff hJ hK he).hasFDerivAt
  have hp := (hu.clm_comp hJ.diff.hasFDerivAt).congr_of_eventuallyEq hw
  have hd : fderiv ℝ (realMatrix K) x X a =
      unitary J K x (fderiv ℝ (realMatrix J) x X a) +
      fderiv ℝ (unitaryMatrix J K) x X (J x a) :=
    DFunLike.congr_fun (DFunLike.congr_fun hp.fderiv X) a
  have h := column_change hJ hK he X a
  unfold column at h
  rw [map_add, hd, add_assoc, ← unitary_column he.self_of_nhds a] at h
  exact (add_left_cancel h).symm

/-- Express the source holomorphic frame in the target trivialization,
using the holomorphic transition H between the two holomorphic frames. -/
def compareFrame (K H : MatrixFrame) (P : E → E) (y : E) : W ≃L[ℂ] W :=
  (H y).trans (K (P y))

omit [CompleteSpace W] in
theorem At.pull {P : E → E} {H : E → W ≃L[ℂ] W}
    (hK : At K B (P x)) (hP : DifferentiableAt ℂ P x)
    (hH : DifferentiableAt ℂ (fun y => (H y).toContinuousLinearMap) x) :
    At (compareFrame K H P) (fun X => B (fderiv ℝ P x X)) x := by
  have hR : DifferentiableAt ℂ (realMatrix H) x :=
    (ContinuousLinearMap.restrictScalarsL ℂ W W ℝ ℂ).differentiableAt.comp x hH
  have hP' := hP.restrictScalars ℝ
  have hR' := hR.restrictScalars ℝ
  have hL := hK.diff.comp x hP'
  refine ⟨hL.clm_comp hR', fun X => hK.metric _, ?_⟩
  intro X a
  have h₁ : fderiv ℝ P x (I • X) = I • fderiv ℝ P x X := by
    rw [hP.fderiv_restrictScalars ℝ]
    exact map_smul (fderiv ℂ P x) I X
  have h₂ : fderiv ℝ (realMatrix H) x (I • X) a =
      I • fderiv ℝ (realMatrix H) x X a := by
    rw [hR.fderiv_restrictScalars ℝ]
    exact DFunLike.congr_fun (map_smul (fderiv ℂ (realMatrix H) x) I X) a
  have e (Y : E) : column (compareFrame K H P) (fun Z => B (fderiv ℝ P x Z)) x Y a =
      K (P x) (fderiv ℝ (realMatrix H) x Y a) +
        column K B (P x) (fderiv ℝ P x Y) (H x a) := by
    have hd := ((hK.diff.hasFDerivAt.comp x hP'.hasFDerivAt).clm_comp
      hR'.hasFDerivAt).fderiv
    have hx : fderiv ℝ (realMatrix (compareFrame K H P)) x Y a =
        K (P x) (fderiv ℝ (realMatrix H) x Y a) +
        fderiv ℝ (realMatrix K) (P x) (fderiv ℝ P x Y) (H x a) :=
      DFunLike.congr_fun (DFunLike.congr_fun hd Y) a
    unfold column
    rw [hx, add_assoc]
    rfl
  rw [e, e, h₁, h₂, map_smul, hK.hol, smul_add]

section Regularity

private def rightDerivative (J : MatrixFrame) (X : E) (a : W) (y : E) : W :=
  fderiv ℝ (realMatrix J) y X ((J y).symm a)

omit [CompleteSpace W] in
private theorem directional_pair (h : At J A x) (X : E) (a b : W) :
    inner ℂ (A X a) b =
      (-(I * inner ℂ (rightDerivative J X a x) b) -
        inner ℂ (rightDerivative J (I • X) a x) b +
        I * inner ℂ a (rightDerivative J X b x) -
        inner ℂ a (rightDerivative J (I • X) b x)) / (2 * I) := by
  have hY (c : W) : A (I • X) c =
      I • (rightDerivative J X c x + A X c) - rightDerivative J (I • X) c x := by
    have hc := h.hol X ((J x).symm c)
    unfold column at hc
    rw [(J x).apply_symm_apply, add_comm] at hc
    exact eq_sub_of_add_eq hc
  have hy := h.metric (I • X) a b
  rw [hY a, hY b, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
    inner_add_left, inner_add_right, conj_I] at hy
  rw [eq_div_iff (show (2 : ℂ) * I ≠ 0 by simp)]
  linear_combination I * h.metric X a b - hy

private theorem smooth_rightDerivative (hJ : ContDiffAt ℝ 2 (realMatrix J) x)
    (X : E) (a : W) : ContDiffAt ℝ 1 (rightDerivative J X a) x := by
  have hi : ContDiffAt ℝ 1 ContinuousLinearMap.inverse (realMatrix J x) :=
    contDiffAt_map_inverse ((J x).restrictScalars ℝ)
  have he : (fun y => (J y).symm a) =
      fun y => ContinuousLinearMap.inverse (realMatrix J y) a := by
    funext y
    change (J y).symm a = (ContinuousLinearMap.inverse
      (((J y).restrictScalars ℝ).toContinuousLinearMap)) a
    rw [ContinuousLinearMap.inverse_equiv]
    rfl
  have hp : ContDiffAt ℝ 1 (fun y => (J y).symm a) x := by
    rw [he]
    exact (hi.comp _ (hJ.of_le (by norm_num))).clm_apply contDiffAt_const
  exact ((hJ.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).clm_apply hp

private theorem smooth_pair {R : E → W →L[ℝ] W}
    (hJ : ContDiffAt ℝ 2 (realMatrix J) x) (X : E)
    (h : ∀ᶠ y in 𝓝 x, ∃ A, At J A y ∧ ∀ a, R y a = A X a) (a b : W) :
    ContDiffAt ℝ 1 (fun y => inner ℂ (R y a) b) x := by
  have hd := smooth_rightDerivative hJ
  have ha (Z : E) := ContDiffAt.inner ℂ (hd Z a) (contDiffAt_const (c := b))
  have hb (Z : E) := ContDiffAt.inner ℂ (contDiffAt_const (c := a)) (hd Z b)
  apply (((((contDiffAt_const (c := I)).mul (ha X)).neg.sub (ha (I • X))).add
    ((contDiffAt_const (c := I)).mul (hb X))).sub (hb (I • X))).div_const
      (2 * I) |>.congr_of_eventuallyEq
  filter_upwards [h] with y hy
  obtain ⟨A,hA,he⟩ := hy
  exact (congrArg (fun w => inner ℂ w b) (he a)).trans (directional_pair hA X a b)

variable [FiniteDimensional ℂ W]

local instance : InnerProductSpace ℝ W := InnerProductSpace.rclikeToReal ℂ W
local instance : FiniteDimensional ℝ W := Module.Finite.trans (R := ℝ) ℂ W

omit [CompleteSpace W] in
/-- Differentiability of the connection follows from the two defining
Chern conditions and the C² regularity of the change of frame. -/
theorem smooth_component {R : E → W →L[ℝ] W}
    (hJ : ContDiffAt ℝ 2 (realMatrix J) x) (X : E)
    (h : ∀ᶠ y in 𝓝 x, ∃ A, At J A y ∧ ∀ a, R y a = A X a) :
    ContDiffAt ℝ 1 R x := by
  let e := stdOrthonormalBasis ℝ W
  have hp (a b : W) : ContDiffAt ℝ 1 (fun y => inner ℝ b (R y a)) x := by
    have he : (fun y => inner ℝ b (R y a)) =
        fun y => (inner ℂ (R y a) b).re := by
      funext y
      rw [real_inner_comm, real_inner_eq_re_inner ℂ]
      rfl
    rw [he]
    exact reCLM.contDiff.contDiffAt.comp x (smooth_pair hJ X h a b)
  have hs (a : W) : ContDiffAt ℝ 1 (fun y => R y a) x := by
    have he (y : E) : R y a = ∑ i, inner ℝ (e i) (R y a) • e i := by
      simp only [← e.repr_apply_apply, e.sum_repr]
    apply ContDiffAt.congr_of_eventuallyEq _ (Eventually.of_forall he)
    apply ContDiffAt.sum
    intro i _
    exact (hp a (e i)).smul contDiffAt_const
  have he (y : E) : R y = ∑ i, ContinuousLinearMap.smulRightL ℝ W W (innerSL ℝ (e i)) (R y (e i)) := by
    ext a
    conv_lhs => rw [← e.sum_repr a]
    simp only [map_sum, map_smul, _root_.sum_apply, e.repr_apply_apply]
    rfl
  apply ContDiffAt.congr_of_eventuallyEq _ (Eventually.of_forall he)
  apply ContDiffAt.sum
  intro i _
  exact (ContinuousLinearMap.smulRightL ℝ W W (innerSL ℝ (e i))).contDiff.contDiffAt.comp x
    (hs (e i))

end Regularity

omit [CompleteSpace W] in
theorem skew_of_unitary {R : E → W →L[ℝ] W} (h : UnitaryAt R x) (a b : W) :
    inner ℂ (R x a) b + inner ℂ a (R x b) = 0 := by
  have hr := h.skew.self_of_nhds a b
  have hi := h.skew.self_of_nhds (I • a) b
  simp only [h.complex, real_inner_eq_re_inner ℂ, RCLike.re_to_complex, inner_smul_left,
    conj_I, mul_re, neg_re, neg_im, I_re, I_im] at hr hi
  apply Complex.ext
  · exact hr
  · simpa using hi

omit [CompleteSpace W] in
theorem unitary_of_skew {R : E → W →L[ℝ] W} (hR : DifferentiableAt ℝ R x)
    (h : ∀ᶠ y in 𝓝 x, ∀ a b, inner ℂ (R y a) b + inner ℂ a (R y b) = 0) :
    UnitaryAt R x := by
  refine ⟨hR, ?_, ?_⟩
  · intro a
    apply ext_inner_right ℂ
    intro b
    have h₁ := h.self_of_nhds a b
    have h₂ := h.self_of_nhds (I • a) b
    rw [inner_smul_left] at h₂
    rw [inner_smul_left]
    linear_combination h₂ - (starRingEnd ℂ) I * h₁
  · filter_upwards [h] with y hy
    intro a b
    simpa only [real_inner_eq_re_inner ℂ, RCLike.re_to_complex, add_re, zero_re] using
      congrArg Complex.re (hy a b)

omit [CompleteSpace W] [NormedAddCommGroup E] [NormedSpace ℂ E] in
theorem skew_sum {n : ℕ} (R : Fin n → E → W →L[ℝ] W) {x : E}
    (h : ∀ j a b, inner ℂ (R j x a) b + inner ℂ a (R j x b) = 0)
    (c : Fin n → ℝ) (a b : W) :
    inner ℂ (∑ j, c j • R j x a) b + inner ℂ a (∑ j, c j • R j x b) = 0 := by
  rw [sum_inner, inner_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro j _
  rw [← IsScalarTower.algebraMap_smul ℂ (c j) (R j x a),
    ← IsScalarTower.algebraMap_smul ℂ (c j) (R j x b),
    inner_smul_left, inner_smul_right, Complex.coe_algebraMap, conj_ofReal,
    ← mul_add, h j, mul_zero]

omit [CompleteSpace W] in
theorem complex_on_basis {n : ℕ} (b : Module.Basis (Fin n) ℂ E)
    (L : E →L[ℝ] W) (h : ∀ i, L (I • b i) = I • L (b i)) (X : E) :
    L (I • X) = I • L X := by
  have he (i : Fin n) (z : ℂ) : L (z • b i) = z • L (b i) := by
    rw [← Complex.re_add_im z, add_smul, add_smul, mul_smul, mul_smul,
      ← Complex.coe_algebraMap]
    simp only [IsScalarTower.algebraMap_smul, map_add, map_smul, h]
  rw [← b.sum_repr X]
  simp only [Finset.smul_sum, map_sum, smul_smul, he]

end Chern

namespace Frame

open Chern Bochner

variable {E M V T : Type*} {n : ℕ} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M]
    [NormedAddCommGroup T] [NormedSpace ℂ T]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    {B : M → Module.Basis (Fin n) ℂ E} {v : M → Fin n → V}
    {p q : M} (s : Frame B v p T)

local notation "F" => Columns (Fin n) V
local notation "center" => (fun p : M => chartAt E p p)

/-- The local conditions on a holomorphic frame are tested on the
unitary axes, just as in the graph gauge. -/
structure ChernAt (J : E → F ≃L[ℂ] F) (y : E) : Prop where
  regular : ContDiffAt ℝ 2 (realMatrix J) y
  unitaryX : ∀ i a b, inner ℂ ((s.P i + s.C i) y a) b +
    inner ℂ a ((s.P i + s.C i) y b) = 0
  unitaryY : ∀ i a b, inner ℂ ((s.Q i + s.D i) y a) b +
    inner ℂ a ((s.Q i + s.D i) y b) = 0
  dbar : ∀ i a, fderiv ℝ (realMatrix J) y (I • B p i) a +
    (s.Q i + s.D i) y (J y a) = I •
      (fderiv ℝ (realMatrix J) y (B p i) a + (s.P i + s.C i) y (J y a))

omit [FiniteDimensional ℂ E] in
theorem ChernAt.frame {s : Frame B v p T} {J : E → F ≃L[ℂ] F} {y : E}
    (h : s.ChernAt J y) (i : Fin n) :
    FrameChange (realMatrix J) (s.P i + s.C i) (s.Q i + s.D i) y (B p i) :=
  ⟨h.regular.differentiableAt (by norm_num), fun b => map_smul (J y) I b, h.dbar i⟩

theorem connection_X (i : Fin n) (y : E) (a : F) :
    s.connection y a (B p i) = (s.P i + s.C i) y a := by
  simp [connection_apply, Module.Basis.repr_self, Finsupp.single_apply,
    apply_ite Complex.re, apply_ite Complex.im, ite_smul, Finset.sum_add_distrib]

theorem connection_Y (i : Fin n) (y : E) (a : F) :
    s.connection y a (I • B p i) = (s.Q i + s.D i) y a := by
  simp [connection_apply, Module.Basis.repr_self, Finsupp.single_apply,
    apply_ite Complex.re, apply_ite Complex.im, ite_smul, Finset.sum_add_distrib]

theorem chern_at {J : E → F ≃L[ℂ] F} {y : E} (h : s.ChernAt J y) :
    Chern.At J (fun X a => s.connection y a X) y := by
  refine ⟨h.regular.differentiableAt (by norm_num), ?_, ?_⟩
  · intro X a b
    rw [connection_apply, connection_apply, inner_add_left, inner_add_right, add_add_add_comm]
    exact (congrArg₂ (· + ·)
      (skew_sum _ h.unitaryX (fun j => ((B p).repr X j).re) a b)
      (skew_sum _ h.unitaryY (fun j => ((B p).repr X j).im) a b)).trans (zero_add _)
  · intro X a
    let L := (fderiv ℝ (realMatrix J) y).flip a + s.connection y (J y a)
    apply complex_on_basis (B p) L _ X
    intro i
    simp only [L, _root_.add_apply, ContinuousLinearMap.flip_apply, connection_X, connection_Y]
    exact (h.frame i).compatible a

variable (t : ∀ p, Frame B v p (E × V))

omit [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M] in
private theorem holColumns_smooth (p : M) (y : E) {φ : E → V} {Γ : Fin n → E × V → V}
    (hφ : ContDiffAt ℂ 3 φ y)
    (hΓ : ∀ j, ContDiffAt ℝ 2 (Γ j) (y, φ y)) :
    ContDiffAt ℝ 2 (chartColumns φ Γ (B p)) y := by
  rw [contDiffAt_piLp]
  intro j
  have h := (hφ.fderiv_right (m := 2) (by norm_num)).clm_apply
    (contDiffAt_const (c := B p j))
  exact (h.restrict_scalars ℝ).sub ((hΓ j).comp y
    (contDiffAt_id.prodMk ((hφ.restrict_scalars ℝ).of_le (by norm_num))))

/-- A holomorphic atlas for the tensor bundle, represented by its
holomorphic bases J in unitary coordinates. The chart changes H are
holomorphic and preserve the Gram matrices and section values.
No derivatives of the connection are compared between charts. -/
structure HolomorphicCharts where
  J : M → E → F ≃L[ℂ] F
  φ : M → E → V
  Γ : M → Fin n → E × V → V
  graph : ∀ p, (t p).u =ᶠ[𝓝 (center p)] fun x => (x, φ p x)
  columns : ∀ p y, y ∈ (chartAt E p).target →
    (t p).a y = J p y (chartColumns (φ p) (Γ p) (B p) y)
  hol : ∀ p y, y ∈ (chartAt E p).target → ContDiffAt ℂ 3 (φ p) y
  split : ∀ p y, y ∈ (chartAt E p).target → ∀ j, ContDiffAt ℝ 2 ((Γ p) j) (y, (φ p) y)
  chern : ∀ p y, y ∈ (chartAt E p).target → (t p).ChernAt (J p) y
  overlap : ∀ p q, p ∈ (chartAt E q).source →
    let P := transition (chartAt E q) p
    ∃ H : E → F ≃L[ℂ] F, ∀ᶠ y in 𝓝 (center p),
      DifferentiableAt ℂ (fun z => (H z).toContinuousLinearMap) y ∧
      gram (J p) y = gram (compareFrame (J q) H P) y ∧
      chartColumns (φ q) (Γ q) (B q) (P y) = H y (chartColumns (φ p) (Γ p) (B p) y)

namespace HolomorphicCharts

variable {t} (h : HolomorphicCharts t)

/-- Squared norm of the pullback of the Dolbeault extension representative. -/
def defectNorm (p : M) : ℝ :=
  ∑ i, ‖h.J p (center p) (pulledDefect (h.φ p) (h.Γ p) (center p) (B p i))‖ ^ 2

variable [FiniteDimensional ℂ V]

include h in
theorem regular (p : M) (y : E) (hy : y ∈ (chartAt E p).target) :
    (t p).RegularAt y := by
  constructor
  · have h₁ := holColumns_smooth (B := B) p y (h.hol p y hy) (h.split p y hy)
    apply ((h.chern p y hy).regular.clm_apply h₁).congr_of_eventuallyEq
    filter_upwards [(chartAt E p).open_target.mem_nhds hy] with z hz
    exact h.columns p z hz
  · intro i
    apply Chern.smooth_component (h.chern p y hy).regular (B p i)
    filter_upwards [(chartAt E p).open_target.mem_nhds hy] with z hz
    exact ⟨_, chern_at _ (h.chern p z hz), fun a => ((t p).connection_X i z a).symm⟩
  · intro i
    apply Chern.smooth_component (h.chern p y hy).regular (I • B p i)
    filter_upwards [(chartAt E p).open_target.mem_nhds hy] with z hz
    exact ⟨_, chern_at _ (h.chern p z hz), fun a => ((t p).connection_Y i z a).symm⟩

/-- The graph gauges for the integrated identity follow from the
chart data, since the Chern equations give C¹ unitary coefficients. -/
def graphGauge (p : M) : GraphGauge (t p) := by
  have hp := (chartAt E p).map_source (mem_chart_source E p)
  have nh := (chartAt E p).open_target.mem_nhds hp
  refine ⟨h.φ p, h.Γ p, h.graph p, realMatrix (h.J p), ?_,
    (h.hol p _ hp).of_le (by norm_num), (h.regular p _ hp).sectionC2,
    ?_, ?_, ?_, ?_, ?_⟩
  · exact Eventually.of_forall fun y => (h.J p y).bijective
  · filter_upwards [nh] with y hy
    exact fun j => (h.split p y hy j).differentiableAt (by norm_num)
  · filter_upwards [nh] with y hy
    exact h.columns p y hy
  · intro i
    apply unitary_of_skew (((h.regular p _ hp).realC1 i).differentiableAt one_ne_zero)
    filter_upwards [nh] with y hy
    exact (h.chern p y hy).unitaryX i
  · intro i
    apply unitary_of_skew (((h.regular p _ hp).imagC1 i).differentiableAt one_ne_zero)
    filter_upwards [nh] with y hy
    exact (h.chern p y hy).unitaryY i
  · intro i
    filter_upwards [nh] with y hy
    exact (h.chern p y hy).frame i

variable [IsManifold 𝓘(ℂ,E) 1 M]

omit [FiniteDimensional ℂ E] in
private theorem chart_transition (p q : M) (hp : p ∈ (chartAt E q).source) :
    let P := transition (chartAt E q) p
    ∀ᶠ y in 𝓝 (center p), y ∈ (chartAt E p).target ∧
      P y ∈ (chartAt E q).target ∧ DifferentiableAt ℂ P y := by
  let c := chartAt E p
  let d := chartAt E q
  let P := transition d p
  have hc : p ∈ c.source := mem_chart_source _ _
  have h₁ : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,E) 1 c.symm (c p) :=
    contMDiffOn_chart_symm.contMDiffAt (c.open_target.mem_nhds (c.map_source hc))
  have h₂ : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,E) 1 d (c.symm (c p)) := by
    rw [c.left_inv hc]
    exact contMDiffOn_chart.contMDiffAt (d.open_source.mem_nhds hp)
  have hd : ContDiffAt ℂ 1 P (c p) := (h₂.comp _ h₁).contDiffAt
  have he : P (c p) = d p := transition_center d p
  have hy : P (c p) ∈ d.target := he.symm ▸ d.map_source hp
  filter_upwards [c.open_target.mem_nhds (c.map_source hc),
    hd.continuousAt.preimage_mem_nhds (d.open_target.mem_nhds hy),
    hd.eventually (by simp)] with y h₃ h₄ h₅
  exact ⟨h₃,h₄,h₅.differentiableAt one_ne_zero⟩

include h in
theorem gaugeOverlap (p q : M) (hp : p ∈ (chartAt E q).source) :
    (t p).GaugeOverlap (t q) (transition (chartAt E q) p) := by
  let P := transition (chartAt E q) p
  obtain ⟨H,hH⟩ := h.overlap p q hp
  let K := compareFrame (h.J q) H P
  have he : gram (h.J p) =ᶠ[𝓝 (center p)] gram K :=
    hH.mono fun _ hy => hy.2.1
  refine ⟨unitary (h.J p) K, ?_⟩
  filter_upwards [hH, he.eventuallyEq_nhds, chart_transition p q hp] with y hu hg hy
  have hJ := chern_at _ (h.chern p y hy.1)
  have hK := (chern_at _ (h.chern q _ hy.2.1)).pull (H := H) hy.2.2 hu.1
  refine ⟨unitary_diff hJ hK hg, ?_, Chern.change hJ hK hg⟩
  rw [h.columns p y hy.1, h.columns q _ hy.2.1,
    unitary_column hg.self_of_nhds, hu.2.2]
  rfl

include h in
theorem compatible : CompatibleFrames t := ⟨h.regular, h.gaugeOverlap⟩

end HolomorphicCharts

section Hermitian

variable [IsManifold 𝓘(ℂ,E) 1 M] [MeasurableSpace E] [BorelSpace E]
    [CompactSpace M] [T2Space M] [SecondCountableTopology M]
    [MeasurableSpace M] [BorelSpace M] [FiniteDimensional ℂ V]
    (Ω : Subfibrations.TwoForm E M)
    (hΩ : Subfibrations.Hermitian (baseComplex E M) Ω)
    {w : M → Fin (Module.finrank ℂ E) → V}
    {r : ∀ p, Frame (unitaryFrame Ω hΩ) w p (E × V)}
    (h : HolomorphicCharts r)

/-- Proposition 3.14 with graph gauges and connection gluing derived
from the local Chern equations and holomorphic chart changes. -/
theorem integrated_chern :
    ((∫ p, h.defectNorm p ∂wedgeVolume Ω hΩ : ℝ) : ℂ) =
      ((∫ p, (r p).primeNorm ∂wedgeVolume Ω hΩ : ℝ) : ℂ) +
      (1/2 : ℂ) * ((∫ p, (r p).total ∂wedgeVolume Ω hΩ : ℝ) : ℂ) +
      ∫ p, inner ℂ (torsionOperator Ω hΩ r p) ((r p).a (center p)) ∂wedgeVolume Ω hΩ :=
  integrated_complex Ω hΩ r h.graphGauge h.compatible

/-- Corollary 3.15 without independent overlap laws for connections,
covariant derivatives or currents. -/
theorem gap_chern (hd : Subfibrations.ClosedTwo Ω) {c : ℝ} (hc : 0 < c)
    (hbase : ∀ p, ∃ K, (r p).CotangentMatrix K ∧ LowerBound K c)
    (hcurv : ∀ p, (r p).GriffithsNonpositive) :
    ((∫ p, (r p).primeNorm ∂wedgeVolume Ω hΩ) +
      (c/2) * (∫ p, Schwarz.energy w p ∂wedgeVolume Ω hΩ) ≤
      ∫ p, h.defectNorm p ∂wedgeVolume Ω hΩ) ∧
    ((∀ p j, DifferentiableAt ℂ (h.Γ p j) (center p, h.φ p (center p))) →
      ∀ p i, w p i = 0) :=
  gap_of_gluing Ω hΩ h.graphGauge h.compatible hd hc hbase hcurv

end Hermitian

end Frame
end NonlinearBKNMorphism.ChernLu
