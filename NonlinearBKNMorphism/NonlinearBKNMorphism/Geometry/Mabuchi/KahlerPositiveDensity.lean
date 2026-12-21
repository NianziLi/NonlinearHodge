import NonlinearBKNMorphism.Geometry.Mabuchi.KahlerFrameDeterminant
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

noncomputable section
open Filter
open scoped ContDiff Topology BigOperators
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative

namespace ComplexFiberBundle.Geometry.Mabuchi.IntegralTransport

set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2400000

/- The project uses ENNReal.ofReal on the coefficient of the top form.
   Its positive part is smooth on the positive alternating cone. We prove
   this directly by following the coefficient along affine segments. -/

variable {n : ℕ}

def PositivePair (A : Bilinear n) : Prop :=
  ∀ v : Coord n, v ≠ 0 → 0 < A v (Complex.I • v)

def GoodPair (A : Bilinear n) : Prop := (∀ v, A v v = 0) ∧ PositivePair A

lemma pairInjective {A : Bilinear n} (h : PositivePair A) : Function.Injective A := by
  intro x y he
  by_contra hn
  have hp := h (x-y) (sub_ne_zero.mpr hn)
  rw [map_sub, he, sub_self] at hp
  exact (lt_irrefl (0 : ℝ)) hp

lemma skewOfAlt {A : Bilinear n} (h : ∀ v, A v v = 0) (a b : Coord n) :
    A a b = -A b a := by
  have hab := h (a+b)
  simp only [map_add, ContinuousLinearMap.add_apply, h a, h b] at hab
  linarith

lemma ontoEnd {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (L : E →ₗ[ℝ] E) (h : Function.Injective L) : Function.Surjective L := by
  have e : Function.Injective L ↔ Function.Surjective L := by
    apply LinearMap.injective_iff_surjective
  exact e.mp h

private def evalMap (A : Bilinear n) : Coord n →ₗ[ℝ] RealCoord n where
  toFun v i := A v (axis i)
  map_add' := by
    intro a b
    funext i
    simp only [map_add, ContinuousLinearMap.add_apply, Pi.add_apply]
  map_smul' := by
    intro a b
    funext i
    simp [map_smul]

private lemma covExt {p q : Coord n →L[ℝ] ℝ} (h : ∀ i, p (axis i) = q (axis i)) :
    p = q := by
  apply ContinuousLinearMap.ext
  intro z
  rw [covEval p z, covEval q z]
  exact Finset.sum_congr rfl (fun i _ => congrArg (fun a => (realAxes n).symm z i * a) (h i))

private lemma evalSurj {A : Bilinear n} (h : PositivePair A) :
    Function.Surjective (evalMap A) := by
  have hi : Function.Injective (evalMap A) := by
    intro x y he
    exact pairInjective h (covExt (fun i => congrFun he i))
  let L := (realAxes n).toLinearEquiv.toLinearMap.comp (evalMap A)
  have hs : Function.Surjective L := ontoEnd L ((realAxes n).injective.comp hi)
  intro v
  obtain ⟨x,hx⟩ := hs (realAxes n v)
  exact ⟨x,(realAxes n).injective hx⟩

private lemma pairLift {A : Bilinear n} (h : PositivePair A) (B : Bilinear n) :
    ∃ P : Coord n →L[ℝ] Coord n, ∀ v, A (P v) = B v := by
  have hs : Function.Surjective A := by
    intro l
    obtain ⟨x,hx⟩ := evalSurj h (fun i => l (axis i))
    exact ⟨x,covExt (fun i => congrFun hx i)⟩
  let e := (LinearEquiv.ofBijective A.toLinearMap ⟨pairInjective h,hs⟩).toContinuousLinearEquiv
  exact ⟨e.symm.toContinuousLinearMap.comp B, fun v => e.apply_symm_apply (B v)⟩

private def evalMatrix (A : Bilinear n) : Matrix (AxisIndex n) (AxisIndex n) ℝ :=
  Matrix.of fun i j => A (axis j) (axis i)

private lemma rowEval (A : Bilinear n) (v : Coord n) (i : AxisIndex n) :
    (∑ j : AxisIndex n, evalMatrix A i j * (realAxes n).symm v j) = A v (axis i) := by
  refine Eq.trans ?_ (covEval (A.flip (axis i)) v).symm
  apply Finset.sum_congr rfl
  intro j _
  exact mul_comm _ _

private lemma evalDetNe {A : Bilinear n} (h : PositivePair A) : (evalMatrix A).det ≠ 0 := by
  classical
  choose v hv using fun j : AxisIndex n => evalSurj h (basisRay j)
  let N : Matrix (AxisIndex n) (AxisIndex n) ℝ :=
    Matrix.of fun i j => (realAxes n).symm (v j) i
  have he : evalMatrix A * N = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    exact (rowEval A (v j) i).trans ((congrFun (hv j) i).trans (basisRay_apply j i))
  have hd := congrArg Matrix.det he
  rw [Matrix.det_mul, Matrix.det_one] at hd
  intro hz
  rw [hz, zero_mul] at hd
  exact zero_ne_one hd

private def oneColumn (x : RealCoord n) (i : AxisIndex n) :
    Matrix (AxisIndex n) (AxisIndex n) ℝ :=
  Matrix.of fun a b => if b = i then x a else if a = b then 1 else 0

private lemma oneColumn_det (x : RealCoord n) (i : AxisIndex n) :
    (oneColumn x i).det = x i := by
  classical
  rw [detCols, Finset.sum_eq_single (1 : Equiv.Perm (AxisIndex n))]
  · rw [Finset.prod_eq_single i]
    · simp [oneColumn]
    · intro j _ hj
      simp [oneColumn,hj]
    · simp
  · intro σ _ hσ
    obtain ⟨j,hj,hm⟩ := moveOther hσ i
    have hz : oneColumn x i (σ j) j = 0 := by simp [oneColumn,hj,hm]
    refine mul_eq_zero.mpr (Or.inr ?_)
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    exact hz
  · simp

private def replaced (A : Bilinear n) (p : Coord n →L[ℝ] ℝ) (i : AxisIndex n) :
    Matrix (AxisIndex n) (AxisIndex n) ℝ :=
  Matrix.of fun a b => if b = i then p (axis a) else evalMatrix A a b

private def solveAxis (A : Bilinear n) (p : Coord n →L[ℝ] ℝ) (i : AxisIndex n) : ℝ :=
  (replaced A p i).det / (evalMatrix A).det

private lemma solveAxis_eq {A : Bilinear n} (h : PositivePair A)
    {p : Coord n →L[ℝ] ℝ} {v : Coord n} (hv : A v = p) (i : AxisIndex n) :
    solveAxis A p i = (realAxes n).symm v i := by
  subst p
  have he : replaced A (A v) i = evalMatrix A * oneColumn ((realAxes n).symm v) i := by
    ext a b
    rw [Matrix.mul_apply]
    by_cases hb : b = i
    · subst b
      simpa [replaced, oneColumn] using (rowEval A v a).symm
    · simp [replaced,oneColumn,hb, mul_ite]
  unfold solveAxis
  rw [he, Matrix.det_mul, oneColumn_det]
  exact (div_eq_iff (evalDetNe h)).mpr (mul_comm _ _)

private lemma smoothAxis {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : E → Bilinear n} {p : E → Coord n →L[ℝ] ℝ} {x : E}
    (ha : ContDiffAt ℝ ∞ A x) (hp : ContDiffAt ℝ ∞ p x)
    (h : PositivePair (A x)) (i : AxisIndex n) :
    ContDiffAt ℝ ∞ (fun y => solveAxis (A y) (p y) i) x := by
  have hm (a b : AxisIndex n) : ContDiffAt ℝ ∞ (fun y => evalMatrix (A y) a b) x :=
    (ha.clm_apply contDiffAt_const).clm_apply contDiffAt_const
  unfold solveAxis
  refine ContDiffAt.div ?_ (smoothDet (fun y => evalMatrix (A y)) hm) (evalDetNe h)
  apply smoothDet
  intro a b
  by_cases hb : b = i
  · simp only [replaced, Matrix.of_apply, if_pos hb]
    exact hp.clm_apply contDiffAt_const
  · simp only [replaced, Matrix.of_apply, if_neg hb]
    exact hm a b

/-- Smoothness of the solution of the contraction equation, proved in
    the fixed real basis so no regularity of an off-domain inverse is used. -/
theorem smoothSolution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : E → Bilinear n} {p : E → Coord n →L[ℝ] ℝ} {W : E → Coord n} {x : E}
    (ha : ContDiffAt ℝ ∞ A x) (hp : ContDiffAt ℝ ∞ p x)
    (hpos : ∀ᶠ y in 𝓝 x, PositivePair (A y))
    (he : ∀ᶠ y in 𝓝 x, A y (W y) = p y) : ContDiffAt ℝ ∞ W x := by
  have hx : PositivePair (A x) := mem_of_mem_nhds hpos
  have hs : ContDiffAt ℝ ∞
      (fun y => ∑ i : AxisIndex n, solveAxis (A y) (p y) i • axis i) x := by
    apply smoothSum
    intro i
    exact (smoothAxis ha hp hx i).smul contDiffAt_const
  apply hs.congr_of_eventuallyEq
  filter_upwards [hpos,he] with y hy hye
  exact (expandCoord (W y)).symm.trans (Finset.sum_congr rfl (fun i _ =>
    congrArg (fun r : ℝ => r • axis i) (solveAxis_eq hy hye i).symm))

private lemma positiveAlong (F k : ℝ → ℝ)
    (hk : ContinuousOn k (Set.Icc (0 : ℝ) 1))
    (hf : ∀ x ∈ Set.Icc (0 : ℝ) 1, HasDerivAt F (k x * F x) x)
    (h0 : 0 < F 0) : 0 < F 1 := by
  obtain ⟨a,_,ha⟩ := isCompact_Icc.exists_isMinOn
    (Set.nonempty_Icc.mpr (show (0 : ℝ) ≤ 1 from zero_le_one)) hk
  let G := fun x => (F x * F x) * Real.exp ((-2*k a)*x)
  have hg (x) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
      HasDerivAt G ((2*(k x-k a))*(F x*F x)*Real.exp ((-2*k a)*x)) x := by
    have he : HasDerivAt (fun y : ℝ => (-2*k a)*y) (-2*k a) x := by
      have hl := (hasDerivAt_id x).const_mul (-2*k a)
      simp only [mul_one] at hl
      exact hl
    have hh := ((hf x hx).mul (hf x hx)).mul he.exp
    change HasDerivAt G _ x at hh
    convert hh using 1 <;> first | rfl | (simp only [Pi.mul_apply]; ring) | ring
  have hm : MonotoneOn G (Set.Icc (0 : ℝ) 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact fun x hx => (hg x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (hg x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx' := interior_subset hx
      rw [(hg x hx').deriv]
      exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr (ha hx')))
        (mul_self_nonneg _)) (Real.exp_pos _).le
  have hc : ContinuousOn F (Set.Icc (0 : ℝ) 1) :=
    fun x hx => (hf x hx).continuousAt.continuousWithinAt
  by_contra hn
  have hz : (0 : ℝ) ∈ Set.Icc (F 1) (F 0) := ⟨le_of_not_gt hn,h0.le⟩
  obtain ⟨x,hx,he⟩ := intermediate_value_Icc' zero_le_one hc hz
  have hgp : 0 < G 0 := mul_pos (mul_pos h0 h0) (Real.exp_pos _)
  have hbad := hgp.trans_le (hm ⟨le_rfl,zero_le_one⟩ hx hx.1)
  simpa [G,he] using hbad

private lemma propagate {A B : Bilinear n} (ha : GoodPair A) (hb : GoodPair B)
    (h : 0 < volumeCoefficient A) : 0 < volumeCoefficient B := by
  let D := B-A
  let R := (2 : ℝ)⁻¹ • D
  let G := fun s : ℝ => A + s • D
  let k := fun s : ℝ => ∑ i : AxisIndex n, solveAxis (G s) (R (axis i)) i
  have halt (a : Coord n) : D a a = 0 := by
    change B a a - A a a = 0
    rw [ha.1,hb.1,sub_zero]
  have hgalt (s : ℝ) (a : Coord n) : G s a a = 0 := by
    change A a a + s * D a a = 0
    rw [ha.1,halt,mul_zero,add_zero]
  have hp (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) : PositivePair (G s) := by
    intro v hv
    change 0 < A v (Complex.I • v) + s * (B v (Complex.I • v) - A v (Complex.I • v))
    rcases hs.1.eq_or_lt with he | hpos
    · rw [← he,zero_mul,add_zero]
      exact ha.2 v hv
    have h1 := mul_nonneg (sub_nonneg.mpr hs.2) (ha.2 v hv).le
    have h2 := mul_pos hpos (hb.2 v hv)
    linarith
  have hG (s : ℝ) : ContDiffAt ℝ ∞ G s := affineLineSmooth A D s
  have hGd (s : ℝ) : HasDerivAt G D s := affineLineD A D s
  have hk : ContinuousOn k (Set.Icc (0 : ℝ) 1) := by
    intro x hx
    have hks : ContDiffAt ℝ ∞ k x := by
      apply smoothSum
      intro i
      exact smoothAxis (hG x) contDiffAt_const (hp x hx) i
    exact hks.continuousAt.continuousWithinAt
  have hf (s) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
      HasDerivAt (fun r => volumeCoefficient (G r)) (k s * volumeCoefficient (G s)) s := by
    obtain ⟨P,hP⟩ := pairLift (hp s hs) R
    have hkP : k s = frameTrace P := by
      apply Finset.sum_congr rfl
      intro i _
      exact solveAxis_eq (hp s hs) (hP (axis i)) i
    have hD : D = firstFrame (G s) P := by
      apply ContinuousLinearMap.ext
      intro a
      apply ContinuousLinearMap.ext
      intro b
      rw [firstFrame_apply, skewOfAlt (hgalt s) a (P b), hP a, hP b]
      change D a b = (2 : ℝ)⁻¹ * D a b + -((2 : ℝ)⁻¹ * D b a)
      rw [skewOfAlt halt b a]
      ring
    have hd := curveCompD G volumeCoefficient (hGd s)
      ((coeffSmooth (G s)).differentiableAt (by simp)).hasFDerivAt
    rw [hD, dVolume_frame, ← hkP] at hd
    exact hd
  have hzero : G 0 = A := by
    apply ContinuousLinearMap.ext
    intro a
    apply ContinuousLinearMap.ext
    intro b
    change A a b + (0 : ℝ) * D a b = A a b
    rw [zero_mul,add_zero]
  have hone : G 1 = B := by
    apply ContinuousLinearMap.ext
    intro a
    apply ContinuousLinearMap.ext
    intro b
    change A a b + (1 : ℝ) * (B a b - A a b) = B a b
    ring
  have hstart : 0 < volumeCoefficient (G 0) := by rwa [hzero]
  have hend := positiveAlong (fun s => volumeCoefficient (G s)) k hk hf hstart
  rwa [hone] at hend

def densityScale (n : ℕ) : ℝ := by
  classical
  exact if ∃ A : Bilinear n, GoodPair A ∧ 0 < volumeCoefficient A then 1 else 0

def density (A : Bilinear n) : ℝ := densityScale n * volumeCoefficient A

/-- The real density integrated by coordinateVolume, including the action
    of ofReal. The scale is independent of the point, form and time. -/
theorem density_eq_max {A : Bilinear n} (ha : GoodPair A) :
    density A = max (volumeCoefficient A) 0 := by
  classical
  unfold density densityScale
  by_cases h : ∃ B : Bilinear n, GoodPair B ∧ 0 < volumeCoefficient B
  · rw [if_pos h,one_mul]
    obtain ⟨B,hb,hp⟩ := h
    exact (max_eq_left (propagate hb ha hp).le).symm
  · have hn : volumeCoefficient A ≤ 0 := le_of_not_gt (fun hp => h ⟨A,ha,hp⟩)
    rw [if_neg h,zero_mul,max_eq_right hn]

lemma density_nonneg {A : Bilinear n} (ha : GoodPair A) : 0 ≤ density A := by
  rw [density_eq_max ha]
  exact le_max_right _ _

lemma densityENN {A : Bilinear n} (ha : GoodPair A) :
    ENNReal.ofReal (density A) = ENNReal.ofReal (volumeCoefficient A) := by
  rw [density_eq_max ha]
  rcases le_total (volumeCoefficient A) 0 with h | h
  · rw [max_eq_right h, ENNReal.ofReal_of_nonpos h, ENNReal.ofReal_zero]
  · rw [max_eq_left h]

lemma densitySmooth (A : Bilinear n) : ContDiffAt ℝ ∞ (density (n := n)) A :=
  contDiffAt_const.mul (coeffSmooth A)

lemma density_frame (A : Bilinear n) (P : Coord n →L[ℝ] Coord n) :
    density (frameForm A P) = (frameMatrix P).det * density A := by
  unfold density
  rw [volumeInFrame]
  ring

end ComplexFiberBundle.Geometry.Mabuchi.IntegralTransport
end
