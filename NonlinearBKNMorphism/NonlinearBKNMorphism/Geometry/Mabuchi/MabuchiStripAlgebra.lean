import NonlinearBKNMorphism.Geometry.Mabuchi.GeodesicPotentialLift
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

noncomputable section
open Filter MeasureTheory Set
open scoped Manifold Topology ContDiff
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.GeodesicPotentialLift

namespace ComplexFiberBundle.Geometry.Mabuchi.SegmentComparison

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {n : ℕ}

/- The coordinate formula for raising a covector in GeodesicPotentialLift
uses the images of the real and imaginary axes. We reproduce the calculation
here since the gradient specification is private to that module. -/
private lemma twice (x : Coord n) :
    Complex.I • (Complex.I • x) = -x := by
  rw [smul_smul, Complex.I_mul_I, neg_one_smul]

private lemma levi_apply (H : Bilinear n) (x y : Coord n) :
    levi H x y = (1/4 : ℝ) *
      ((H y (Complex.I • x) + H (Complex.I • x) y) -
       (H x (Complex.I • y) + H (Complex.I • y) x)) := rfl

private lemma levi_diag (H : Bilinear n) (x : Coord n) :
    levi H x (Complex.I • x) =
      (H x x + H (Complex.I • x) (Complex.I • x)) / 2 := by
  rw [levi_apply, twice]
  simp only [map_neg, neg_apply]
  ring

private lemma levi_j (H : Bilinear n) (x y : Coord n) :
    levi H (Complex.I • x) (Complex.I • y) = levi H x y := by
  rw [levi_apply, levi_apply, twice, twice]
  simp only [map_neg, neg_apply]
  ring

private lemma axis_expansion (w : AxisIndex n → ℝ) (k : Fin n) :
    (∑ i : AxisIndex n, w i • axis i) k =
      (w (k,false) : ℂ) + (w (k,true) : ℂ) * Complex.I := by
  rw [Finset.sum_apply, Fintype.sum_prod_type, Finset.sum_eq_single k]
  · simp [axis, Complex.real_smul, add_comm]
  · intro i _ hi
    simp [axis, Ne.symm hi]
  · intro hk
    exact (hk (Finset.mem_univ k)).elim

private def encode (p : Coord n →L[ℝ] ℝ) : Coord n :=
  fun i => ⟨p (axis (i,false)), p (axis (i,true))⟩

private lemma encode_injective : Function.Injective (encode (n := n)) := by
  intro p q h
  have hf : ∀ i : AxisIndex n, p (axis i) = q (axis i) := by
    rintro ⟨i,b⟩
    cases b with
    | false => exact congrArg Complex.re (congrFun h i)
    | true => exact congrArg Complex.im (congrFun h i)
  apply ContinuousLinearMap.ext
  intro v
  let w : AxisIndex n → ℝ := fun i =>
    if i.2 then (v i.1).im else (v i.1).re
  have hs : (∑ i, w i • axis i) = v := by
    funext k
    rw [axis_expansion]
    apply Complex.ext <;> simp [w]
  rw [← hs]
  simp only [map_sum, map_smul, hf]

private def flat (A : Bilinear n) : Coord n →ₗ[ℝ] Coord n where
  toFun x := encode ((A x).comp (rot n))
  map_add' := by
    intro x y
    funext i
    apply Complex.ext <;> simp [encode]
  map_smul' := by
    intro r x
    funext i
    apply Complex.ext <;> simp [encode, Complex.real_smul]

private lemma flat_injective {A : Bilinear n} (hA : Positive A) :
    Function.Injective (flat A) := by
  intro x y h
  have he : (A (x-y)).comp (rot n) = (A 0).comp (rot n) := by
    apply encode_injective
    change flat A (x-y) = flat A 0
    rw [map_sub, h, sub_self, map_zero]
  by_contra hn
  have hh := congrArg (fun L : Coord n →L[ℝ] ℝ => L (x-y)) he
  change A (x-y) (Complex.I • (x-y)) = A 0 (Complex.I • (x-y)) at hh
  rw [map_zero] at hh
  exact (hA (x-y) (sub_ne_zero.mpr hn)).ne' hh

private lemma gradient_spec {A : Bilinear n} (hA : Positive A)
    (p : Coord n →L[ℝ] ℝ) :
    (A (gradient A p)).comp (rot n) = p := by
  have hs : Function.Surjective (flat A) := by
    exact LinearMap.injective_iff_surjective.mp (flat_injective hA)
  apply encode_injective
  exact Function.rightInverse_invFun hs (encode p)

private lemma gradient_rot {A : Bilinear n} (hA : Positive A)
    (hJ : JInvariant A) (p : Coord n →L[ℝ] ℝ) :
    gradient A (p.comp (rot n)) = -(Complex.I • gradient A p) := by
  apply flat_injective hA
  change encode ((A (gradient A (p.comp (rot n)))).comp (rot n)) =
    encode ((A (-(Complex.I • gradient A p))).comp (rot n))
  rw [gradient_spec hA]
  apply congrArg encode
  apply ContinuousLinearMap.ext
  intro y
  change p (Complex.I • y) = A (-(Complex.I • gradient A p)) (Complex.I • y)
  have he : A (gradient A p) (Complex.I • (Complex.I • y)) = p (Complex.I • y) :=
    congrArg (fun L : Coord n →L[ℝ] ℝ => L (Complex.I • y)) (gradient_spec hA p)
  rw [twice, map_neg] at he
  rw [map_neg, neg_apply, hJ (gradient A p) y]
  exact he.symm

private lemma partialNormSq_eq {A : Bilinear n} (hA : Positive A)
    (hJ : JInvariant A) (p : Coord n →L[ℝ] ℝ) :
    partialNormSq A p = A (gradient A p) (Complex.I • gradient A p) / 2 := by
  simp only [partialNormSq, gradient_rot hA hJ, smul_neg, map_neg,
    neg_apply, neg_neg,
    hJ (gradient A p) (Complex.I • gradient A p)]
  ring

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]

private lemma kahler_invariant (K : KahlerReference n Y) (u : Y → ℝ)
    (p : Y) (z : Coord n) (hz : z ∈ (chrt n p).target) :
    JInvariant (kahlerAt K u p z) := by
  intro x y
  simp only [kahlerAt, add_apply, K.invariant p z hz x y, levi_j]

lemma kahlerAt_skew (K : KahlerReference n Y) (u : Y → ℝ)
    (p : Y) (z : Coord n) (hz : z ∈ (chrt n p).target) (x y : Coord n) :
    kahlerAt K u p z x y = -kahlerAt K u p z y x := by
  simp only [kahlerAt, add_apply, levi_apply, K.skew p z hz x y]
  ring

lemma kahlerAt_diag (K : KahlerReference n Y) (u : Y → ℝ)
    (p : Y) (z x : Coord n) :
    let H := fderiv ℝ (fderiv ℝ (u ∘ (chrt n p).symm)) z
    kahlerAt K u p z x (Complex.I • x) = K.coeff p z x (Complex.I • x) +
      (H x x + H (Complex.I • x) (Complex.I • x)) / 2 := by
  simp only [kahlerAt, add_apply, levi_diag]

/-- Completing the square gives semipositivity on all spatial vectors
and equality precisely in the gradient direction. -/
theorem null_direction (K : KahlerReference n Y) {u : Y → ℝ}
    (hu : PositivePotential K u) (y : Y) (p : Coord n →L[ℝ] ℝ) (w : ℝ)
    (hw : w - partialNormSq (kahlerAt K u y (chrt n y y)) p = 0) :
    let A := kahlerAt K u y (chrt n y y)
    let L := fun x : Coord n => 4*w - 4*p x + 2*A x (Complex.I • x)
    (∀ x, 0 ≤ L x) ∧ ∃ x, L x = 0 := by
  intro A L
  have hz := (chrt n y).map_source (mem_chart_source (Coord n) y)
  have hp : Positive A := hu y _ hz
  have hJ : JInvariant A := kahler_invariant K u y _ hz
  let g := gradient A p
  have hs (x : Coord n) : A g (Complex.I • x) = p x :=
    DFunLike.congr_fun (gradient_spec hp p) x
  have he (x : Coord n) : A x (Complex.I • g) = p x := by
    have h : A (Complex.I • x) (Complex.I • (Complex.I • g)) =
        A x (Complex.I • g) := hJ x (Complex.I • g)
    rw [twice, map_neg] at h
    rw [← h, show A (Complex.I • x) g = - A g (Complex.I • x) from
      kahlerAt_skew K u y _ hz _ _, neg_neg, hs]
  have hw' : w - A g (Complex.I • g) / 2 = 0 := by
    rw [partialNormSq_eq hp hJ] at hw
    exact hw
  have eq (x : Coord n) : L x = 2 * A (g - x) (Complex.I • (g - x)) := by
    dsimp only [L]
    rw [map_sub A, sub_apply, smul_sub, map_sub, map_sub, hs x, he x]
    linarith only [hw']
  constructor
  · intro x
    rw [eq]
    by_cases h : g - x = 0
    · simp [h]
    · exact mul_nonneg zero_le_two (hp _ h).le
  · exact ⟨g, by rw [eq]; simp⟩

end ComplexFiberBundle.Geometry.Mabuchi.SegmentComparison
end
