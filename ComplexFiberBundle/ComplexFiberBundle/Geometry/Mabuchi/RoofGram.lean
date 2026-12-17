import ComplexFiberBundle.Geometry.Mabuchi.KahlerFrameDeterminant
import ComplexFiberBundle.Geometry.Mabuchi.KahlerVolumeOrientation
import Mathlib.Analysis.Matrix.Order
import Batteries.Tactic.OpenPrivate

noncomputable section
open Set Filter
open scoped ContDiff Topology
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open ComplexFiberBundle.Geometry.Mabuchi.IntegralTransport
namespace ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ} {A B : Bilinear n}

/-- A real semipositive form of type (1,1), allowing a nontrivial null
space. Its normalization is that used by `volumeCoefficient`. -/
structure RoofSemi (A : Bilinear n) : Prop where
  alt : ∀ x, A x x = 0
  inv : ∀ x y, A (Complex.I • x) (Complex.I • y) = A x y
  nonneg : ∀ x, 0 ≤ A x (Complex.I • x)

theorem volumeCoefficient_continuous : Continuous (volumeCoefficient (m := n)) :=
  continuous_iff_continuousAt.mpr fun A => (coeffSmooth A).continuousAt

namespace RoofSemi

theorem skew (h : RoofSemi A) (x y : Coord n) : A x y = -A y x := by
  have hs := h.alt (x+y)
  rw [map_add A,add_apply,map_add (A x),map_add (A y),
    h.alt,h.alt,zero_add,add_zero] at hs
  exact eq_neg_of_add_eq_zero_left hs

theorem symm (h : RoofSemi A) (x y : Coord n) :
    A x (Complex.I • y) = A y (Complex.I • x) := by
  rw [← h.inv x (Complex.I • y),smul_smul,Complex.I_mul_I,neg_one_smul,
    map_neg,h.skew (Complex.I • x) y,neg_neg]

open scoped MatrixOrder Matrix.Norms.L2Operator in
theorem gram (h : RoofSemi A) :
    ∃ W : AxisIndex n → AxisIndex n → ℝ, ∀ p q,
      A (axis p) (Complex.I • axis q) = ∑ k, W k p * W k q := by
  let M : Matrix (AxisIndex n) (AxisIndex n) ℝ :=
    Matrix.of fun i j => A (axis i) (Complex.I • axis j)
  have hm : M.PosSemidef := by
    apply Matrix.posSemidef_iff_dotProduct_mulVec.mpr
    constructor
    · apply Matrix.ext
      intro i j
      simp only [Matrix.conjTranspose_apply,star_trivial]
      exact h.symm _ _
    · intro x
      have hp := h.nonneg (∑ i, x i • axis i)
      rw [Finset.smul_sum,map_sum] at hp
      simp only [sum_apply, map_smul, smul_apply,
        smul_comm Complex.I,smul_eq_mul,map_sum] at hp
      simp only [dotProduct,Matrix.mulVec,star_trivial,M,Matrix.of_apply,Pi.star_apply]
      refine hp.trans_eq (Finset.sum_congr rfl ?_)
      intro i _
      refine congrArg (x i * ·) (Finset.sum_congr rfl ?_)
      intro j _
      rw [h.symm (axis j) (axis i),mul_comm]
  obtain ⟨W,hW⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hm.nonneg
  refine ⟨fun k p => W k p,fun p q => ?_⟩
  change M p q = _
  rw [hW,Matrix.star_eq_conjTranspose,Matrix.mul_apply]
  simp

/-- A null vector of the quadratic form annihilates the whole two-form. -/
theorem annihilates (h : RoofSemi A) {x : Coord n} (hx : A x (Complex.I • x) = 0)
    (z : Coord n) : A x z = 0 := by
  have hi (y : Coord n) (t : ℝ) :
      0 ≤ A y (Complex.I • y) + 2 * t * A x (Complex.I • y) := by
    have ht := h.nonneg (y + t • x)
    rw [smul_add,smul_comm Complex.I t,map_add A,add_apply,
      map_add (A y),map_smul A,smul_apply,map_add (A x),
      map_smul (A y) t,map_smul (A x) t,hx,h.symm y x] at ht
    simp only [smul_eq_mul] at ht
    linarith
  have hn (y : Coord n) : A x (Complex.I • y) = 0 := by
    by_contra b
    have he := hi y ((-1 - A y (Complex.I • y)) / A x (Complex.I • y))
    rw [mul_assoc,div_mul_cancel₀ _ b] at he
    linarith [h.nonneg y]
  have he := hn (Complex.I • z)
  rwa [smul_smul,Complex.I_mul_I,neg_one_smul,map_neg,neg_eq_zero] at he

/-- The derivative of the top exterior power along a rank-one change
of frame vanishes if that change takes values in the null space. -/
theorem zero_of_not_pos (h : RoofSemi A)
    (hn : ¬ ∀ x, x ≠ 0 → 0 < A x (Complex.I • x)) : volumeCoefficient A = 0 := by
  push Not at hn
  obtain ⟨x,hx,h₀⟩ := hn
  have he := h.annihilates (le_antisymm h₀ (h.nonneg x))
  obtain ⟨j,hj⟩ : ∃ j, (realAxes n).symm x j ≠ 0 := by
    by_contra! hu
    apply hx
    apply (realAxes n).symm.injective
    rw [map_zero]
    exact funext hu
  let l := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : AxisIndex n => ℝ) j).comp
    (realAxes n).symm.toContinuousLinearMap
  let P := l.smulRight x
  have hP (v : Coord n) : P v = (realAxes n).symm v j • x := rfl
  have ht : frameTrace P = (realAxes n).symm x j := by
    unfold frameTrace frameMatrix
    simp only [Matrix.of_apply,hP,map_smul,Pi.smul_apply,axes_inverse,basisRay_apply,
      smul_eq_mul,ite_mul,one_mul,zero_mul]
    simp
  have hf : firstFrame A P = 0 := by
    ext a b
    rw [firstFrame_apply,hP,hP,map_smul A,smul_apply,
      map_smul,he,h.skew a x,he]
    simp
  have hd := dVolume_frame A P
  rw [hf,map_zero,ht] at hd
  exact (mul_eq_zero.mp hd.symm).resolve_left hj

end RoofSemi

end ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic
