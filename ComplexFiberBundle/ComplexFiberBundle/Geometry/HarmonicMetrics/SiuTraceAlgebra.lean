import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith

noncomputable section
open Set Filter
open scoped Matrix Matrix.Norms.Frobenius Topology ContDiff
namespace ComplexFiberBundle.Geometry.HarmonicMetrics.Siu

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ} {E : Type*}

local notation "Mat" => Matrix (Fin n) (Fin n) ℂ


/-- The invariant real trace pairing, with no adjoint inserted. -/
def pair (A B : Mat) : ℝ := (A * B).trace.re

def br (A B : Mat) := A * B - B * A

theorem pair_symm (A B : Mat) : pair A B = pair B A := by
  unfold pair
  rw [Matrix.trace_mul_comm]

theorem pair_add (A B C : Mat) : pair (A+B) C = pair A C + pair B C := by
  simp [pair,add_mul]

theorem pair_add' (A B C : Mat) : pair A (B+C) = pair A B + pair A C := by
  simp [pair,mul_add]

theorem pair_sub (A B C : Mat) : pair (A-B) C = pair A C - pair B C := by
  simp [pair,sub_mul]

theorem pair_sub' (A B C : Mat) : pair A (B-C) = pair A B - pair A C := by
  simp [pair,mul_sub]

theorem pair_neg (A B : Mat) : pair (-A) B = -pair A B := by simp [pair]

theorem pair_neg' (A B : Mat) : pair A (-B) = -pair A B := by simp [pair]

theorem pair_smul (t : ℝ) (A B : Mat) : pair (t • A) B = t * pair A B := by
  simp [pair]

theorem pair_smul' (t : ℝ) (A B : Mat) : pair A (t • B) = t * pair A B := by
  simp [pair]

theorem pair_br (A B C : Mat) : pair (br A B) C = pair A (br B C) := by
  unfold br pair
  rw [sub_mul,mul_sub,Matrix.trace_sub,Matrix.trace_sub,← Matrix.mul_assoc,
    ← Matrix.mul_assoc,← Matrix.trace_mul_cycle A C B]

theorem br_flip (A B : Mat) : br B A = -br A B := by simp [br]

theorem br_add (A B C : Mat) : br (A+B) C = br A C + br B C := by
  unfold br
  noncomm_ring

theorem br_add' (A B C : Mat) : br A (B+C) = br A B + br A C := by
  unfold br
  noncomm_ring

theorem br_sub (A B C : Mat) : br (A-B) C = br A C - br B C := by
  unfold br
  noncomm_ring

theorem br_sub' (A B C : Mat) : br A (B-C) = br A B - br A C := by
  unfold br
  noncomm_ring

theorem br_smul (t : ℝ) (A B : Mat) : br (t • A) B = t • br A B := by
  simp only [br,mul_smul_comm,smul_mul_assoc,smul_sub]

theorem br_smul' (t : ℝ) (A B : Mat) : br A (t • B) = t • br A B := by
  simp only [br,mul_smul_comm,smul_mul_assoc,smul_sub]

theorem br_neg (A B : Mat) : br (-A) B = -br A B := by simp [br]; abel

theorem br_neg' (A B : Mat) : br A (-B) = -br A B := by simp [br]; abel

theorem jacobi (A B C : Mat) :
    br A (br B C) - br B (br A C) = br (br A B) C := by
  unfold br
  noncomm_ring

theorem bianchi (A B C D : Mat) :
    pair (br A B) (br C D) =
    pair (br A C) (br B D) - pair (br A D) (br B C) := by
  rw [pair_br A B,pair_br A C,pair_br A D,← pair_sub',br_flip (br B C) D]
  rw [sub_neg_eq_add,← jacobi B C D,add_comm,sub_add_cancel]

/-- The cyclic curvature term of the unitary connection with form B/2. -/
def cyclicCurv (B W : E → Mat) (a b c : E) :=
  (-(1/4 : ℝ)) • (br (br (B a) (B b)) (W c) + br (br (B b) (B c)) (W a)
    + br (br (B c) (B a)) (W b))

private theorem tr_nested (A B C D : Mat) :
    pair A (br (br B C) D) = pair (br B C) (br D A) := by
  rw [pair_symm,pair_br]

private theorem pair_cyclicCurv (B W : E → Mat) (a b c d : E) :
    pair (W a) (cyclicCurv B W b c d) =
    -(1/4 : ℝ) * (pair (br (B b) (B c)) (br (W d) (W a)) +
      pair (br (B c) (B d)) (br (W b) (W a)) +
      pair (br (B d) (B b)) (br (W c) (W a))) := by
  simp only [cyclicCurv,pair_smul',pair_add',tr_nested]

/-- The curvature terms on a pair of complex lines are two squares of
skew-adjoint commutators. -/
theorem curvature_squares (B W : E → Mat) (a b c d : E)
    (ha : W a = B b) (hb : W b = -B a) (hc : W c = B d) (hd : W d = -B c) :
    -pair (W a) (cyclicCurv B W b c d) + pair (W b) (cyclicCurv B W a c d) -
    pair (W c) (cyclicCurv B W a b d) + pair (W d) (cyclicCurv B W a b c) =
    let U := br (B a) (B c) - br (B b) (B d)
    let V := br (B a) (B d) + br (B b) (B c)
    (pair U U + pair V V) / 2 := by
  simp only [pair_cyclicCurv]
  simp only [ha,hb,hc,hd,br_neg,br_neg',neg_neg,pair_sub,pair_sub',
    pair_add,pair_add']
  simp only [br_flip (B a) (B b),br_flip (B a) (B c),br_flip (B a) (B d),
    br_flip (B b) (B c),br_flip (B b) (B d),br_flip (B c) (B d),pair_neg,pair_neg']
  rw [pair_symm (br (B c) (B d)) (br (B a) (B b)),
      pair_symm (br (B b) (B d)) (br (B a) (B c)),
      pair_symm (br (B b) (B c)) (br (B a) (B d))]
  linarith only [bianchi (B a) (B b) (B c) (B d)]


def triVariation (W : E → Mat) (U T : E → E → Mat) (V : E → E → E → Mat)
    (a b c d : E) :=
  pair (U a b) (T c d) + pair (W b) (V a c d) +
  (pair (U a c) (T d b) + pair (W c) (V a d b)) +
  (pair (U a d) (T b c) + pair (W d) (V a b c))

theorem alternating_variation (W : E → Mat) (U T : E → E → Mat) (V : E → E → E → Mat)
    (K : E → E → E → Mat)
    (hT : ∀ i j, U i j - U j i = T i j)
    (hTf : ∀ i j, T j i = -T i j)
    (hVf : ∀ i j k, V i k j = -V i j k)
    (hK : ∀ i j k, V i j k + V j k i + V k i j = K i j k)
    (a b c d : E) :
    triVariation W U T V a b c d - triVariation W U T V b a c d +
    triVariation W U T V c a b d - triVariation W U T V d a b c =
    2 * (pair (T a b) (T c d) - pair (T a c) (T b d) + pair (T a d) (T b c))
    - pair (W a) (K b c d) + pair (W b) (K a c d) -
    pair (W c) (K a b d) + pair (W d) (K a b c) := by
  have hu (i j k l : E) : pair (U i j) (T k l) - pair (U j i) (T k l) =
      pair (T i j) (T k l) := by rw [← pair_sub,hT]
  simp only [triVariation,← hK,pair_add',hTf b d,hTf a d,hTf a c,
    hVf a b d,hVf d a c,hVf b a c,hVf c b d,
    pair_neg']
  linarith only [hu a b c d,hu c d a b,hu a c b d,hu b d a c,hu a d b c,hu b c a d,
    pair_symm (T a b) (T c d),pair_symm (T a c) (T b d),pair_symm (T a d) (T b c)]

end ComplexFiberBundle.Geometry.HarmonicMetrics.Siu
end
