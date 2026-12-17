import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.Abel

/-! # The real complex structure of a Dolbeault graph -/

noncomputable section

namespace NonlinearHodge.PaperGeometry

variable {B V T : Type*}
  [NormedAddCommGroup B] [NormedAddCommGroup V] [NormedAddCommGroup T]
  [NormedSpace ℂ B] [NormedSpace ℂ V] [NormedSpace ℂ T]
  [NormedSpace ℝ B] [NormedSpace ℝ V] [NormedSpace ℝ T]
  [IsScalarTower ℝ ℂ T]

/-- For the new `(0,1)` graph, `c b` is the original vertical
`(1,0)` coefficient on the conjugate base direction. In this convention
the common real complex structure has the indicated off-diagonal block. -/
def dolbeaultGraphComplexStructure (c : B → V) (z : B × V) : B × V :=
  (Complex.I • z.1, Complex.I • z.2 - (2 : ℝ) • (Complex.I • c z.1))

/-- If the differential is complex linear on the vertical space and
annihilates the `(0,1)` graph in its `(1,0)` component, it intertwines
the actual complex multiplication with the real structure of the graph.
The equation `graph` uses twice the `(0,1)` part of the horizontal
differential. -/
theorem maps_dolbeaultGraphComplexStructure
    (A : (B × V) →L[ℝ] T) (c : B → V)
    (vertical : ∀ v, A (0,Complex.I • v) = Complex.I • A (0,v))
    (graph : ∀ b, A (b,0) + Complex.I • A (Complex.I • b,0) + (2 : ℝ) • A (0,c b) = 0)
    (z : B × V) :
    A (dolbeaultGraphComplexStructure c z) = Complex.I • A z := by
  rcases z with ⟨b,v⟩
  have split (b : B) (v : V) : A (b,v) = A (b,0) + A (0,v) := by
    rw [← map_add]
    simp only [Prod.mk_add_mk,add_zero,zero_add]
  have scale (v : V) : A (0,(2 : ℝ) • v) = (2 : ℝ) • A (0,v) := by
    rw [← map_smul]
    exact congrArg A (Prod.ext (by simp) rfl)
  have residual (v w : V) : A (0,v-w) = A (0,v) - A (0,w) := by
    rw [← map_sub]
    exact congrArg A (Prod.ext (by simp) rfl)
  have h := congrArg (Complex.I • ·) (graph b)
  rw [smul_add,smul_add,smul_smul,Complex.I_mul_I,neg_one_smul,smul_zero,
    smul_comm Complex.I (2 : ℝ)] at h
  have horizontal : A (Complex.I • b,0) - (2 : ℝ) • (Complex.I • A (0,c b)) =
      Complex.I • A (b,0) := by
    apply sub_eq_zero.mp
    calc
      _ = -(Complex.I • A (b,0) + -A (Complex.I • b,0) + (2 : ℝ) • (Complex.I • A (0,c b))) := by abel
      _ = 0 := by rw [h,neg_zero]
  unfold dolbeaultGraphComplexStructure
  rw [split (Complex.I • b),residual,scale,vertical,vertical,split b,smul_add]
  rw [← horizontal]
  abel

end NonlinearHodge.PaperGeometry
