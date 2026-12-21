import NonlinearBKNMorphism.Geometry.HarmonicMetrics.MatrixJordanTwist
import NonlinearBKNMorphism.Geometry.HarmonicMetrics.AnalyticMatrixGroup

noncomputable section
open NormedSpace Module LinearMap
open NzLean.NonlinearHarmonicMetrics.Definition520
open ComplexFiberBundle.Geometry.HarmonicMetrics.ExpTwist

open private term from NonlinearBKNMorphism.Geometry.HarmonicMetrics.ExpPolynomialTwist
open Polynomial
namespace ComplexFiberBundle.Geometry.HarmonicMetrics.ExpTwist
variable {f g : ℂ → ℂ}
theorem Twist.comp_neg (h : Twist f g) :
    Twist (fun t => f (-t)) (fun t => g (-t)) := by
  obtain ⟨s,p,hf,hg⟩ := h
  simp only [hf,hg]
  apply twist_sum
  intro x _
  have e := (twist_eval ((p x).comp (-X))).mul (twist_exp (-x))
  simpa only [eval_comp, eval_neg, eval_X, term, neg_zero, mul_zero,
    Complex.exp_zero, mul_one, mul_neg, neg_mul, map_neg] using e


end ComplexFiberBundle.Geometry.HarmonicMetrics.ExpTwist
namespace ComplexFiberBundle.Geometry.HarmonicMetrics.AlgebraicTangents

set_option maxHeartbeats 2400000

abbrev vector (n : ℕ) := Fin n → ℂ
abbrev Operator (V : Type*) [NormedAddCommGroup V] [NormedSpace ℂ V] := V →L[ℂ] V

variable {n : ℕ}
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]

def line (X : Operator (vector n)) (t : ℂ) : LinearUnits n :=
  let _ : NormedAlgebra ℚ (Operator (vector n)) := NormedAlgebra.restrictScalars ℚ ℂ _
  ⟨forgetNorm (exp (t • X)),forgetNorm (exp ((-t) • X)),
    by rw [← map_mul,neg_smul,← exp_add_of_commute (Commute.refl (t • X)).neg_right,
      add_neg_cancel, exp_zero,map_one],
    by rw [← map_mul,neg_smul,← exp_add_of_commute (Commute.refl (t • X)).neg_left,
      neg_add_cancel, exp_zero,map_one]⟩

theorem line_zero (X : Operator (vector n)) : line X 0 = 1 := by
  apply Units.ext
  simp [line]

def DualDirection (X Y : Operator V) : Prop :=
  (∀ (l : Module.Dual ℂ V) (v : V),
    Twist (fun t => l (exp (t • X) v)) (fun t => l (exp (t • Y) v))) ∧
  (trace ℂ V (X.toLinearMap * Y.toLinearMap) = 0 → IsNilpotent X.toLinearMap)

theorem DualDirection.coordinate {X Y : Operator (vector n)} (h : DualDirection X Y) (i : Slot n) :
    Twist (fun t => entries (line X t) i) (fun t => entries (line Y t) i) := by
  rcases i with ⟨a,i,j⟩
  let l : Module.Dual ℂ (vector n) := LinearMap.proj i
  let v : vector n := fun k => if k = j then 1 else 0
  cases a
  · exact (h.1 l v).comp_neg
  · exact h.1 l v

theorem DualDirection.line_mem {R : ReductiveGroup} {X Y : Operator (vector R.n)}
    (h : DualDirection X Y) (hx : ∀ t, line X t ∈ R.subgroup) :
    ∀ t, line Y t ∈ R.subgroup := by
  intro t
  change line Y t ∈ (R.subgroup : Set (LinearUnits R.n))
  rw [← R.closed]
  intro P hp
  exact (twist_poly (a := fun z => entries (line X z))
    (b := fun z => entries (line Y z)) h.coordinate P).zero
      (fun s => hp _ (hx s)) t

variable {R : ReductiveGroup} (T : R.Points →* Module.End ℂ V)

/-- Coefficients must be regular in the actual affine matrix coordinates. -/
def Regular : Prop :=
  ∀ (l : Module.Dual ℂ V) (v : V),
    ∃ P : MvPolynomial (Slot R.n) ℂ, ∀ g : R.Points, MvPolynomial.eval (R.coord g) P = l (T g v)

def Exponentiates (X : Operator (vector R.n)) (D : Operator V) : Prop :=
  ∀ t : ℂ, ∃ g : R.Points, line X t = g.val ∧ exp (t • D) = forgetNorm.symm (T g)

/-- The simultaneous test on a one-parameter subgroup survives passage to
the conjugate eigenvalues of both semisimple parts. -/
theorem Exponentiates.dual {X Y : Operator (vector R.n)} {D E : Operator V}
    (ht : Regular T) (h : Exponentiates T X D)
    (hX : DualDirection X Y) (hD : DualDirection D E) :
    Exponentiates T Y E := by
  have mem : ∀ t, line X t ∈ R.subgroup := by
    intro t
    obtain ⟨g,e,_⟩ := h t
    rw [e]
    exact g.property
  intro t
  let g : R.Points := ⟨line Y t,hX.line_mem (R := R) mem t⟩
  refine ⟨g,rfl,?_⟩
  apply ContinuousLinearMap.ext
  intro v
  rw [← sub_eq_zero,← Module.forall_dual_apply_eq_zero_iff ℂ]
  intro l
  rw [map_sub,sub_eq_zero]
  obtain ⟨P,hP⟩ := ht l v
  have a := twist_poly (a := fun z => entries (line X z))
    (b := fun z => entries (line Y z)) hX.coordinate P
  have b := (hD.1 l v).add ((twist_const (-1)).mul a)
  have hv : ∀ z : ℂ, l (exp (z • D) v) + -1 * MvPolynomial.eval (entries (line X z)) P = 0 := by
    intro z
    obtain ⟨k,hk,he⟩ := h z
    rw [hk,he,neg_one_mul,← sub_eq_add_neg]
    exact sub_eq_zero.mpr (hP k).symm
  have hz := b.zero hv t
  rw [neg_one_mul,← sub_eq_add_neg] at hz
  exact (sub_eq_zero.mp hz).trans (hP g)

end ComplexFiberBundle.Geometry.HarmonicMetrics.AlgebraicTangents
end
