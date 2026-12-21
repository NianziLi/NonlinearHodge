import NonlinearBKNMorphism.Analysis.Bochner.ExteriorEvaluationPower
import NonlinearBKNMorphism.Geometry.Correspondence.HamiltonianDirection

/-!
# Exterior powers of an alternating two-form

We represent a two-form by contracting the identity tensor in a basis.
Any other sum of decomposable terms with the same evaluations gives the
same powers, including after pullback along a linear map.
-/

noncomputable section
namespace NonlinearBKNMorphism.Bochner

open ExteriorAlgebra
open Graphs.Hamiltonian (bilinear)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A quadratic representative in the exterior algebra. The factor one half
compensates for antisymmetrizing an already alternating bilinear form. -/
def degreeTwo (α : Coupling.TwoForm E) : ExteriorAlgebra ℝ (Module.Dual ℝ E) :=
  let b := Module.finBasis ℝ E
  ∑ i, ι ℝ (b.coord i) * ι ℝ ((2 : ℝ)⁻¹ • bilinear α (b i))

theorem degreeTwo_pairs (α : Coupling.TwoForm E) :
    ∃ (n : ℕ) (l k : Fin n → Module.Dual ℝ E),
      degreeTwo α = ∑ i, ι ℝ (l i) * ι ℝ (k i) :=
  ⟨Module.finrank ℝ E, (Module.finBasis ℝ E).coord,
    fun i => (2 : ℝ)⁻¹ • bilinear α (Module.finBasis ℝ E i), rfl⟩

theorem degreeTwo_apply (α : Coupling.TwoForm E) (v w : E) :
    wedgeEval ![v, w] (degreeTwo α) = α ![v, w] := by
  let b := Module.finBasis ℝ E
  let A := (2 : ℝ)⁻¹ • bilinear α
  have hs (p q : E) : (∑ i, b.coord i p * A (b i) q) = A p q := by
    change (∑ i, b.repr p i * A (b i) q) = _
    have ht := congrArg (fun z => A z q) (b.sum_repr p)
    simpa only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
      smul_eq_mul] using ht
  change wedgeEval ![v, w] (∑ i, ι ℝ (b.coord i) * ι ℝ (A (b i))) = _
  rw [map_sum]
  simp only [wedgeEval_pair, Finset.sum_sub_distrib, hs]
  change (2 : ℝ)⁻¹ * α ![v, w] - 2⁻¹ * α ![w, v] = _
  rw [Coupling.swap_two α w v]
  ring

/-- The unnormalized exterior power. In degree equal to the dimension,
its evaluation in a symplectic basis includes the factorial. -/
def exteriorPower (m : ℕ) (α : Coupling.TwoForm E) : E [⋀^Fin (2*m)]→L[ℝ] ℝ :=
  exteriorForm (2*m) (degreeTwo α ^ m)

theorem exteriorPower_apply (m : ℕ) (α : Coupling.TwoForm E) (v : Fin (2*m) → E) :
    exteriorPower m α v = wedgeEval v (degreeTwo α ^ m) :=
  exteriorForm_apply _ _ _

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- The pullback of the power is determined by the evaluated two-form alone.
The linear map need not be invertible. -/
theorem exteriorPower_eq (α : Coupling.TwoForm E) (R : E →L[ℝ] F)
    (U : ExteriorAlgebra ℝ (Module.Dual ℝ F))
    (he : ∀ v w, wedgeEval ![R v, R w] U = α ![v, w])
    (hU : ∃ (n : ℕ) (l k : Fin n → Module.Dual ℝ F),
      U = ∑ i, ι ℝ (l i) * ι ℝ (k i)) (m : ℕ) :
    exteriorPower m α = (exteriorForm (2*m) (U ^ m)).compContinuousLinearMap R := by
  apply ContinuousAlternatingMap.ext
  intro v
  change exteriorPower m α v = exteriorForm (2*m) (U ^ m) (R ∘ v)
  rw [exteriorPower_apply, exteriorForm_apply]
  generalize hd : 2*m = d at v
  induction m generalizing d with
  | zero =>
    rw [Nat.mul_zero] at hd
    subst d
    simp only [pow_zero, wedgeEval_empty]
  | succ m ih =>
    rw [Nat.mul_succ] at hd
    subst d
    rw [pow_succ', pow_succ', wedgeEval_two_mul _ _ _ (degreeTwo_pairs α),
      wedgeEval_two_mul _ _ _ hU]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [degreeTwo_apply, Function.comp_apply, Function.comp_apply, he]
    exact congrArg (_ * ·) (ih (2*m) rfl ((v ∘ i.succAbove) ∘ j.succAbove))

end NonlinearBKNMorphism.Bochner

