import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.LinearAlgebra.Alternating.DomCoprod
import Mathlib.Logic.Equiv.Fin.Basic
import NonlinearBKNMorphism.Algebra.Hermitian.Linear

/-!
# Pullback of the product form along a graph

The power convention in Definition 5.30 is the ordinary exterior power,
with no division by k!. We use the shuffle definition of the exterior
product. The extra factor 1/(k+1) only enters in the fiber integral.
-/

noncomputable section
namespace NonlinearBKNMorphism.GraphDegree

open TensorProduct
open NonlinearBKNMorphism.Graphs

abbrev TwoForm (E : Type*) [AddCommGroup E] [Module ℝ E] :=
  E [⋀^Fin 2]→ₗ[ℝ] ℝ

variable {E V : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup V] [Module ℝ V]

/-- The two-form on the product is restricted to the fiber product by
restriction of its arguments. -/
def productForm (Ω : TwoForm E) (ω : TwoForm V) : TwoForm (E × V) :=
  Ω.compLinearMap (LinearMap.fst ℝ E V) + ω.compLinearMap (LinearMap.snd ℝ E V)

/-- The graph differential is (id,du). -/
def graphPull (du : E →ₗ[ℝ] V) (ω : TwoForm V) : TwoForm E :=
  (productForm (ω.compLinearMap du) ω).compLinearMap (graphLift du)

theorem graphPull_eq (du : E →ₗ[ℝ] V) (ω : TwoForm V) :
    graphPull du ω = (2 : ℝ) • ω.compLinearMap du := by
  rw [two_smul]
  rfl

/-- Shuffle exterior product of a two-form and an m-form. -/
def wedge {m : ℕ} (ω : TwoForm E) (η : E [⋀^Fin m]→ₗ[ℝ] ℝ) :
    E [⋀^Fin 2 ⊕ Fin m]→ₗ[ℝ] ℝ :=
  (LinearMap.mul' ℝ ℝ).compAlternatingMap (ω.domCoprod η)

theorem wedge_smul {m : ℕ} (ω : TwoForm E) (η : E [⋀^Fin m]→ₗ[ℝ] ℝ)
    (a b : ℝ) : wedge (a • ω) (b • η) = (a * b) • wedge ω η := by
  unfold wedge
  rw [← AlternatingMap.domCoprod'_apply, ← TensorProduct.smul_tmul',
    TensorProduct.tmul_smul, map_smul, map_smul,
    LinearMap.compAlternatingMap_smul, LinearMap.compAlternatingMap_smul,
    smul_smul, AlternatingMap.domCoprod'_apply]

/-- Concatenate one pair of arguments with the 2k vertical arguments. -/
def join (k : ℕ) : Fin 2 ⊕ Fin (2*k) ≃ Fin (2*(k+1)) :=
  finSumFinEquiv.trans (finCongr (by omega))

/-- Exterior power of an alternating bilinear form. -/
def wedgePow (ω : TwoForm E) : (k : ℕ) → E [⋀^Fin (2*k)]→ₗ[ℝ] ℝ
  | 0 => AlternatingMap.constOfIsEmpty _ _ (Fin 0) (1 : ℝ)
  | k+1 => (wedge ω (wedgePow ω k)).domDomCongr (join k)

theorem wedgePow_smul (ω : TwoForm E) (a : ℝ) (k : ℕ) :
    wedgePow (a • ω) k = a ^ k • wedgePow ω k := by
  induction k with
  | zero => rw [wedgePow, wedgePow, pow_zero, one_smul]
  | succ k ih =>
    rw [wedgePow, wedgePow, ih, wedge_smul, AlternatingMap.domDomCongr_smul, pow_succ']

theorem graphPull_pow (du : E →ₗ[ℝ] V) (ω : TwoForm V) (k : ℕ) :
    wedgePow (graphPull du ω) k = (2 : ℝ)^k • wedgePow (ω.compLinearMap du) k := by
  rw [graphPull_eq, wedgePow_smul]

end NonlinearBKNMorphism.GraphDegree
