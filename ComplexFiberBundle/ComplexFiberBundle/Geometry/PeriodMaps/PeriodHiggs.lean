import ComplexFiberBundle.Geometry.PeriodMaps.PeriodDifferential
import Mathlib.Analysis.Calculus.VectorField
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Tactic.Ring
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Symmetric

/-! # Integrability and Hamiltonians of the rank-one Higgs field -/

noncomputable section

namespace NonlinearHodge.PaperGeometry.PeriodCoordinates

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]

/-- The Higgs vector field in a period direction V, on (q,p)-space. -/
def higgsField (V : W →L[ℂ] W) : W × W →L[ℂ] W × W :=
  ((-(Complex.I / 2) • (V.comp (ContinuousLinearMap.snd ℂ W W))).prod 0)

theorem higgsField_holomorphic (V : W →L[ℂ] W) :
    Differentiable ℂ (higgsField V) := (higgsField V).differentiable

/-- Two rank-one Higgs fields have zero Lie bracket as holomorphic
vector fields, for all cotangent coordinates. -/
theorem lieBracket_higgsField (V U : W →L[ℂ] W) (x : W × W) :
    VectorField.lieBracket ℂ (higgsField V) (higgsField U) x = 0 := by
  change fderiv ℂ (higgsField U) x (higgsField V x) -
    fderiv ℂ (higgsField V) x (higgsField U x) = 0
  rw [(higgsField U).fderiv, (higgsField V).fderiv]
  simp [higgsField]

/-- The symmetric bilinear pairing is the coordinate dot product. -/
def cotangentSymplectic (pair : W →L[ℂ] W →L[ℂ] ℂ) (a b : W × W) : ℂ :=
  pair a.2 b.1 - pair b.2 a.1

/-- The Hamiltonian in period direction V is (i/4) times pᵀ V p. -/
def higgsHamiltonian (pair : W →L[ℂ] W →L[ℂ] ℂ) (V : W →L[ℂ] W) (x : W × W) : ℂ :=
  (Complex.I / 4) * pair x.2 (V x.2)

/-- Contraction of the Higgs field with dp ∧ dq equals the actual Fréchet
derivative of its Hamiltonian whenever V is symmetric for the pairing. -/
theorem higgsField_hamiltonian (pair : W →L[ℂ] W →L[ℂ] ℂ) (V : W →L[ℂ] W)
    (symmetric : ∀ a b, pair a (V b) = pair b (V a)) (x v : W × W) :
    cotangentSymplectic pair (higgsField V x) v =
      fderiv ℂ (higgsHamiltonian pair V) x v := by
  let P := ContinuousLinearMap.snd ℂ W W
  let A := pair.comp P
  let B := V.comp P
  have h := (A.hasFDerivAt (x := x)).clm_apply (B.hasFDerivAt (x := x))
  have h' := h.const_mul (Complex.I / 4)
  rw [show fderiv ℂ (higgsHamiltonian pair V) x = _ from h'.fderiv]
  change pair 0 v.1 - pair v.2 (-(Complex.I / 2) • V x.2) =
    Complex.I / 4 * (pair x.2 (V v.2) + pair v.2 (V x.2))
  rw [map_smul, symmetric x.2 v.2]
  simp only [map_zero, ContinuousLinearMap.zero_apply, smul_eq_mul]
  ring

section Matrix

variable {k : ℕ}
local notation "Ck" => Fin k → ℂ

/-- Complex bilinear coordinate pairing on ℂᵏ. -/
def coordinatePairing : Ck →L[ℂ] Ck →L[ℂ] ℂ :=
  ∑ i : Fin k, (ContinuousLinearMap.proj i : Ck →L[ℂ] ℂ).smulRight (ContinuousLinearMap.proj i)

theorem coordinatePairing_apply (a b : Ck) :
    coordinatePairing a b = dotProduct a b := by
  simp [coordinatePairing, dotProduct, ContinuousLinearMap.sum_apply]

/-- Matrix form of the Hamiltonian identity, for any symmetric complex
matrix and the genuine holomorphic symplectic form on the cotangent model. -/
theorem matrix_higgs_hamiltonian (M : Matrix (Fin k) (Fin k) ℂ) (hM : M.IsSymm)
    (x v : Ck × Ck) :
    cotangentSymplectic coordinatePairing (higgsField M.mulVecLin.toContinuousLinearMap x) v =
      fderiv ℂ (fun u : Ck × Ck => (Complex.I / 4) * dotProduct u.2 (M.mulVec u.2)) x v := by
  have symmetric (a b : Ck) : coordinatePairing a (M.mulVecLin.toContinuousLinearMap b) =
      coordinatePairing b (M.mulVecLin.toContinuousLinearMap a) := by
    simp only [coordinatePairing_apply, LinearMap.coe_toContinuousLinearMap, Matrix.mulVecLin_apply]
    change dotProduct a (M.mulVec b) = dotProduct b (M.mulVec a)
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hM.eq, dotProduct_comm]
  rw [higgsField_hamiltonian coordinatePairing M.mulVecLin.toContinuousLinearMap symmetric]
  congr 2
  funext u
  simp [higgsHamiltonian, coordinatePairing_apply]

end Matrix

end NonlinearHodge.PaperGeometry.PeriodCoordinates
