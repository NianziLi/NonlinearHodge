import ComplexFiberBundle.Geometry.HiggsBundles.SymmetricAction
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Real.Sqrt
open Module

namespace ComplexFiberBundle.Geometry.HiggsBundles.Veronese
noncomputable section

def sqOfSum : Power 2 2 →ₗ[ℂ] ℂ :=
  let a : Vec 2 →ₗ[ℂ] ℂ := (LinearMap.proj (0:Fin 2) : Vec 2 →ₗ[ℂ] ℂ) +
    (LinearMap.proj (1:Fin 2) : Vec 2 →ₗ[ℂ] ℂ)
  let B := (MultilinearMap.mkPiAlgebra ℂ (Fin 2) ℂ).compLinearMap
    (fun _ : Fin 2 => a)
  descend (PiTensorProduct.lift B) (by
    intro e f
    rw [PiTensorProduct.lift.tprod,PiTensorProduct.lift.tprod]
    exact Equiv.prod_comp e (fun j => a (f j)))

def squareTensor (v : Vec 2) : Power 2 2 :=
  SymmetricPower.tprod ℂ (fun _ : Fin 2 => v)

lemma sqOfSum_apply (v : Vec 2) :
    sqOfSum (squareTensor v) = (v 0 + v 1)^2 := by
  unfold sqOfSum squareTensor SymmetricPower.tprod
  simp only [LinearMap.compMultilinearMap_apply,descend_mk,PiTensorProduct.lift.tprod]
  change (∏ _ : Fin 2, (v 0 + v 1)) = (v 0 + v 1)^2
  rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin]

/-- Normalized coordinates on the binary symmetric square. -/
def binary : Power 2 2 →ₗ[ℂ] Vec 3 :=
  LinearMap.pi ![powerTest 0 2, ((Real.sqrt 2:ℂ)/2) •
    (sqOfSum - powerTest 0 2 - powerTest 1 2), powerTest 1 2]

theorem binary_apply (v : Vec 2) :
    binary (squareTensor v) = ![(v 0)^2,(Real.sqrt 2 : ℂ) * v 0 * v 1,(v 1)^2] := by
  funext i
  fin_cases i
  · exact powerTest_apply 0 v
  · change (Real.sqrt 2:ℂ)/2 * (sqOfSum (squareTensor v) -
      powerTest 0 2 (squareTensor v) - powerTest 1 2 (squareTensor v)) = _
    rw [sqOfSum_apply]
    unfold squareTensor
    rw [powerTest_apply,powerTest_apply]
    change _ = (Real.sqrt 2:ℂ) * v 0 * v 1
    ring
  · exact powerTest_apply 1 v

lemma binary_surjective : Function.Surjective binary := by
  have hn : (Real.sqrt 2 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos_of_pos (by norm_num)).ne'
  intro v
  let a := squareTensor ![1,0]
  let b := squareTensor ![0,1]
  let c := squareTensor ![1,1] - a - b
  refine ⟨v 0 • a + v 2 • b + (v 1 / (Real.sqrt 2 : ℂ)) • c,?_⟩
  dsimp only [c,a,b]
  rw [map_add,map_add,map_smul,map_smul,map_smul,map_sub,map_sub,
    binary_apply,binary_apply,binary_apply]
  funext i
  fin_cases i <;> simp [hn,smul_eq_mul]

def binaryCoordinates : Power 2 2 ≃ₗ[ℂ] Vec 3 :=
  letI : FiniteDimensional ℂ (Power 2 2) := Module.Finite.of_basis (symBasis 2 2)
  LinearEquiv.ofBijective binary ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by rw [symmetric_finrank,Module.finrank_pi,Fintype.card_fin]; rfl)).mpr
    binary_surjective,binary_surjective⟩

theorem binary_formula (v : Vec 2) :
    binaryCoordinates (SymmetricPower.tprod ℂ (fun _ : Fin 2 => v)) =
      ![(v 0)^2,(Real.sqrt 2 : ℂ) * v 0 * v 1,(v 1)^2] :=
  binary_apply v

end
end ComplexFiberBundle.Geometry.HiggsBundles.Veronese
