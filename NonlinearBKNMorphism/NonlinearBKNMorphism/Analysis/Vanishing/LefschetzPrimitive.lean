import NonlinearBKNMorphism.Analysis.Vanishing.LefschetzDerivative

/-!
# The primitive component of dΩ

Multiplication by the fundamental form on covectors followed by
contraction is multiplication by n−1. Subtracting the corresponding
Lee term therefore gives a primitive three-form, which vanishes when
multiplied by Ω^(n−2).
-/

noncomputable section
namespace NonlinearBKNMorphism.Vanishing.Lefschetz

open Bochner Complex
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℝ E]
    {n : ℕ} (e : Module.Basis (Fin n) ℂ E)

local notation "D" => Module.Dual ℝ E
local notation "Ext" => ExteriorAlgebra ℝ (D)
local notation "ι₀" => ExteriorAlgebra.ι ℝ
local notation "Ω" => baseOmega e

theorem lambda_covector (hn : 0 < n) (a : D) :
    lambdaThree e (ι₀ a * Ω) = ((n-1 : ℕ) : ℝ) • a := by
  have h (v : E) (i : Fin n) :
      (∑ j, wedgeEval ![v,e j,I • e j] (ι₀ a * (ι₀ (dx e i) * ι₀ (dy e i)))) =
        a v - (dx e i v * a (e i) + dy e i v * a (I • e i)) := by
    rw [Finset.sum_eq_single i]
    · rw [wedgeEval_triple]
      simp only [(unitary_coordinates e i i).1,(unitary_coordinates e i i).2.1,
        (unitary_coordinates e i i).2.2.1,(unitary_coordinates e i i).2.2.2,ite_true]
      ring
    · intro j _ hj
      rw [wedgeEval_triple]
      simp [(unitary_coordinates e i j).1,(unitary_coordinates e i j).2.1,
        (unitary_coordinates e i j).2.2.1,(unitary_coordinates e i j).2.2.2,hj]
    · simp
  ext v
  have hv : (∑ i, (dx e i v * a (e i) + dy e i v * a (I • e i))) = a v := by
    have h₀ := congrArg (fun l : D => l v) (insert_sharp e a)
    simp only [insert,LinearMap.sum_apply,LinearMap.sub_apply,LinearMap.smul_apply,
      sharp_dx,sharp_dy,smul_eq_mul] at h₀
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) h₀
    ring
  simp only [lambda_apply,baseOmega,HermitianTwoForm.U,Finset.mul_sum,map_sum]
  rw [Finset.sum_comm]
  simp only [h,Finset.sum_sub_distrib,hv,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,LinearMap.smul_apply,smul_eq_mul,Nat.cast_sub hn,Nat.cast_one,nsmul_eq_mul]
  ring

def primitive (A : Ext) : Ext :=
  A - ((n-1 : ℕ) : ℝ)⁻¹ • (ι₀ (lambdaThree e A) * Ω)

theorem primitive_contract (hn : 2 ≤ n) (A : Ext) :
    lambdaThree e (primitive e A) = 0 := by
  let B := ι₀ (lambdaThree e A) * Ω
  have h : lambdaThree e (primitive e A) =
      lambdaThree e A - ((n-1 : ℕ) : ℝ)⁻¹ • lambdaThree e B := by
    ext v
    simp only [primitive, B, lambda_apply, map_sub,map_smul,Finset.sum_sub_distrib,
      Finset.smul_sum,LinearMap.sub_apply,LinearMap.smul_apply]
  rw [h,show lambdaThree e B = _ from lambda_covector e (by omega) (lambdaThree e A),
    inv_smul_smul₀ (by exact_mod_cast (show n-1 ≠ 0 by omega)),sub_self]

theorem decompose (hn : 2 ≤ n) (σ : E → Coupling.TwoForm E) (x : E) :
    let A := derivative σ x
    ∃ P : Ext, lambdaThree e P = 0 ∧ P * Ω ^ (n-2) = 0 ∧
      A = P + ((n-1 : ℕ) : ℝ)⁻¹ • (ι₀ (lambdaThree e A) * Ω) := by
  exact ⟨primitive e (derivative σ x), primitive_contract e hn _, primitive_vanish e σ x hn,
    (sub_add_cancel _ _).symm⟩

end NonlinearBKNMorphism.Vanishing.Lefschetz
