import NonlinearBKNMorphism.Analysis.Vanishing.LefschetzCoframe
import NonlinearBKNMorphism.Analysis.Bochner.ExteriorIntrinsic

/-!
# Lefschetz identity for the exterior derivative of a two-form

Expand the derivative in a constant real basis. Each summand is the
product of a covector and a two-form. The degree-three component is
verified on all triples by alternating uncurrying. This also gives the
primitive part of the exterior derivative in the unitary coframe.
-/

noncomputable section
namespace NonlinearBKNMorphism.Vanishing.Lefschetz

open Bochner Complex ExteriorAlgebra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℝ E]
    {n : ℕ} (e : Module.Basis (Fin n) ℂ E)

local notation "D" => Module.Dual ℝ E
local notation "Ext" => ExteriorAlgebra ℝ (D)
local notation "ι₀" => ExteriorAlgebra.ι ℝ
local notation "Ω" => baseOmega e

theorem Satisfies.add {A B : Ext} (ha : Satisfies e A) (hb : Satisfies e B) :
    Satisfies e (A+B) := by
  have h : lambdaThree e (A+B) = lambdaThree e A + lambdaThree e B := by
    ext v
    simp only [lambda_apply,map_add,LinearMap.add_apply,Finset.sum_add_distrib]
  rw [Satisfies,add_mul,smul_add,h,map_add,add_mul]
  exact congrArg₂ (·+·) ha hb

theorem Satisfies.smul {A : Ext} (ha : Satisfies e A) (r : ℝ) : Satisfies e (r • A) := by
  have h : lambdaThree e (r • A) = r • lambdaThree e A := by
    ext v
    simp only [lambda_apply,map_smul,LinearMap.smul_apply,Finset.smul_sum]
  rw [Satisfies,smul_mul_assoc,smul_comm _ r,h,map_smul,smul_mul_assoc]
  exact congrArg (r • ·) ha

theorem Satisfies.sum {ι : Type*} {s : Finset ι} {a : ι → Ext}
    (h : ∀ i, Satisfies e (a i)) : Satisfies e (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have hz : lambdaThree e 0 = 0 := by ext v; simp [lambda_apply]
    rw [Finset.sum_empty,Satisfies,hz,map_zero,zero_mul,zero_mul,smul_zero]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact Satisfies.add e (h i) ih

theorem one_two (hn : 0 < n) (a : D) (β : Coupling.TwoForm E) :
    Satisfies e (ι₀ a * degreeTwo β) := by
  obtain ⟨k,l,m,h⟩ := degreeTwo_pairs β
  rw [h,Finset.mul_sum]
  exact Satisfies.sum e (fun _ => triple e hn _ _ _)

variable (σ : E → Coupling.TwoForm E) (x : E)

/-- Exterior algebra representative of the actual derivative at x. -/
def derivative : Ext :=
  let b := Module.finBasis ℝ E
  ∑ j, ι₀ (b.coord j) * degreeTwo (fderiv ℝ σ x (b j))

theorem derivative_apply (v : Fin 3 → E) :
    wedgeEval v (derivative σ x) = extDeriv σ x v := by
  let b := Module.finBasis ℝ E
  let L := fderiv ℝ σ x
  have eval (a : E) (r : Fin 2 → E) :
      wedgeEval r (degreeTwo (L a)) = L a r := by
    have hr : r = ![r 0,r 1] := by funext k; fin_cases k <;> rfl
    rw [hr]
    exact degreeTwo_apply _ _ _
  have he (a : E) (r : Fin 2 → E) :
      (∑ j, b.coord j a * L (b j) r) = L a r := by
    let K := (ContinuousAlternatingMap.apply ℝ E ℝ r).comp L
    have h := congrArg K (b.sum_repr a)
    simp only [map_sum,map_smul,smul_eq_mul] at h
    exact h
  change wedgeEval v (∑ j, ι₀ (b.coord j) * degreeTwo (L (b j))) =
    ContinuousAlternatingMap.alternatizeUncurryFin L v
  simp only [map_sum,wedgeEval_ι_mul,eval,ContinuousAlternatingMap.alternatizeUncurryFin_apply,
    zsmul_eq_mul,Int.cast_pow,Int.cast_neg,Int.cast_one,mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum,he]
  rfl

theorem derivative_top (hn : 0 < n) :
    ((n-1 : ℕ) : ℝ) • (derivative σ x * Ω ^ (n-2)) =
      ι₀ (lambdaThree e (derivative σ x)) * Ω ^ (n-1) :=
  Satisfies.sum e (fun _ => one_two e hn _ _)

theorem primitive_vanish (hn : 2 ≤ n) :
    (derivative σ x - ((n-1 : ℕ) : ℝ)⁻¹ •
      (ι₀ (lambdaThree e (derivative σ x)) * Ω)) * Ω ^ (n-2) = 0 := by
  rw [sub_mul,smul_mul_assoc,mul_assoc,← pow_succ',show n-2+1 = n-1 by omega,
    ← derivative_top e σ x (by omega),inv_smul_smul₀ (by exact_mod_cast (show n-1 ≠ 0 by omega)),sub_self]

end NonlinearBKNMorphism.Vanishing.Lefschetz
