import NonlinearBKNMorphism.Algebra.ExteriorPowers.Wedge
import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
import Batteries.Tactic.OpenPrivate

/-!
# The Lefschetz identity for three-forms

Three successive contractions of Ω^(n+1) = 0 give the identity for
a decomposable three-form. This argument works for arbitrary linear
functionals on the coframe space, without a choice of coordinates.
-/

noncomputable section
namespace NonlinearBKNMorphism.Vanishing.Lefschetz

open HermitianTwoForm
open private commute_pair pairwise_comm repeated_pair from NonlinearBKNMorphism.Algebra.ExteriorPowers.Wedge

variable {W : Type*} [AddCommGroup W] [Module ℝ W] {n : ℕ}
    (x y : Fin n → W)

local notation "Ext" => ExteriorAlgebra ℝ W
local notation "ι₀" => ExteriorAlgebra.ι ℝ

def form : Ext := ∑ j, U x y j

def insert (d : Module.Dual ℝ W) : W :=
  ∑ j, (d (x j) • y j - d (y j) • x j)

def interior (d : Module.Dual ℝ W) : Ext →ₗ[ℝ] Ext :=
  CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℝ W)) d

local notation "Ω" => form x y
local notation "J" => insert x y

theorem interior_mul (d : Module.Dual ℝ W) (a : W) (b : Ext) :
    interior d (ι₀ a * b) = d a • b - ι₀ a * interior d b :=
  CliffordAlgebra.contractLeft_ι_mul _ _ _

theorem interior_form (d : Module.Dual ℝ W) (b : Ext) :
    interior d (Ω * b) = ι₀ (J d) * b + Ω * interior d b := by
  simp only [form,insert,Finset.sum_mul,map_sum,map_sub,map_smul,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [U,mul_assoc,interior_mul,interior_mul,sub_mul,smul_mul_assoc,smul_mul_assoc,
    mul_sub,mul_smul_comm,sub_sub_eq_add_sub,mul_assoc]
  abel

theorem commute (a : W) : Ω * ι₀ a = ι₀ a * Ω :=
  (Commute.sum_right Finset.univ (U x y) (ι₀ a)
    (fun _ _ => commute_pair _ _ _)).symm.eq

theorem interior_power (d : Module.Dual ℝ W) (m : ℕ) :
    interior d (Ω ^ m) = (m : ℝ) • (ι₀ (J d) * Ω ^ (m-1)) := by
  induction m with
  | zero =>
    simp only [Nat.cast_zero,zero_smul,pow_zero]
    exact CliffordAlgebra.contractLeft_one _ _
  | succ m ih =>
    rw [pow_succ',interior_form,ih,mul_smul_comm,← mul_assoc,commute,mul_assoc,
      Nat.add_sub_cancel,Nat.cast_succ]
    cases m with
    | zero => simp
    | succ m => rw [Nat.add_sub_cancel,← pow_succ',add_smul,one_smul,add_comm]

theorem nilpotent : Ω ^ (n+1) = 0 := by
  have h : (Finset.univ : Finset (Fin n)).powersetCard (n + 1) = ∅ :=
    Finset.powersetCard_eq_empty.mpr (by simp)
  rw [form,pow_divided _ (pairwise_comm x y) (repeated_pair x y),h,Finset.sum_empty,smul_zero]

theorem insert_top (d : Module.Dual ℝ W) : ι₀ (J d) * Ω ^ n = 0 := by
  have h := interior_power x y d (n+1)
  rw [nilpotent,map_zero,Nat.add_sub_cancel] at h
  exact (smul_eq_zero.mp h.symm).resolve_left (by positivity)

theorem pair_top (a b : Module.Dual ℝ W) :
    (n : ℝ) • (ι₀ (J a) * (ι₀ (J b) * Ω ^ (n-1))) = b (J a) • Ω ^ n := by
  have h := congrArg (interior b) (insert_top x y a)
  rw [interior_mul,interior_power,mul_smul_comm,map_zero,sub_eq_zero] at h
  exact h.symm

/-- Contraction of three covectors on a symplectic pair. -/
def traceThree (a b c : Module.Dual ℝ W) : W :=
  b (J a) • J c - c (J a) • J b + c (J b) • J a

theorem triple_top (hn : 0 < n) (a b c : Module.Dual ℝ W) :
    ((n-1 : ℕ) : ℝ) • (ι₀ (J a) * (ι₀ (J b) * (ι₀ (J c) * Ω ^ (n-2)))) =
      ι₀ (traceThree x y a b c) * Ω ^ (n-1) := by
  have h := congrArg (interior c) (pair_top x y a b)
  rw [map_smul,map_smul,interior_mul,interior_mul,interior_power,interior_power,
    show n - 1 - 1 = n - 2 by omega,smul_comm (b (J a)) (n : ℝ)] at h
  have h' := (smul_right_injective (Ext)
    (show (n : ℝ) ≠ 0 by exact_mod_cast hn.ne')) h
  simp only [traceThree,map_add,map_sub,map_smul,add_mul,sub_mul,smul_mul_assoc]
  rw [mul_sub,mul_smul_comm,mul_smul_comm] at h'
  rw [mul_smul_comm] at h'
  rw [← h']
  abel

end NonlinearBKNMorphism.Vanishing.Lefschetz
