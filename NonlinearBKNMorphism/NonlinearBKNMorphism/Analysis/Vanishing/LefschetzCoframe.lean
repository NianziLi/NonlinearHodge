import NonlinearBKNMorphism.Analysis.Vanishing.LefschetzTriple
import NonlinearBKNMorphism.Analysis.Bochner.ExteriorCofactor

/-!
# The degree-three contraction in a unitary coframe

The symplectic inverse realizes every covector as an insertion in the
fundamental form. The contraction appearing in the threefold insertion
calculation is therefore the ordinary sum over unitary tangent planes.
-/

noncomputable section
namespace NonlinearBKNMorphism.Vanishing.Lefschetz

open Bochner Complex ExteriorAlgebra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {n : ℕ} (e : Module.Basis (Fin n) ℂ E)

local notation "D" => Module.Dual ℝ E
local notation "Ext" => ExteriorAlgebra ℝ (D)
local notation "J" => insert (dx e) (dy e)
local notation "ι₀" => ExteriorAlgebra.ι ℝ

def sharp (a : D) : Module.Dual ℝ (D) where
  toFun b := ∑ j, (a (I • e j) * b (e j) - a (e j) * b (I • e j))
  map_add' b c := by
    simp only [LinearMap.add_apply,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  map_smul' r b := by
    simp only [LinearMap.smul_apply, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring

theorem sharp_dx (a : D) (i : Fin n) : sharp e a (dx e i) = a (I • e i) := by
  change (∑ j, (a (I • e j) * dx e i (e j) - a (e j) * dx e i (I • e j))) = _
  simp [fun j => (unitary_coordinates e i j).1,fun j => (unitary_coordinates e i j).2.2.1]

theorem sharp_dy (a : D) (i : Fin n) : sharp e a (dy e i) = -a (e i) := by
  change (∑ j, (a (I • e j) * dy e i (e j) - a (e j) * dy e i (I • e j))) = _
  simp [fun j => (unitary_coordinates e i j).2.1,fun j => (unitary_coordinates e i j).2.2.2]

theorem insert_sharp (a : D) : J (sharp e a) = a := by
  ext v
  have he : ∑ i, (dx e i v • e i + dy e i v • (I • e i)) = v := by
    refine Eq.trans ?_ (e.sum_repr v)
    refine Finset.sum_congr rfl fun i _ => ?_
    let z := e.repr v i
    change z.re • e i + z.im • (I • e i) = z • e i
    rw [← IsScalarTower.algebraMap_smul ℂ z.re, ← IsScalarTower.algebraMap_smul ℂ z.im]
    change (z.re : ℂ) • e i + (z.im : ℂ) • (I • e i) = _
    rw [← mul_smul, ← add_smul, Complex.re_add_im]
  refine Eq.trans ?_ (congrArg a he)
  simp only [insert,LinearMap.sum_apply,LinearMap.sub_apply,LinearMap.smul_apply,
    sharp_dx,sharp_dy,map_sum,map_add,map_smul,smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

variable [FiniteDimensional ℝ E]

def lambdaThree (A : Ext) : D :=
  ∑ j, ((ContinuousAlternatingMap.apply ℝ E ℝ ![e j,I • e j]).comp
    (exteriorForm 3 A).curryLeft).toLinearMap

theorem lambda_apply (A : Ext) (v : E) :
    lambdaThree e A v = ∑ j, wedgeEval ![v,e j,I • e j] A := by
  rw [lambdaThree,LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun _ _ => exteriorForm_apply _ _ _

omit [FiniteDimensional ℝ E] in
theorem wedgeEval_triple (a b c : D) (u v w : E) :
    wedgeEval ![u,v,w] (ι₀ a * (ι₀ b * ι₀ c)) =
      a u * (b v * c w - b w * c v) - a v * (b u * c w - b w * c u) +
        a w * (b u * c v - b v * c u) := by
  have h : ι₀ a * (ι₀ b * ι₀ c) = ιMulti ℝ 3 ![a,b,c] := by
    rw [ιMulti_succ_apply,ιMulti_succ_apply,ιMulti_succ_apply,ιMulti_zero_apply,mul_one]
    rfl
  rw [h,wedgeEval_multi,Matrix.det_fin_three]
  simp
  ring

theorem trace_eq (a b c : D) :
    traceThree (dx e) (dy e) (sharp e a) (sharp e b) (sharp e c) =
      lambdaThree e (ι₀ a * (ι₀ b * ι₀ c)) := by
  ext v
  simp only [traceThree,insert_sharp,LinearMap.add_apply,LinearMap.sub_apply,
    LinearMap.smul_apply,smul_eq_mul,lambda_apply,wedgeEval_triple]
  simp only [sharp,LinearMap.coe_mk,AddHom.coe_mk,Finset.sum_mul,← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

def Satisfies (A : Ext) : Prop :=
  ((n-1 : ℕ) : ℝ) • (A * baseOmega e ^ (n-2)) = ι₀ (lambdaThree e A) * baseOmega e ^ (n-1)

theorem triple (hn : 0 < n) (a b c : D) : Satisfies e (ι₀ a * (ι₀ b * ι₀ c)) := by
  have h := triple_top (dx e) (dy e) hn (sharp e a) (sharp e b) (sharp e c)
  rw [trace_eq,insert_sharp,insert_sharp,insert_sharp] at h
  rw [Satisfies,mul_assoc, mul_assoc]
  exact h

end NonlinearBKNMorphism.Vanishing.Lefschetz
