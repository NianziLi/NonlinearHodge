import NonlinearBKNMorphism.Analysis.Vanishing.LefschetzDerivative
import NonlinearBKNMorphism.Cohomology.Transgression.PowerPrimitive

/-!
# Differentiating the actual exterior power

The derivative of a power is computed using the two-form product rule.
Inserting the derivative in each argument and alternating identifies
the result with the exterior algebra product, including its integer
factor. The two-form need not be closed.
-/

noncomputable section
namespace NonlinearBKNMorphism.Vanishing.Lefschetz

open Bochner Complex Coupling
open ExteriorAlgebra (ι)
open private prependL from NonlinearBKNMorphism.Cohomology.Sections.TwoWedge
open private twoWedge_form twoWedge_swap_power from NonlinearBKNMorphism.Cohomology.Transgression.PowerPrimitive

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {α : E → TwoForm E} {x : E} {k : ℕ}

theorem fderiv_twoWedge {σ : E → E [⋀^Fin k]→L[ℝ] ℝ}
    (ha : DifferentiableAt ℝ α x) (hs : DifferentiableAt ℝ σ x) (v : E) :
    fderiv ℝ (fun y => twoWedge (α y) (σ y)) x v =
      twoWedge (fderiv ℝ α x v) (σ x) + twoWedge (α x) (fderiv ℝ σ x v) := by
  let c : TwoForm E →L[ℝ] E →L[ℝ] E [⋀^Fin 1]→L[ℝ] ℝ :=
    ContinuousAlternatingMap.curryLeftLI.toContinuousLinearMap
  let l := ContinuousAlternatingMap.alternatizeUncurryFinCLM (n := k+1) ℝ E ℝ
  let q : (E [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] (E [⋀^Fin 1]→L[ℝ] ℝ) →L[ℝ]
      E [⋀^Fin (k+1)]→L[ℝ] ℝ := prependL
  have hd := (q.hasFDerivAt.comp x hs.hasFDerivAt).clm_comp (c.hasFDerivAt.comp x ha.hasFDerivAt)
  have h := (l.hasFDerivAt.comp x hd).const_smul (2 : ℝ)⁻¹
  refine (DFunLike.congr_fun h.fderiv v).trans ?_
  simp only [_root_.smul_apply,ContinuousLinearMap.comp_apply,_root_.add_apply,map_add,smul_add]
  rfl

theorem twoWedge_smul (a : TwoForm E) (b : E [⋀^Fin k]→L[ℝ] ℝ) (r : ℝ) :
    twoWedge a (r • b) = r • twoWedge a b := by
  apply ContinuousAlternatingMap.ext
  intro v
  simp only [twoWedge_apply,ContinuousAlternatingMap.smul_apply,smul_eq_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

variable [FiniteDimensional ℝ E]

theorem fderiv_power (ha : DifferentiableAt ℝ α x) (m : ℕ) (v : E) :
    fderiv ℝ (fun y => exteriorPower (m+1) (α y)) x v =
      ((m+1 : ℕ) : ℝ) • twoWedge (fderiv ℝ α x v) (exteriorPower m (α x)) := by
  have hd (r : ℕ) : DifferentiableAt ℝ (fun y => exteriorPower r (α y)) x := by
    induction r with
    | zero => simp only [exteriorPower,pow_zero]; exact differentiableAt_const _
    | succ r ih =>
      simp only [← twoWedge_exteriorPower_succ]
      exact differentiableAt_twoWedge ha ih
  induction m with
  | zero =>
    have h₀ (a : TwoForm E) : exteriorPower 0 a = exteriorPower 0 (α x) := by
      simp only [exteriorPower,pow_zero]
    change fderiv ℝ (fun y => exteriorPower 1 (α y)) x v = (1 : ℝ) • _
    simp only [exteriorPower_one,one_smul]
    rw [← h₀ (fderiv ℝ α x v),twoWedge_exteriorPower_succ,exteriorPower_one]
  | succ m ih =>
    have he : (fun y => exteriorPower (m+1+1) (α y)) =
        fun y => twoWedge (α y) (exteriorPower (m+1) (α y)) :=
      funext fun _ => (twoWedge_exteriorPower_succ _ _).symm
    rw [he,fderiv_twoWedge ha (hd (m+1)),ih,twoWedge_smul,twoWedge_swap_power,
      Nat.cast_succ (m+1),add_smul,one_smul]
    exact add_comm _ _

local notation "Ext" => ExteriorAlgebra ℝ (Module.Dual ℝ E)

theorem power_apply (ha : DifferentiableAt ℝ α x) (m : ℕ)
    (U : Ext) (hU : ∃ n : ℕ, ∃ l k : Fin n → Module.Dual ℝ E,
      U = ∑ j, ι ℝ (l j) * ι ℝ (k j))
    (he : ∀ v w : E, wedgeEval ![v,w] U = α x ![v,w])
    (v : Fin (2*(m+1)+1) → E) :
    extDeriv (fun y => exteriorPower (m+1) (α y)) x v =
      ((m+1 : ℕ) : ℝ) * wedgeEval v (derivative α x * U ^ m) := by
  let b := Module.finBasis ℝ E
  let L := fderiv ℝ (fun y => exteriorPower (m+1) (α y)) x
  have h₀ : exteriorPower m (α x) = exteriorForm (2*m) (U ^ m) := by
    apply ContinuousAlternatingMap.ext
    intro r
    rw [exteriorPower_eq (α x) (ContinuousLinearMap.id ℝ E) U he hU]
    rfl
  have hp (a : E) (r : Fin (2*(m+1)) → E) : L a r =
      ((m+1 : ℕ) : ℝ) * wedgeEval r (degreeTwo (fderiv ℝ α x a) * U ^ m) := by
    unfold L
    rw [fderiv_power ha,h₀,twoWedge_form,ContinuousAlternatingMap.smul_apply,
      exteriorForm_apply,smul_eq_mul]
  have hr (a : E) (r : Fin (2*(m+1)) → E) : L a r =
      ((m+1 : ℕ) : ℝ) * ∑ j, b.coord j a * wedgeEval r
        (degreeTwo (fderiv ℝ α x (b j)) * U ^ m) := by
    let K := (ContinuousAlternatingMap.apply ℝ E ℝ r).comp L
    have h := congrArg K (b.sum_repr a)
    simp only [map_sum,map_smul,smul_eq_mul] at h
    change (∑ j, b.coord j a * L (b j) r) = L a r at h
    rw [← h,Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [hp,mul_left_comm]
  change ContinuousAlternatingMap.alternatizeUncurryFin L v = _
  rw [derivative,Finset.sum_mul,map_sum]
  simp only [mul_assoc,wedgeEval_ι_mul,ContinuousAlternatingMap.alternatizeUncurryFin_apply,
    zsmul_eq_mul,Int.cast_pow,Int.cast_neg,Int.cast_one]
  rw [Finset.sum_comm,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [← Finset.mul_sum]
  rw [hr,mul_left_comm]
  rfl

end NonlinearBKNMorphism.Vanishing.Lefschetz
