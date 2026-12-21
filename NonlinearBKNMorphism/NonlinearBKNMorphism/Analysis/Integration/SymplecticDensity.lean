import NonlinearBKNMorphism.Geometry.Coupling.Minimal
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.LinearCombination

/-!
# The vertical volume of a symplectic connection

The vertical form has matrix Ω. In a frame transported to first order by
`1 + t • M` the matrix of the form is stationary. Differentiating its
determinant gives the conservation law for the vertical density, including
fibers of dimension zero. This is the infinitesimal change of variables
used in the integration argument for Theorem 5.35.
-/

noncomputable section

namespace NonlinearBKNMorphism.Bochner

open Filter
open scoped Topology Matrix.Norms.Operator

variable {k : ℕ}

private theorem det_along {A : ℝ → Matrix (Fin k) (Fin k) ℝ}
    {B : Matrix (Fin k) (Fin k) ℝ} (h : HasDerivAt A B 0) :
    HasDerivAt (fun t => (A t).det)
      (∑ σ : Equiv.Perm (Fin k), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
        ∑ i, (∏ j ∈ Finset.univ.erase i, A 0 (σ j) j) * B (σ i) i) 0 := by
  have entry (i j : Fin k) : HasDerivAt (fun t => A t i j) (B i j) 0 :=
    (Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 h
  simp_rw [Matrix.det_apply']
  apply HasDerivAt.fun_sum
  intro σ _
  exact (HasDerivAt.fun_finsetProd (u := Finset.univ)
    (f := fun i t => A t (σ i) i) (f' := fun i => B (σ i) i)
    (fun i _ => entry _ _)).const_mul _

private theorem det_first_order (M : Matrix (Fin k) (Fin k) ℝ) :
    HasDerivAt (fun t : ℝ => (1 + t • M).det) M.trace 0 := by
  have hn : HasDerivAt (fun t : ℝ => 1 + t • M) M 0 := by
    simpa only [one_smul] using! ((hasDerivAt_id' (0 : ℝ)).smul_const M).const_add (1 : Matrix (Fin k) (Fin k) ℝ)
  have h := det_along hn
  rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin k))] at h
  · simpa [Matrix.trace] using h
  · intro σ _ hσ
    suffices (∑ i, (∏ j ∈ Finset.univ.erase i, (1 + (0 : ℝ) • M) (σ j) j) * M (σ i) i) = 0 by
      rw [this, mul_zero]
    apply Finset.sum_eq_zero
    intro i _
    obtain ⟨j,hj,hm⟩ : ∃ j, j ≠ i ∧ σ j ≠ j := by
      by_contra! hc
      apply hσ
      ext j : 1
      change σ j = j
      by_cases hji : j = i
      · subst j
        by_contra hi
        exact hi (σ.injective (hc (σ i) hi))
      · exact hc j hji
    rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩) (by
      simp [hm]), zero_mul]
  · simp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : E} {ρ : E → ℝ} {Ω : E → Matrix (Fin k) (Fin k) ℝ}

/-- A lift preserving the vertical form preserves its Liouville density.
Only the determinant relation near the point and the infinitesimal
preservation equation at the point are needed. -/
theorem liouville_density (L : E) (M : Matrix (Fin k) (Fin k) ℝ)
    (hρ : DifferentiableAt ℝ ρ x) (hΩ : DifferentiableAt ℝ Ω x)
    (hne : ρ x ≠ 0) (hdet : ∀ᶠ y in 𝓝 x, ρ y ^ 2 = (Ω y).det)
    (hlie : fderiv ℝ Ω x L + M.transpose * Ω x + Ω x * M = 0) :
    fderiv ℝ ρ x L + ρ x * M.trace = 0 := by
  let p (t : ℝ) := x + t • L
  have p0 : p 0 = x := by simp [p]
  have hp : HasDerivAt p L 0 := by
    simpa [p] using ((hasDerivAt_id' (0 : ℝ)).smul_const L).const_add x
  have form : HasDerivAt (fun t => Ω (p t)) (fderiv ℝ Ω x L) 0 := by
    have h := hΩ.hasFDerivAt
    rw [← p0] at h
    simpa only [p0] using! h.comp_hasDerivAt 0 hp
  have den : HasDerivAt (fun t => ρ (p t)) (fderiv ℝ ρ x L) 0 := by
    have h := hρ.hasFDerivAt
    rw [← p0] at h
    simpa only [p0] using! h.comp_hasDerivAt 0 hp
  have jac (N : Matrix (Fin k) (Fin k) ℝ) : HasDerivAt (fun t : ℝ => 1 + t • N) N 0 := by
    simpa only [one_smul] using! ((hasDerivAt_id' (0 : ℝ)).smul_const N).const_add (1 : Matrix (Fin k) (Fin k) ℝ)
  have matrix : HasDerivAt (fun t : ℝ => (1 + t • M.transpose) * Ω (p t) * (1 + t • M)) 0 0 := by
    have h := ((jac M.transpose).mul form).mul (jac M)
    simpa only [Pi.mul_apply, p0, zero_smul, add_zero, one_mul, mul_one,
      add_comm (M.transpose * Ω x), hlie] using! h
  have stationary := det_along matrix
  simp only [Matrix.zero_apply, mul_zero, Finset.sum_const_zero] at stationary
  have eq : (fun t : ℝ => ((1 + t • M.transpose) * Ω (p t) * (1 + t • M)).det)
      =ᶠ[𝓝 (0 : ℝ)] (fun t => ((1 + t • M).det * ρ (p t)) * ((1 + t • M).det * ρ (p t))) := by
    have ht : Tendsto p (𝓝 0) (𝓝 x) := p0 ▸ hp.continuousAt
    filter_upwards [ht.eventually hdet] with t he
    have htr : 1 + t • M.transpose = (1 + t • M).transpose := by simp
    rw [Matrix.det_mul, Matrix.det_mul, htr, Matrix.det_transpose, ← he]
    ring
  have d := (det_first_order M).fun_mul den
  have h := (d.fun_mul d).unique (stationary.congr_of_eventuallyEq eq.symm)
  simp only [p0, zero_smul, add_zero, Matrix.det_one, one_mul] at h
  apply mul_left_cancel₀ (mul_ne_zero (two_ne_zero : (2 : ℝ) ≠ 0) hne)
  rw [mul_zero]
  linear_combination h

open Coupling VectorField

/-- The vertical block of the two-form in constant coordinate vectors. -/
def verticalMatrix (e : Fin k → E) : TwoForm E →L[ℝ] Matrix (Fin k) (Fin k) ℝ where
  toFun w := Matrix.of fun i j => w ![e i, e j]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_matrix fun i j =>
    (ContinuousAlternatingMap.apply ℝ E ℝ ![e i,e j]).continuous

private theorem left_sum (w : TwoForm E) (e : Fin k → E) (a : Fin k → ℝ) (v : E) :
    w ![∑ i, a i • e i, v] = ∑ i, a i * w ![e i, v] := by
  let f : E →L[ℝ] ℝ :=
    (ContinuousAlternatingMap.apply ℝ E ℝ ![v]).comp w.curryLeft
  have eval (u : E) : f u = w ![u,v] := rfl
  simp_rw [← eval, map_sum, map_smul, smul_eq_mul]

/-- Infinitesimal preservation of the vertical form. The matrix M is the
action of the vertical differential of the lift on the given frame.
The coefficients of the lift in the base need not be constant. -/
theorem vertical_lie_zero {W : E → TwoForm E} {L : E → E}
    (e : Fin k → E) (M : Matrix (Fin k) (Fin k) ℝ)
    (hW : DifferentiableAt ℝ W x) (hL : DifferentiableAt ℝ L x)
    (closed : ∀ i j, extDeriv W x ![L x, e i, e j] = 0)
    (orth : ∀ᶠ y in 𝓝 x, ∀ i, W y ![L y, e i] = 0)
    (vertical : ∀ j, fderiv ℝ L x (e j) = ∑ i, M i j • e i) :
    fderiv ℝ (verticalMatrix e ∘ W) x (L x) + M.transpose * verticalMatrix e (W x) +
      verticalMatrix e (W x) * M = 0 := by
  let c (i : Fin k) : E → E := fun _ => e i
  have hc (i : Fin k) : DifferentiableAt ℝ (c i) x := differentiableAt_const _
  have zero (i : Fin k) : pairing W L (c i) =ᶠ[𝓝 x] fun _ => (0 : ℝ) :=
    orth.mono fun _ h => h i
  have br (i : Fin k) : lieBracket ℝ L (c i) x = -(∑ j, M j i • e j) := by
    simp [lieBracket, c, vertical]
  have br' (i j : Fin k) : lieBracket ℝ (c i) (c j) x = 0 := by
    simp [lieBracket, c]
  have neg (u v : E) : W x ![-u,v] = -W x ![u,v] := by
    let f := (ContinuousAlternatingMap.apply ℝ E ℝ ![v]).comp (W x).curryLeft
    exact map_neg f u
  have zeroW (v : E) : W x ![0,v] = 0 :=
    map_zero ((ContinuousAlternatingMap.apply ℝ E ℝ ![v]).comp (W x).curryLeft)
  ext i j
  have cart := cartan_two hW hL (hc i) (hc j)
  have cl : extDeriv W x ![L x,c i x,c j x] = 0 := closed i j
  rw [cl, (zero j).fderiv_eq, (zero i).fderiv_eq, fderiv_fun_const, br, br, br',
    zeroW, neg, neg, left_sum, left_sum] at cart
  have entry : fderiv ℝ (pairing W (c i) (c j)) x (L x) =
      fderiv ℝ (verticalMatrix e ∘ W) x (L x) i j := by
    let f := ContinuousAlternatingMap.apply ℝ E ℝ ![e i,e j]
    change fderiv ℝ (f ∘ W) x (L x) = _
    rw [fderiv_comp x f.differentiableAt hW, f.fderiv,
      fderiv_comp x (verticalMatrix e).differentiableAt hW, (verticalMatrix e).fderiv]
    rfl
  rw [entry] at cart
  simp only [Pi.zero_apply, zero_apply, sub_zero,
    add_zero, sub_neg_eq_add, c] at cart
  have last : (verticalMatrix e (W x) * M) i j = -(∑ l, M l j * W x ![e l, e i]) := by
    rw [Matrix.mul_apply, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    change W x ![e i,e l] * M l j = _
    rw [swap_two, neg_mul, mul_comm]
  rw [Matrix.add_apply, Matrix.add_apply, last, Matrix.mul_apply]
  exact cart.symm

/-- Closedness and symplectic horizontality imply the local Liouville
equation, without solving the equation for parallel transport. -/
theorem liouville_density_of_closed {W : E → TwoForm E} {L : E → E}
    (e : Fin k → E) (M : Matrix (Fin k) (Fin k) ℝ)
    (hρ : DifferentiableAt ℝ ρ x) (hW : DifferentiableAt ℝ W x)
    (hL : DifferentiableAt ℝ L x) (hne : ρ x ≠ 0)
    (hdet : ∀ᶠ y in 𝓝 x, ρ y ^ 2 = (verticalMatrix e (W y)).det)
    (closed : ∀ i j, extDeriv W x ![L x, e i, e j] = 0)
    (orth : ∀ᶠ y in 𝓝 x, ∀ i, W y ![L y, e i] = 0)
    (vertical : ∀ j, fderiv ℝ L x (e j) = ∑ i, M i j • e i) :
    fderiv ℝ ρ x (L x) + ρ x * M.trace = 0 :=
  liouville_density (Ω := verticalMatrix e ∘ W) (L x) M hρ
    ((verticalMatrix e).differentiableAt.comp x hW) hne hdet
    (vertical_lie_zero e M hW hL closed orth vertical)

end NonlinearBKNMorphism.Bochner
