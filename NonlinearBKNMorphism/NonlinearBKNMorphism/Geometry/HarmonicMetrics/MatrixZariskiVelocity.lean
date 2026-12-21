import Mathlib
import NonlinearBKNMorphism.Geometry.FlatBundles.MatrixSubgroupProjections

noncomputable section
open NzLean.NonlinearHarmonicMetrics.Definition520
open ComplexFiberBundle.Geometry.FlatBundles.AffineCoordinates

namespace ComplexFiberBundle.Geometry.HarmonicMetrics

set_option maxHeartbeats 2400000

namespace ZariskiVelocity
open NormedSpace

/-- A constant linear system on a Banach space has analytic solutions,
by multiplication by the inverse exponential. -/
private theorem analytic_solution {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (A : E →L[ℝ] E) (x : ℝ → E)
    (hx : ∀ t, HasDerivAt x (A (x t)) t) (t : ℝ) : AnalyticAt ℝ x t := by
  let y := fun s : ℝ => exp (s • (-A)) (x s)
  have hy (s : ℝ) : HasDerivAt y 0 s := by
    have h := (hasDerivAt_exp_smul_const (-A) s).clm_apply (hx s)
    simpa only [y,mul_apply_eq_comp,neg_apply,map_neg,
      neg_add_cancel] using h
  have he : x = fun s : ℝ => exp (s • A) (x 0) := by
    funext s
    have h := is_const_of_deriv_eq_zero (f := y) (fun i => (hy i).differentiableAt)
      (fun i => (hy i).deriv) s 0
    have hs : exp (-(s • A)) (x s) = x 0 := by
      simpa only [y,zero_smul,exp_zero,one_apply_eq_self,smul_neg,neg_zero] using h
    let _ : NormedAlgebra ℚ (E →L[ℝ] E) := NormedAlgebra.restrictScalars ℚ ℝ _
    rw [← hs,← mul_apply_eq_comp,← exp_add_of_commute (Commute.refl _).neg_right,
      add_neg_cancel,exp_zero,one_apply_eq_self]
  have ha : AnalyticAt ℝ (fun s : ℝ => s • A) t := analyticAt_id.smul analyticAt_const
  have hb : AnalyticAt ℝ (fun s : ℝ => exp (s • A)) t :=
    (exp_analytic (𝕂 := ℝ) _).comp ha
  rw [he]
  exact ((ContinuousLinearMap.apply ℝ E (x 0)).analyticAt _).comp hb

variable {I : Type} [Fintype I]

/-- Each component of a complex linear operator is a polynomial
in the input coordinates. -/
private theorem linear_polynomial (A : (I → ℂ) →L[ℂ] (I → ℂ)) (i : I) :
    IsPoly (id : (I → ℂ) → I → ℂ) (fun x => A x i) := by
  let b := Pi.basisFun ℂ I
  have he (x : I → ℂ) : A x i = ∑ j, x j * A (b j) i := by
    have h := congrArg (fun z => A z i) (b.sum_repr x).symm
    simpa only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
      b,Pi.basisFun_repr] using h
  rw [show (fun x => A x i) = (fun x => ∑ j, x j * A (b j) i) from funext he]
  exact poly_sum (fun j (x : I → ℂ) => x j * A (b j) i)
    (fun j => (poly_var _ j).mul (poly_const _ _))

/-- Differentiation along the same linear field for all input paths
defines a polynomial on the ambient affine space. -/
private theorem polynomial_velocity (A : (I → ℂ) →L[ℂ] (I → ℂ))
    (P : MvPolynomial I ℂ) :
    ∃ Q : MvPolynomial I ℂ, ∀ (x : ℝ → I → ℂ) (t : ℝ), HasDerivAt x (A (x t)) t →
      HasDerivAt (fun s => MvPolynomial.eval (x s) P)
        (MvPolynomial.eval (x t) Q) t := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    refine ⟨0,?_⟩
    intro x t _
    simp only [MvPolynomial.eval_C,map_zero]
    exact hasDerivAt_const t _
  | add P Q hp hq =>
    obtain ⟨R,hr⟩ := hp
    obtain ⟨S,hs⟩ := hq
    refine ⟨R+S,?_⟩
    intro x t h
    simp only [map_add]
    exact (hr x t h).add (hs x t h)
  | mul_X P i hp =>
    obtain ⟨R,hr⟩ := hp
    obtain ⟨S,hs⟩ := linear_polynomial A i
    refine ⟨R * MvPolynomial.X i + P * S,?_⟩
    intro x t h
    have he : MvPolynomial.eval (x t) S = A (x t) i := hs _
    simp only [map_add,map_mul,MvPolynomial.eval_X,he]
    exact (hr x t h).mul (hasDerivAt_pi.mp h i)

private theorem analytic_polynomial (x : ℝ → I → ℂ) (t : ℝ) (hx : AnalyticAt ℝ x t)
    (P : MvPolynomial I ℂ) :
    AnalyticAt ℝ (fun s => MvPolynomial.eval (x s) P) t := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    simp only [MvPolynomial.eval_C]
    exact analyticAt_const
  | add P Q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X P i hp =>
    simp only [map_mul,MvPolynomial.eval_X]
    have hh : AnalyticAt ℝ (fun s => x s i) t :=
      ((ContinuousLinearMap.proj i : (I → ℂ) →L[ℝ] ℂ).analyticAt _).comp hx
    exact hp.mul hh

variable {n m : ℕ}

/-- At forward entries the infinitesimal matrix multiplies on the right.
At inverse entries it multiplies on the left. -/
private def entryField (d : I → ℂ) (j : Slot n → I) (s : Slot n) :
    (I → ℂ) →ₗ[ℂ] ℂ where
  toFun u :=
    if s.1 then ∑ k, u (j (true,s.2.1,k)) * d (j (true,k,s.2.2))
    else ∑ k, u (j (false,k,s.2.2)) * d (j (false,s.2.1,k))
  map_add' u v := by
    rcases s with ⟨b,a,c⟩
    cases b <;> simp [add_mul,Finset.sum_add_distrib]
  map_smul' r u := by
    rcases s with ⟨b,a,c⟩
    cases b <;> simp [smul_eq_mul,mul_assoc,Finset.mul_sum]

private theorem forward (x y : LinearUnits n) (i j : Fin n) :
    entries (x*y) (true,i,j) = ∑ k, entries x (true,i,k) * entries y (true,k,j) := by
  let e (a : Fin n) : Fin n → ℂ := fun b => if b = a then 1 else 0
  let v := y.val (e j)
  have hs : (∑ k, v k • e k) = v := by
    funext b
    simp [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,e,mul_ite]
  change x.val v i = ∑ k, x.val (e k) i * v k
  have he := congrArg (fun w => x.val w i) hs.symm
  simpa only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_comm] using he

private theorem backward (x y : LinearUnits n) (i j : Fin n) :
    entries (x*y) (false,i,j) = ∑ k, entries x (false,k,j) * entries y (false,i,k) := by
  change entries ((x*y)⁻¹) (true,i,j) = _
  rw [mul_inv_rev,forward]
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

omit [Fintype I] in
private theorem entry_deriv (d u : I → ℂ) (j : Slot n → I)
    (x : LinearUnits n) (g : ℝ → LinearUnits n)
    (hu : ∀ i, u (j i) = entries x i)
    (hd : ∀ i, HasDerivAt (fun s => entries (g s) i) (d (j i)) 0)
    (i : Slot n) :
    HasDerivAt (fun s => entries (x * g s) i) (entryField d j i u) 0 := by
  rcases i with ⟨b,a,c⟩
  cases b
  · simp only [backward,entryField,LinearMap.coe_mk,AddHom.coe_mk,hu,Bool.false_eq_true,
      ite_false]
    exact HasDerivAt.fun_sum (fun k _ => (hd (false,a,k)).const_mul (entries x (false,k,c)))
  · simp only [forward,entryField,LinearMap.coe_mk,AddHom.coe_mk,hu,ite_true]
    exact HasDerivAt.fun_sum (fun k _ => (hd (true,k,c)).const_mul (entries x (true,a,k)))

private abbrev G (n m : ℕ) := LinearUnits n × LinearUnits m
private abbrev V (n m : ℕ) := Slot n ⊕ Slot m

private def field (d : V n m → ℂ) :
    (V n m → ℂ) →L[ℂ] (V n m → ℂ) :=
  LinearMap.toContinuousLinearMap <| LinearMap.pi
    (Sum.elim (entryField d Sum.inl) (entryField d Sum.inr))

private theorem field_at_zero (g : ℝ → G n m)
    (hd : ∀ i, DifferentiableAt ℝ (fun t => productEntries (g t) i) 0)
    (x : G n m) :
    HasDerivAt (fun t => productEntries (x * g t))
      (field (fun i => deriv (fun s => productEntries (g s) i) 0) (productEntries x)) 0 := by
  let d := fun i => deriv (fun s => productEntries (g s) i) 0
  apply hasDerivAt_pi.mpr
  intro i
  cases i with
  | inl j =>
    exact entry_deriv d (productEntries x) Sum.inl x.1 (fun t => (g t).1)
      (fun _ => rfl) (fun k => (hd (Sum.inl k)).hasDerivAt) j
  | inr j =>
    exact entry_deriv d (productEntries x) Sum.inr x.2 (fun t => (g t).2)
      (fun _ => rfl) (fun k => (hd (Sum.inr k)).hasDerivAt) j

end ZariskiVelocity

open ZariskiVelocity

/-- A one-parameter subgroup stays in the affine Zariski closure if
its right velocities annihilate every defining equation at all points
of the subgroup. Only coordinate differentiability at zero is needed. -/
theorem zarClosure_of_subgroup_velocity {n m : ℕ} {Γ : Type*} [Group Γ]
    (ρ : Γ →* LinearUnits n × LinearUnits m) (g : ℝ → LinearUnits n × LinearUnits m)
    (h0 : g 0 = 1) (hadd : ∀ s t, g (s+t) = g s * g t)
    (hd : ∀ i, DifferentiableAt ℝ (fun t => productEntries (g t) i) 0)
    (hv : ∀ P : MvPolynomial (Slot n ⊕ Slot m) ℂ,
      (∀ γ, MvPolynomial.eval (productEntries (ρ γ)) P = 0) →
      ∀ γ, HasDerivAt (fun t => MvPolynomial.eval (productEntries (ρ γ * g t)) P) 0 0)
    (t : ℝ) : g t ∈ productZarClosure (Set.range ρ) := by
  let x := fun s => productEntries (g s)
  let A := ZariskiVelocity.field (fun i => deriv (fun s => x s i) 0)
  have hx (r : ℝ) : HasDerivAt x (A (x r)) r := by
    have h : HasDerivAt (fun s => productEntries (g r * g s)) (A (x r)) (r-r) := by
      rw [sub_self]
      exact field_at_zero g hd (g r)
    apply (h.comp_sub_const r r).congr_of_eventuallyEq
    exact Filter.Eventually.of_forall fun s => by
      change productEntries (g s) = productEntries (g r * g (s-r))
      rw [← hadd,add_comm r,sub_add_cancel]
  have hz (k : ℕ) (P : MvPolynomial (Slot n ⊕ Slot m) ℂ)
      (hp : ∀ γ, MvPolynomial.eval (productEntries (ρ γ)) P = 0) :
      iteratedDeriv k (fun s => MvPolynomial.eval (x s) P) 0 = 0 := by
    induction k generalizing P with
    | zero =>
      rw [iteratedDeriv_zero]
      simpa only [x,h0,map_one] using hp 1
    | succ k ih =>
      obtain ⟨Q,hQ⟩ := polynomial_velocity A P
      have hq (γ : Γ) : MvPolynomial.eval (productEntries (ρ γ)) Q = 0 := by
        let y := fun s => productEntries (ρ γ * g s)
        have hy : HasDerivAt y (A (y 0)) 0 := by
          have e : y 0 = productEntries (ρ γ) := by simp [y,h0]
          rw [e]
          exact field_at_zero g hd (ρ γ)
        have h := (hQ y 0 hy).unique (hv P hp γ)
        simpa only [y,h0,mul_one] using h
      have he : deriv (fun s => MvPolynomial.eval (x s) P) =
          fun s => MvPolynomial.eval (x s) Q :=
        funext fun s => (hQ x s (hx s)).deriv
      rw [iteratedDeriv_succ',he]
      exact ih Q hq
  intro P hp
  have hP (γ : Γ) := hp (ρ γ) (Set.mem_range_self γ)
  have ha (s : ℝ) : AnalyticAt ℝ (fun r => MvPolynomial.eval (x r) P) s :=
    analytic_polynomial x s (analytic_solution (A.restrictScalars ℝ) x hx s) P
  have hzero : (fun r => MvPolynomial.eval (x r) P) = 0 := by
    apply (AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero 0 ha).mp
    apply ENat.eq_top_iff_forall_ge.mpr
    intro k
    exact (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (ha 0)).mpr
      fun i _ => hz i P hP
  exact congrFun hzero t

end ComplexFiberBundle.Geometry.HarmonicMetrics
end
