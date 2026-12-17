import ComplexFiberBundle.Geometry.WeilCriterion.Representations.WeilHomPower

/-! # A holomorphic local connection adapted to the generic kernel filtration

For projections Pₖ onto the kernels of Nᵏ on a punctured open set, take
the sum of dPₖ₊₁ composed with the successive differences Pₖ₊₁ − Pₖ.
No commutativity among the projections is assumed. The sum extends across
the center even if the dimensions of the kernels increase there.
-/

noncomputable section

open Filter Topology TopologicalSpace
open scoped Manifold

namespace NonlinearHodge.PaperGeometry.Weil.Remak

local notation "IC" => 𝓘(ℂ, ℂ)
variable {S ι V : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
  {O : ι → Opens S} {J : ι → ι → S → ℂ →L[ℂ] ℂ}
  [NormedAddCommGroup V] [NormedSpace ℂ V]
  (e : CurveFrames O J) {A : Bundle O V} (N : Hom A A)
  {i : ι} (P : ℕ → S → V →L[ℂ] V) (d : ℕ)

def flagCorrection (i : ι) (s : S) : ℂ →L[ℂ] V →L[ℂ] V :=
  ∑ k ∈ Finset.range d, ((P (k+1) s - P k s).precomp V).comp
    (e.D i (P (k+1)) s)

theorem flagCorrection_hol [FiniteDimensional ℂ V]
    (hol : ∀ n, MDifferentiableOn IC 𝓘(ℂ,V →L[ℂ] V) (P n) (O i)) :
    MDifferentiableOn IC 𝓘(ℂ,ℂ →L[ℂ] V →L[ℂ] V) (flagCorrection e P d i) (O i) := by
  intro s hs
  have h (t : Finset ℕ) : MDifferentiableAt IC 𝓘(ℂ,ℂ →L[ℂ] V →L[ℂ] V)
      (fun y => ∑ k ∈ t, ((P (k+1) y - P k y).precomp V).comp (e.D i (P (k+1)) y)) s := by
    induction t using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact mdifferentiableAt_const
    | insert k t hk ih =>
      simp only [Finset.sum_insert hk]
      have hp (m : ℕ) := (hol m).mdifferentiableAt ((O i).isOpen.mem_nhds hs)
      exact ((((hp (k+1)).sub (hp k)).clm_precomp (F₃ := V)).clm_comp
        (e.hol_D hs (hol (k+1)))).add ih
  exact (h _).mdifferentiableWithinAt

private theorem pow_kills {T : V →L[ℂ] V} {x : V} {k n : ℕ}
    (le : k ≤ n) (hx : (T ^ k) x = 0) : (T ^ n) x = 0 := by
  rw [← Nat.sub_add_cancel le, pow_add, ContinuousLinearMap.mul_apply, hx, map_zero]

variable {P d} {s c : S}

/-- Differentiate the annihilation of Pₖ by Nⁿ for k ≤ n at a
point of the punctured open set. -/
private theorem D_power_projection
    (hol : ∀ n, MDifferentiableOn IC 𝓘(ℂ,V →L[ℂ] V) (P n) (O i))
    (proj : ∀ t, t ∈ O i → t ≠ c → ∀ k ≤ d, ∀ x,
      ((N.matrix i t)^k) (P k t x) = 0 ∧ (((N.matrix i t)^k) x = 0 → P k t x = x))
    (hs : s ∈ O i) (ne : s ≠ c) {k n : ℕ} (hk : k ≤ n) (hn : n ≤ d)
    (v : ℂ) (x : V) :
    ((N.matrix i s)^n) (e.D i (P k) s v x) +
      e.D i ((N.power n).matrix i) s v (P k s x) = 0 := by
  letI : T1Space S := ChartedSpace.t1Space ℂ S
  have near := (O i).isOpen.mem_nhds hs
  have hz : (fun t => ((N.power n).matrix i t).comp (P k t)) =ᶠ[𝓝 s] fun _ => 0 := by
    filter_upwards [near, isOpen_ne.mem_nhds ne] with t ht hne
    exact ContinuousLinearMap.ext fun w =>
      pow_kills hk (proj t ht hne k (le_trans hk hn) w).1
  have f := ((N.power n).hol i).mdifferentiableAt near
  have g := (hol k).mdifferentiableAt near
  change (N.power n).matrix i s _ + _ = 0
  rw [← e.D_comp hs f g, e.D_eq_mfderiv hs (f.clm_comp g),
    hz.mfderiv_eq (I := IC) (I' := 𝓘(ℂ,V →L[ℂ] V)), mfderiv_const]
  rfl

/-- In the horizontal-lift convention, C preserves the kernel of Nⁿ
precisely when Nⁿ Cx + d(Nⁿ)x vanishes on that kernel. -/
theorem flagCorrection_preserves
    (hol : ∀ n, MDifferentiableOn IC 𝓘(ℂ,V →L[ℂ] V) (P n) (O i))
    (proj : ∀ t, t ∈ O i → t ≠ c → ∀ k ≤ d, ∀ x,
      ((N.matrix i t)^k) (P k t x) = 0 ∧ (((N.matrix i t)^k) x = 0 → P k t x = x))
    (hs : s ∈ O i) (ne : s ≠ c) (v : ℂ) (n : ℕ) (hn : n ≤ d)
    (x : V) (hx : ((N.matrix i s)^n) x = 0) :
    ((N.matrix i s)^n) (flagCorrection e P d i s v x) +
      e.D i ((N.power n).matrix i) s v x = 0 := by
  let R := e.D i ((N.power n).matrix i) s v
  let a := fun k => P k s x
  have step (k : ℕ) (hk : k ∈ Finset.range d) :
      ((N.matrix i s)^n) (e.D i (P (k+1)) s v (a (k+1) - a k)) =
        -R (a (k+1) - a k) := by
    have kl := Finset.mem_range.mp hk
    have q := proj s hs ne
    by_cases h : n ≤ k
    · have h₁ : a k = x := (q k kl.le x).2 (pow_kills h hx)
      have h₂ : a (k+1) = x := (q (k+1) kl x).2 (pow_kills (Nat.le_succ_of_le h) hx)
      rw [h₁,h₂,sub_self,map_zero,map_zero,map_zero,neg_zero]
    have hstep : P (k+1) s (a (k+1) - a k) = a (k+1) - a k := by
      apply (q (k+1) kl _).2
      rw [map_sub, show ((N.matrix i s)^(k+1)) (a (k+1)) = 0 from (q _ kl x).1,
        pow_kills (Nat.le_succ k) (q k kl.le x).1, sub_zero]
    have hD := D_power_projection e N hol proj hs ne (Nat.lt_of_not_ge h) hn v
      (a (k+1) - a k)
    rw [hstep] at hD
    exact eq_neg_of_add_eq_zero_left hD
  have a₀ : a 0 = 0 := by
    have hz := (proj s hs ne 0 (Nat.zero_le _) x).1
    rwa [pow_zero, ContinuousLinearMap.one_apply] at hz
  have ad : a d = x := (proj s hs ne d le_rfl x).2 (pow_kills hn hx)
  simp only [flagCorrection, ContinuousLinearMap.sum_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.precomp_apply, ContinuousLinearMap.sub_apply, map_sum]
  rw [Finset.sum_congr rfl step, Finset.sum_neg_distrib, ← map_sum, Finset.sum_range_sub,
    ad, a₀, sub_zero]
  exact neg_add_cancel _

end NonlinearHodge.PaperGeometry.Weil.Remak
