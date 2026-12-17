import ComplexFiberBundle.Geometry.WeilCriterion.Representations.WeilCharacterDifferential

/-! # The logarithmic cocycles of a holomorphic line bundle -/

noncomputable section

open Filter Set Topology TopologicalSpace
open scoped Manifold

namespace NonlinearHodge.PaperGeometry.Weil

variable {S E ι : Type*} [TopologicalSpace S] [NormedAddCommGroup E] [NormedSpace ℂ E]
  [ChartedSpace E S]

local notation "IC" => 𝓘(ℂ, ℂ)
local notation "IE" => 𝓘(ℂ, E)

/-- Local logarithms of the line transition maps in a chosen cover. -/
structure LineTransitionLogs (U : ι → Opens S) where
  transition : ι → ι → S → ℂˣ
  cocycle (i j k : ι) (s : S) : s ∈ U i → s ∈ U j → s ∈ U k →
    transition i j s * transition j k s = transition i k s
  log : ι → ι → S → ℂ
  holomorphic (i j : ι) : MDifferentiableOn IE IC (log i j) (U i ∩ U j)
  exp_log (i j : ι) (s : S) : s ∈ U i → s ∈ U j → Complex.exp (log i j s) = transition i j s

namespace LineTransitionLogs

variable {U : ι → Opens S} (A : LineTransitionLogs (E := E) U)

def period : ℂ := 2 * Real.pi * Complex.I

theorem period_ne_zero : period ≠ 0 :=
  mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero

private theorem triple_log_is_period (i j k : ι) (s : S)
    (hi : s ∈ U i) (hj : s ∈ U j) (hk : s ∈ U k) :
    ∃ n : ℤ, A.log i j s + A.log j k s - A.log i k s = n * period := by
  apply Complex.exp_eq_one_iff.mp
  rw [Complex.exp_sub, Complex.exp_add, A.exp_log i j s hi hj, A.exp_log j k s hj hk,
    A.exp_log i k s hi hk, ← Units.val_mul, A.cocycle i j k s hi hj hk]
  exact div_self (A.transition i k s).ne_zero

/-- The integer Čech 2-cochain supplied by the exponential sequence. -/
def chernCocycle (i j k : ι) (s : S) : ℤ := by
  classical
  exact if h : s ∈ (U i : Set S) ∩ (U j : Set S) ∩ (U k : Set S) then
    (A.triple_log_is_period i j k s h.1.1 h.1.2 h.2).choose
  else 0

theorem period_mul_chernCocycle (i j k : ι) (s : S)
    (hi : s ∈ U i) (hj : s ∈ U j) (hk : s ∈ U k) :
    (A.chernCocycle i j k s : ℂ) * period =
      A.log i j s + A.log j k s - A.log i k s := by
  rw [chernCocycle, dif_pos (show s ∈ (U i : Set S) ∩ (U j : Set S) ∩ (U k : Set S) from ⟨⟨hi,hj⟩,hk⟩)]
  exact (A.triple_log_is_period i j k s hi hj hk).choose_spec.symm

/-- The integer triple logarithm is continuous on an overlap, hence
locally constant there. -/
theorem continuousOn_chernCocycle (i j k : ι) :
    ContinuousOn (A.chernCocycle i j k) ((U i : Set S) ∩ (U j : Set S) ∩ (U k : Set S)) := by
  apply Complex.isClosedEmbedding_intCast.isEmbedding.isInducing.continuousOn_iff.mpr
  have h₀ := (A.holomorphic i j).continuousOn.mono (show (U i : Set S) ∩ (U j : Set S) ∩ (U k : Set S) ⊆ (U i : Set S) ∩ (U j : Set S) from inter_subset_left)
  have h₁ := (A.holomorphic j k).continuousOn.mono
    (show (U i : Set S) ∩ (U j : Set S) ∩ (U k : Set S) ⊆ (U j : Set S) ∩ (U k : Set S) from fun _ h => ⟨h.1.2,h.2⟩)
  have h₂ := (A.holomorphic i k).continuousOn.mono
    (show (U i : Set S) ∩ (U j : Set S) ∩ (U k : Set S) ⊆ (U i : Set S) ∩ (U k : Set S) from fun _ h => ⟨h.1.1,h.2⟩)
  refine (((h₀.add h₁).sub h₂).div_const period).congr ?_
  intro s hs
  change (A.chernCocycle i j k s : ℂ) = (A.log i j s + A.log j k s - A.log i k s) / period
  rw [← A.period_mul_chernCocycle i j k s hs.1.1 hs.1.2 hs.2, mul_div_cancel_right₀ _ period_ne_zero]

/-- The alternating coboundary of the integer triple logarithms vanishes. -/
theorem chernCocycle_closed (i j k l : ι) (s : S)
    (hi : s ∈ U i) (hj : s ∈ U j) (hk : s ∈ U k) (hl : s ∈ U l) :
    A.chernCocycle j k l s - A.chernCocycle i k l s +
      A.chernCocycle i j l s - A.chernCocycle i j k s = 0 := by
  apply (Int.cast_injective : Function.Injective (fun n : ℤ => (n : ℂ)))
  suffices h : ((A.chernCocycle j k l s : ℂ) - (A.chernCocycle i k l s : ℂ) +
      (A.chernCocycle i j l s : ℂ) - (A.chernCocycle i j k s : ℂ)) = 0 by
    exact_mod_cast h
  apply (mul_left_injective₀ period_ne_zero)
  change ((A.chernCocycle j k l s : ℂ) - (A.chernCocycle i k l s : ℂ) +
    (A.chernCocycle i j l s : ℂ) - (A.chernCocycle i j k s : ℂ)) * period = 0 * period
  simp only [zero_mul, sub_mul, add_mul,
    A.period_mul_chernCocycle j k l s hj hk hl, A.period_mul_chernCocycle i k l s hi hk hl,
    A.period_mul_chernCocycle i j l s hi hj hl, A.period_mul_chernCocycle i j k s hi hj hk]
  abel

/-- The derivatives of the transition logarithms form a Čech cocycle
with values in holomorphic one-forms. The triple logarithm is locally
constant since its normalized value is an integer. -/
theorem logarithmicDerivative_cocycle (i j k : ι) {s : S}
    (hi : s ∈ U i) (hj : s ∈ U j) (hk : s ∈ U k) :
    (by exact mfderiv IE IC (A.log i j) s : TangentSpace IE s →L[ℂ] ℂ) +
      (by exact mfderiv IE IC (A.log j k) s : TangentSpace IE s →L[ℂ] ℂ) =
      (by exact mfderiv IE IC (A.log i k) s : TangentSpace IE s →L[ℂ] ℂ) := by
  have hn (r t : ι) (hr : s ∈ U r) (ht : s ∈ U t) :
      (U r ∩ U t : Set S) ∈ 𝓝 s :=
    ((U r).isOpen.inter (U t).isOpen).mem_nhds ⟨hr,ht⟩
  have hs : ((U i : Set S) ∩ (U j : Set S) ∩ (U k : Set S)) ∈ 𝓝 s :=
    (((U i).isOpen.inter (U j).isOpen).inter (U k).isOpen).mem_nhds ⟨⟨hi,hj⟩,hk⟩
  have hloc : A.chernCocycle i j k =ᶠ[𝓝 s] fun _ => A.chernCocycle i j k s :=
    ((A.continuousOn_chernCocycle i j k s ⟨⟨hi,hj⟩,hk⟩).continuousAt hs)
      (isOpen_discrete {A.chernCocycle i j k s} |>.mem_nhds (Set.mem_singleton _))
  have heq : (fun t => A.log i j t + A.log j k t - A.log i k t) =ᶠ[𝓝 s]
      fun _ => (A.chernCocycle i j k s : ℂ) * period := by
    filter_upwards [hs, hloc] with t ht hconst
    rw [← A.period_mul_chernCocycle i j k t ht.1.1 ht.1.2 ht.2, hconst]
  have h := heq.mfderiv_eq (I := IE) (I' := IC)
  have h₀ := (A.holomorphic i j).mdifferentiableAt (hn i j hi hj)
  have h₁ := (A.holomorphic j k).mdifferentiableAt (hn j k hj hk)
  have h₂ := (A.holomorphic i k).mdifferentiableAt (hn i k hi hk)
  change (mfderiv IE IC (A.log i j + A.log j k - A.log i k) s : TangentSpace IE s →L[ℂ] ℂ) = _ at h
  rw [mfderiv_sub (h₀.add h₁) h₂, mfderiv_add h₀ h₁, mfderiv_const] at h
  exact sub_eq_zero.mp h

/-- A logarithm of the transition differentiates to the affine shift in
the holomorphic line connection law. -/
theorem mfderiv_log_eq (i j : ι) {s : S} (hi : s ∈ U i) (hj : s ∈ U j) (v : E) :
    mfderiv IE IC (A.log i j) s v =
      ((A.transition i j s : ℂ)⁻¹ • ContinuousLinearMap.id ℂ ℂ)
        (mfderiv IE IC (fun x => (A.transition i j x : ℂ)) s v) := by
  have hn : (U i ∩ U j : Set S) ∈ 𝓝 s :=
    ((U i).isOpen.inter (U j).isOpen).mem_nhds ⟨hi,hj⟩
  have hl := (A.holomorphic i j).mdifferentiableAt hn
  have eq : (Complex.exp ∘ A.log i j) =ᶠ[𝓝 s] (fun x => (A.transition i j x : ℂ)) :=
    (show ∀ᶠ x in 𝓝 s, x ∈ (U i ∩ U j : Set S) from hn).mono fun x hx => A.exp_log i j x hx.1 hx.2
  have h := eq.mfderiv_eq (I := IE) (I' := IC)
  rw [mfderiv_comp s (Complex.differentiableAt_exp.mdifferentiableAt) hl,
    mfderiv_eq_fderiv, (Complex.hasDerivAt_exp _).hasFDerivAt.fderiv] at h
  have hval := congrArg (fun M : E →L[ℂ] ℂ => M v) h
  let z : ℂ := mfderiv IE IC (A.log i j) s v
  let w : ℂ := mfderiv IE IC (fun x => (A.transition i j x : ℂ)) s v
  change z * Complex.exp (A.log i j s) = w at hval
  change z = (A.transition i j s : ℂ)⁻¹ * w
  rw [← hval, A.exp_log i j s hi hj, mul_comm z, ← mul_assoc,
    inv_mul_cancel₀ (A.transition i j s).ne_zero, one_mul]

end LineTransitionLogs
end NonlinearHodge.PaperGeometry.Weil
