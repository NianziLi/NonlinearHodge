import NonlinearBKNMorphism.Geometry.FlatBundles.TransverseLinearSliceThroughPoint
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Tactic.Ring
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.Basic
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Analytic.Inverse
import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Analysis.Analytic.Constructions

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

noncomputable section

open Set
open scoped Manifold

namespace ComplexFiberBundle.Geometry.FlatBundles.LinearSlice

/- Li–Sheng, Proposition 5.23(ii), line 2061.
For the projective graph argument, extend the transverse slice through
an exterior point p to a linear projection defined everywhere on the
compact source. The extra coordinate must avoid every point of the slice.
-/

private lemma exists_form_avoiding_finite
    {N : ℕ} {Y : Type*} (q : Y → Fin (N + 1) → ℂ)
    (p : Fin (N + 1) → ℂ) (hp : p ≠ 0)
    (hext : ∀ x, ¬ ∃ c : ℂ, q x = c • p)
    (s : Set Y) (hs : s.Finite) :
    ∃ U : (Fin (N + 1) → ℂ) →L[ℂ] ℂ,
      U p = 0 ∧ ∀ x ∈ s, U (q x) ≠ 0 := by
  classical
  obtain ⟨i, hi⟩ := not_forall.mp
    (show ¬ ∀ i, p i = 0 from fun h => hp (funext h))
  have sep (x : Y) : ∃ V : (Fin (N + 1) → ℂ) →L[ℂ] ℂ,
      V p = 0 ∧ V (q x) ≠ 0 := by
    obtain ⟨j, hj⟩ := not_forall.mp
      (show ¬ ∀ j, q x j = (q x i / p i) * p j from
        fun h => hext x ⟨q x i / p i, funext h⟩)
    let e : Fin (N + 1) → ((Fin (N + 1) → ℂ) →L[ℂ] ℂ) :=
      fun k => ContinuousLinearMap.proj k
    refine ⟨e j - (p j / p i) • e i, ?_, ?_⟩
    · change p j - (p j / p i) * p i = 0
      rw [div_mul_cancel₀ _ hi, sub_self]
    · change q x j - (p j / p i) * q x i ≠ 0
      apply sub_ne_zero.mpr
      rw [div_mul_eq_mul_div, mul_comm (p j), ← div_mul_eq_mul_div]
      exact hj
  induction s, hs using Set.Finite.induction_on with
  | empty =>
    exact ⟨0, rfl, fun x hx => (Set.notMem_empty x hx).elim⟩
  | @insert a s _ hs ih =>
    obtain ⟨U, hUp, hU⟩ := ih
    obtain ⟨V, hVp, hVa⟩ := sep a
    let bad : Y → ℂ := fun x => -U (q x) / V (q x)
    obtain ⟨t, ht⟩ : ∃ t : ℂ, t ∉ bad '' (insert a s) := by
      by_contra h
      apply (Set.infinite_univ : (Set.univ : Set ℂ).Infinite)
      apply ((hs.insert a).image bad).subset
      intro t _
      exact Classical.byContradiction (fun hn => h ⟨t, hn⟩)
    refine ⟨U + t • V, ?_, ?_⟩
    · change U p + t * V p = 0
      rw [hUp, hVp, mul_zero, add_zero]
    · intro x hx
      change U (q x) + t * V (q x) ≠ 0
      by_cases hv : V (q x) = 0
      · rw [hv, mul_zero, add_zero]
        rcases Set.mem_insert_iff.mp hx with hxa | hxs
        · subst x
          exact (hVa hv).elim
        · exact hU x hxs
      · intro hz
        apply ht
        refine ⟨x, hx, ?_⟩
        change -U (q x) / V (q x) = t
        apply (div_eq_iff hv).mpr
        calc
          -U (q x) = -U (q x) + (U (q x) + t * V (q x)) := by
            rw [hz, add_zero]
          _ = t * V (q x) := neg_add_cancel_left _ _

/-- A projection through p with no base points on the image of q.
The fiber over the last coordinate point is finite and transverse.
In dimension zero this fiber is the entire source, including when the
source is empty. -/
theorem exists_projection_through_exterior_point
    {N d : ℕ} {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
    [ChartedSpace (Fin d → ℂ) Y]
    [IsManifold 𝓘(ℂ,Fin d → ℂ) 1 Y]
    (q : Y → Fin (N + 1) → ℂ)
    (hq : ∀ x, ∀ U : (Fin (N + 1) → ℂ) →L[ℂ] ℂ, U (q x) ≠ 0 →
      MDifferentiableAt 𝓘(ℂ,Fin d → ℂ) 𝓘(ℂ,Fin (N + 1) → ℂ)
        (affineLift q U) x)
    (p : Fin (N + 1) → ℂ) (hp : p ≠ 0)
    (hext : ∀ x, ¬ ∃ c : ℂ, q x = c • p) :
    ∃ (L : Fin d → ((Fin (N + 1) → ℂ) →L[ℂ] ℂ))
      (U : (Fin (N + 1) → ℂ) →L[ℂ] ℂ),
      (∀ i, L i p = 0) ∧ U p = 0 ∧
      {x | ∀ i, L i (q x) = 0}.Finite ∧
      (d = 0 → {x | ∀ i, L i (q x) = 0} = univ) ∧
      ∀ x, (∀ i, L i (q x) = 0) →
        U (q x) ≠ 0 ∧
        Function.Bijective
          (mfderiv 𝓘(ℂ,Fin d → ℂ) 𝓘(ℂ,Fin d → ℂ)
            (fun y i => L i (q y) / U (q y)) x) := by
  obtain ⟨L, hLp, hfin, hdim, htrans⟩ :=
    exists_finite_transverse_linear_slice q hq p hp hext
  obtain ⟨U, hUp, hU⟩ :=
    exists_form_avoiding_finite q p hp hext _ hfin
  refine ⟨L, U, hLp, hUp, hfin, hdim, ?_⟩
  intro x hx
  exact ⟨hU x hx, htrans x hx U (hU x hx)⟩

end ComplexFiberBundle.Geometry.FlatBundles.LinearSlice

end

noncomputable section

open Set
open scoped Manifold

namespace ComplexFiberBundle.Geometry.FlatBundles.LinearSlice

/- Li–Sheng, Proposition 5.23(ii), line 2061. For the projective
algebraization argument, multiply the coordinates of the projection
through p by the original homogeneous coordinates. The resulting
quadrics vanish at p and retain the local immersion property. -/

def quadraticLift {N d : ℕ}
    (A : Option (Fin d) → ((Fin (N + 1) → ℂ) →L[ℂ] ℂ))
    (v : Fin (N + 1) → ℂ) : Option (Fin d) × Fin (N + 1) → ℂ :=
  fun i => A i.1 v * v i.2

/-- A finite system of quadrics through the exterior point with no
common zero on the projective image. -/
theorem exists_quadratic_system_through_exterior_point
    {N d : ℕ} {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
    [ChartedSpace (Fin d → ℂ) Y]
    [IsManifold 𝓘(ℂ,Fin d → ℂ) 1 Y]
    (q : Y → Fin (N + 1) → ℂ)
    (hq : ∀ x, ∀ U : (Fin (N + 1) → ℂ) →L[ℂ] ℂ, U (q x) ≠ 0 →
      MDifferentiableAt 𝓘(ℂ,Fin d → ℂ) 𝓘(ℂ,Fin (N + 1) → ℂ)
        (affineLift q U) x)
    (p : Fin (N + 1) → ℂ) (hp : p ≠ 0)
    (hext : ∀ x, ¬ ∃ c : ℂ, q x = c • p) :
    ∃ A : Option (Fin d) → ((Fin (N + 1) → ℂ) →L[ℂ] ℂ),
      (∀ a, A a p = 0) ∧ quadraticLift A p = 0 ∧
      ∀ x, (∃ a, A a (q x) ≠ 0) ∧ quadraticLift A (q x) ≠ 0 := by
  obtain ⟨L, U, hL, hU, _, _, htrans⟩ :=
    exists_projection_through_exterior_point q hq p hp hext
  let A : Option (Fin d) → ((Fin (N + 1) → ℂ) →L[ℂ] ℂ) :=
    fun | none => U | some i => L i
  have hAp : ∀ a, A a p = 0 := by
    intro a
    cases a with
    | none => exact hU
    | some i => exact hL i
  refine ⟨A, hAp, ?_, ?_⟩
  · funext i
    change A i.1 p * p i.2 = 0
    rw [hAp, zero_mul]
  · intro x
    have ha : ∃ a, A a (q x) ≠ 0 := by
      by_cases hz : ∀ i, L i (q x) = 0
      · exact ⟨none, (htrans x hz).1⟩
      · obtain ⟨i, hi⟩ := not_forall.mp hz
        exact ⟨some i, hi⟩
    refine ⟨ha, ?_⟩
    obtain ⟨a, hax⟩ := ha
    intro hz
    apply hax
    have hqzero : q x = 0 := by
      funext i
      have hi : A a (q x) * q x i = 0 := congrFun hz (a, i)
      exact (mul_eq_zero.mp hi).resolve_left hax
    rw [hqzero, map_zero]

/-- On the chart normalized by A a, the a-th row of the quadratic
lift recovers the entire original normalized lift. The identity also
holds at a zero denominator under Lean's convention for inversion. -/
theorem quadraticLift_immersion
    {N d : ℕ} {Y : Type*}
    (A : Option (Fin d) → ((Fin (N + 1) → ℂ) →L[ℂ] ℂ))
    (a : Option (Fin d)) (q : Y → Fin (N + 1) → ℂ)
    (c : (Fin d → ℂ) → Y) (z : Fin d → ℂ)
    (hw : DifferentiableAt ℂ (affineLift q (A a) ∘ c) z) :
    DifferentiableAt ℂ (quadraticLift A ∘ (affineLift q (A a) ∘ c)) z ∧
    (Function.Injective (fderiv ℂ (affineLift q (A a) ∘ c) z) →
      Function.Injective
        (fderiv ℂ (quadraticLift A ∘ (affineLift q (A a) ∘ c)) z)) := by
  let w := affineLift q (A a) ∘ c
  let R : (Option (Fin d) × Fin (N + 1) → ℂ) →L[ℂ] (Fin (N + 1) → ℂ) :=
    ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (a, i)
  have hdiff : DifferentiableAt ℂ (quadraticLift A ∘ w) z := by
    apply differentiableAt_pi.mpr
    intro i
    exact ((A i.1).differentiableAt.comp z hw).mul
      ((ContinuousLinearMap.proj i.2 : (Fin (N + 1) → ℂ) →L[ℂ] ℂ).differentiableAt.comp z hw)
  have hrow : R ∘ (quadraticLift A ∘ w) = w := by
    funext t i
    change A a ((A a (q (c t)))⁻¹ • q (c t)) *
      ((A a (q (c t)))⁻¹ • q (c t)) i =
      ((A a (q (c t)))⁻¹ • q (c t)) i
    rw [map_smul, smul_eq_mul]
    by_cases h : A a (q (c t)) = 0
    · simp only [h, inv_zero, zero_smul, Pi.zero_apply, mul_zero]
    · rw [inv_mul_cancel₀ h, one_mul]
  refine ⟨hdiff, ?_⟩
  intro hinj u v huv
  have hd := fderiv_comp z R.differentiableAt hdiff
  rw [hrow] at hd
  apply hinj
  change fderiv ℂ w z u = fderiv ℂ w z v
  rw [hd]
  exact congrArg (fderiv ℂ R ((quadraticLift A ∘ w) z)) huv

end ComplexFiberBundle.Geometry.FlatBundles.LinearSlice

end

noncomputable section

open Filter
open scoped Topology

namespace ComplexFiberBundle.Geometry.FlatBundles.LinearSlice

/- Li–Sheng, Proposition 5.23(ii), line 2061. In the projective
algebraization argument, restrict the normalized homogeneous polynomial
and the two normalized coordinate systems to a complex line. The
following maximum principle detects a direction in which the projection
has zero derivative but the original coordinates have nonzero derivative. -/

private lemma scaled_norm_sq_tendsto
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {u : ℂ → E} {a : E} (hu : HasDerivAt u a 0) (hu0 : u 0 = 0) :
    Tendsto (fun t : ℂ => ‖u t‖ ^ 2 / ‖t‖ ^ 2)
      (𝓝[≠] 0) (𝓝 (‖a‖ ^ 2)) := by
  have h : Tendsto (fun t : ℂ => t⁻¹ • u t) (𝓝[≠] 0) (𝓝 a) := by
    simpa only [zero_add, hu0, sub_zero] using
      (hasDerivAt_iff_tendsto_slope_zero.mp hu)
  refine (h.norm.pow 2).congr' (Eventually.of_forall fun t => ?_)
  change ‖t⁻¹ • u t‖ ^ 2 = ‖u t‖ ^ 2 / ‖t‖ ^ 2
  rw [norm_smul, norm_inv, mul_pow, inv_pow, div_eq_mul_inv, mul_comm]

private lemma scaled_weight_tendsto_zero
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {v : ℂ → F} (hv : HasDerivAt v 0 0) (hv0 : v 0 = 0) (n : ℕ) :
    Tendsto (fun t : ℂ => ((1 + ‖v t‖ ^ 2) ^ n - 1) / ‖t‖ ^ 2)
      (𝓝[≠] 0) (𝓝 0) := by
  have hzero : Tendsto (fun t : ℂ => ‖v t‖ ^ 2 / ‖t‖ ^ 2)
      (𝓝[≠] 0) (𝓝 0) := by
    simpa only [norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)] using
      scaled_norm_sq_tendsto hv hv0
  have hcont : Tendsto (fun t : ℂ => 1 + ‖v t‖ ^ 2)
      (𝓝[≠] 0) (𝓝 (1 + ‖v 0‖ ^ 2)) := by
    apply Tendsto.mono_left _ nhdsWithin_le_nhds
    exact tendsto_const_nhds.add (hv.continuousAt.tendsto.norm.pow 2)
  induction n with
  | zero =>
    simp only [pow_zero, sub_self, zero_div]
    exact tendsto_const_nhds
  | succ n ih =>
    have h := (ih.mul hcont).add hzero
    rw [zero_mul, zero_add] at h
    refine h.congr' (Eventually.of_forall fun t => ?_)
    rw [pow_succ]
    ring

/-- At a positive weighted maximum, a direction killed by the normalized
projection is also killed by the normalized ambient coordinates. The
exponent may be zero, and no nonvanishing condition on a punctured
neighborhood is required. -/
theorem deriv_eq_zero_of_weighted_max
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {u : ℂ → E} {v : ℂ → F} {a : E} {f : ℂ → ℂ}
    (n : ℕ) (hu : HasDerivAt u a 0) (hu0 : u 0 = 0)
    (hv : HasDerivAt v 0 0) (hv0 : v 0 = 0)
    (hf : ∀ᶠ t in 𝓝 (0 : ℂ), DifferentiableAt ℂ f t)
    (hf0 : f 0 ≠ 0)
    (hmax : ∀ᶠ t in 𝓝 (0 : ℂ),
      ‖f t‖ * (1 + ‖u t‖ ^ 2) ≤ ‖f 0‖ * (1 + ‖v t‖ ^ 2) ^ n) :
    a = 0 := by
  by_contra ha
  have hpos : 0 < ‖a‖ ^ 2 := pow_pos (norm_pos_iff.mpr ha) 2
  obtain ⟨b, hb, hba⟩ := exists_between hpos
  have hsmall := (scaled_weight_tendsto_zero hv hv0 n).eventually
    (gt_mem_nhds hb)
  have hlarge := (scaled_norm_sq_tendsto hu hu0).eventually
    (lt_mem_nhds hba)
  have hstrict : ∀ᶠ t in 𝓝[≠] (0 : ℂ), ‖f t‖ < ‖f 0‖ := by
    filter_upwards [hsmall, hlarge, hmax.filter_mono nhdsWithin_le_nhds]
      with t hs hl hm
    have hlt : ((1 + ‖v t‖ ^ 2) ^ n - 1) / ‖t‖ ^ 2 <
        ‖u t‖ ^ 2 / ‖t‖ ^ 2 := lt_trans hs hl
    have hw : (1 + ‖v t‖ ^ 2) ^ n < 1 + ‖u t‖ ^ 2 := by
      by_contra h
      have hle : ‖u t‖ ^ 2 ≤ (1 + ‖v t‖ ^ 2) ^ n - 1 := by
        apply le_sub_iff_add_le.mpr
        rw [add_comm]
        exact le_of_not_gt h
      exact hlt.not_ge (div_le_div_of_nonneg_right hle (sq_nonneg ‖t‖))
    have hmul := hm.trans_lt (mul_lt_mul_of_pos_left hw (norm_pos_iff.mpr hf0))
    exact lt_of_mul_lt_mul_right hmul (add_nonneg zero_le_one (sq_nonneg _))
  have hlocal : IsLocalMax (norm ∘ f) (0 : ℂ) := by
    change ∀ᶠ t in 𝓝 (0 : ℂ), ‖f t‖ ≤ ‖f 0‖
    filter_upwards [eventually_nhdsWithin_iff.mp hstrict] with t ht
    by_cases ht0 : t = 0
    · exact le_of_eq (congrArg (fun z => ‖f z‖) ht0)
    · exact (ht ht0).le
  have heq := Complex.eventually_eq_of_isLocalMax_norm hf hlocal
  obtain ⟨t, ht, he⟩ := (hstrict.and (heq.filter_mono nhdsWithin_le_nhds)).exists
  exact ht.ne (congrArg norm he)

open scoped InnerProductSpace

/- Li–Sheng, Proposition 5.23(ii), line 2061. Orthogonal normalization
of a homogeneous lift along a complex line supplies the weights in the
maximum principle above. The derivative of the residual vanishes exactly
when the derivative of the lift is radial. -/
theorem exists_normalized_projective_curve
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {h : ℂ → E} {b : E} (hd : HasDerivAt h b 0) (h0 : h 0 ≠ 0)
    (hh : ∀ᶠ t in 𝓝 (0 : ℂ), DifferentiableAt ℂ h t) :
    ∃ (a : ℂ → ℂ) (r : ℂ → E) (w : E),
      a 0 = 1 ∧ (∀ᶠ t in 𝓝 (0 : ℂ), DifferentiableAt ℂ a t) ∧
      r 0 = 0 ∧ HasDerivAt r w 0 ∧
      (w = 0 ↔ ∃ c : ℂ, b = c • h 0) ∧
      ∀ᶠ t in 𝓝 (0 : ℂ),
        ‖h t‖ ^ 2 = ‖a t‖ ^ 2 * ‖h 0‖ ^ 2 * (1 + ‖r t‖ ^ 2) := by
  let A : E →L[ℂ] ℂ := innerSL ℂ (h 0)
  have hA : A (h 0) ≠ 0 := by
    change ⟪h 0, h 0⟫_ℂ ≠ 0
    exact fun he => h0 (inner_self_eq_zero.mp he)
  let a : ℂ → ℂ := fun t => A (h t) / A (h 0)
  let c : ℂ := A b / A (h 0)
  have ha0 : a 0 = 1 := div_self hA
  have ha : HasDerivAt a c 0 :=
    (A.hasFDerivAt.comp_hasDerivAt 0 hd).div_const _
  have had : ∀ᶠ t in 𝓝 (0 : ℂ), DifferentiableAt ℂ a t := by
    filter_upwards [hh] with t ht
    exact (A.differentiableAt.comp t ht).div_const _
  have hn : (‖h 0‖ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h0)
  let v : ℂ → E := fun t => h t - a t • h 0
  let r : ℂ → E := fun t => (a t * (‖h 0‖ : ℂ))⁻¹ • v t
  let w : E := (‖h 0‖ : ℂ)⁻¹ • (b - c • h 0)
  have hv0 : v 0 = 0 := by
    simp only [v, ha0, one_smul, sub_self]
  have hv : HasDerivAt v (b - c • h 0) 0 :=
    hd.sub (ha.smul_const (h 0))
  have hi : DifferentiableAt ℂ (fun t => (a t * (‖h 0‖ : ℂ))⁻¹) 0 :=
    (ha.differentiableAt.mul_const _).inv (by rw [ha0, one_mul]; exact hn)
  have hr : HasDerivAt r w 0 := by
    have hder := hi.hasDerivAt.smul hv
    simp only [hv0, ha0, one_mul, smul_zero, add_zero] at hder
    have heq : r = (fun t : ℂ => (a t * (‖h 0‖ : ℂ))⁻¹) • v := by
      funext t
      rfl
    rw [heq]
    exact hder
  refine ⟨a, r, w, ha0, had, ?_, hr, ?_, ?_⟩
  · simp only [r, hv0, smul_zero]
  · constructor
    · intro hw
      have hz : b - c • h 0 = 0 :=
        (smul_eq_zero.mp hw).resolve_left (inv_ne_zero hn)
      exact ⟨c, sub_eq_zero.mp hz⟩
    · rintro ⟨k, hk⟩
      have hc : c = k := by
        change A b / A (h 0) = k
        rw [hk, map_smul, smul_eq_mul, mul_div_cancel_right₀ _ hA]
      change (‖h 0‖ : ℂ)⁻¹ • (b - c • h 0) = 0
      rw [hc, hk, sub_self, smul_zero]
  · filter_upwards [ha.continuousAt.eventually_ne (by rw [ha0]; exact one_ne_zero)]
      with t ht
    have horth : ⟪a t • h 0, v t⟫_ℂ = 0 := by
      rw [inner_smul_left]
      have hz : A (v t) = 0 := by
        change A (h t - a t • h 0) = 0
        rw [map_sub, map_smul, smul_eq_mul]
        exact sub_eq_zero.mpr (div_mul_cancel₀ _ hA).symm
      change _ * A (v t) = 0
      rw [hz, mul_zero]
    have hpy : ‖a t • h 0 + v t‖ ^ 2 = ‖a t • h 0‖ ^ 2 + ‖v t‖ ^ 2 := by
      simp only [pow_two]
      exact norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := ℂ)
        (a t • h 0) (v t) horth
    have hsum : a t • h 0 + v t = h t := by
      exact add_sub_cancel _ _
    have hvr : v t = (a t * (‖h 0‖ : ℂ)) • r t := by
      exact (smul_inv_smul₀ (mul_ne_zero ht hn) (v t)).symm
    rw [hsum] at hpy
    rw [hpy, hvr, norm_smul, norm_smul, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    ring

end ComplexFiberBundle.Geometry.FlatBundles.LinearSlice

end

noncomputable section

open Filter
open scoped Topology InnerProductSpace

namespace ComplexFiberBundle.Geometry.FlatBundles.LinearSlice

/- Li–Sheng, Proposition 5.23(ii), line 2061. In the projective graph
argument the numerator is the absolute value of a homogeneous polynomial
of degree 2n - 2 times the squared norm of the original lift. The
quotient is invariant under rescaling the lift. Orthogonal normalization
reduces its maximum principle to the preceding scalar estimate. -/

theorem radial_deriv_of_projective_max
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    {h : ℂ → E} {g : ℂ → F} {f : ℂ → ℂ} {b : E} {d : F}
    (n : ℕ) (hd : HasDerivAt h b 0) (gd : HasDerivAt g d 0)
    (h0 : h 0 ≠ 0) (g0 : g 0 ≠ 0) (f0 : f 0 ≠ 0)
    (hh : ∀ᶠ t in 𝓝 (0 : ℂ), DifferentiableAt ℂ h t)
    (hg : ∀ᶠ t in 𝓝 (0 : ℂ), DifferentiableAt ℂ g t)
    (hf : ∀ᶠ t in 𝓝 (0 : ℂ), DifferentiableAt ℂ f t)
    (hmax : ∀ᶠ t in 𝓝 (0 : ℂ),
      ‖f t‖ * ‖h t‖ ^ 2 / (‖g t‖ ^ 2) ^ n ≤
        ‖f 0‖ * ‖h 0‖ ^ 2 / (‖g 0‖ ^ 2) ^ n)
    (hrad : ∃ c : ℂ, d = c • g 0) :
    ∃ c : ℂ, b = c • h 0 := by
  obtain ⟨a, u, w, ha0, ha, hu0, hu, hw, hnorm⟩ :=
    exists_normalized_projective_curve hd h0 hh
  obtain ⟨k, v, s, hk0, hk, hv0, hv, hs, gnorm⟩ :=
    exists_normalized_projective_curve gd g0 hg
  have hs0 : s = 0 := hs.mpr hrad
  rw [hs0] at hv
  let φ : ℂ → ℂ := fun t => f t * a t ^ 2 / (k t ^ 2) ^ n
  have hφ0 : φ 0 = f 0 := by
    simp only [φ, ha0, hk0, one_pow, mul_one, div_one]
  have hkne : ∀ᶠ t in 𝓝 (0 : ℂ), k t ≠ 0 := by
    apply hk.self_of_nhds.continuousAt.eventually_ne
    rw [hk0]
    exact one_ne_zero
  have hφ : ∀ᶠ t in 𝓝 (0 : ℂ), DifferentiableAt ℂ φ t := by
    filter_upwards [hf, ha, hk, hkne] with t ht hat hkt hne
    exact (ht.mul (hat.pow 2)).div ((hkt.pow 2).pow n)
      (pow_ne_zero n (pow_ne_zero 2 hne))
  have hpos : 0 < ‖h 0‖ ^ 2 / (‖g 0‖ ^ 2) ^ n :=
    div_pos (pow_pos (norm_pos_iff.mpr h0) 2)
      (pow_pos (pow_pos (norm_pos_iff.mpr g0) 2) n)
  apply hw.mp
  apply deriv_eq_zero_of_weighted_max n hu hu0 hv hv0 hφ
    (by rw [hφ0]; exact f0)
  filter_upwards [hmax, hnorm, gnorm] with t ht hut hvt
  have hfactor : ‖f t‖ * ‖h t‖ ^ 2 / (‖g t‖ ^ 2) ^ n =
      (‖φ t‖ * (1 + ‖u t‖ ^ 2) / (1 + ‖v t‖ ^ 2) ^ n) *
        (‖h 0‖ ^ 2 / (‖g 0‖ ^ 2) ^ n) := by
    rw [hut, hvt]
    simp only [φ, norm_div, norm_mul, norm_pow]
    simp only [mul_pow, div_eq_mul_inv, mul_inv_rev]
    ring
  rw [hfactor, mul_div_assoc (‖f 0‖) (‖h 0‖ ^ 2) ((‖g 0‖ ^ 2) ^ n)] at ht
  have hbound : ‖φ t‖ * (1 + ‖u t‖ ^ 2) / (1 + ‖v t‖ ^ 2) ^ n ≤
      ‖f 0‖ := le_of_mul_le_mul_right ht hpos
  rw [hφ0]
  exact (div_le_iff₀ (pow_pos (add_pos_of_pos_of_nonneg zero_lt_one
    (sq_nonneg ‖v t‖)) n)).mp hbound

end ComplexFiberBundle.Geometry.FlatBundles.LinearSlice

end

noncomputable section

open Filter
open scoped Topology InnerProductSpace

namespace ComplexFiberBundle.Geometry.FlatBundles.LinearSlice

/- Li–Sheng, Proposition 5.23(ii), line 2061, projective graph argument.
Use d linear forms on a d-dimensional source. Away from their common
zero locus the induced projective map has a radial tangent direction.
For an immersed affine lift the preceding maximum principle therefore
forces the numerator to vanish at every local maximum of the weight. -/
theorem vanishing_at_projective_max
    {D E F : Type*} [NormedAddCommGroup D] [NormedSpace ℂ D]
    [FiniteDimensional ℂ D]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (e : F ≃ₗ[ℂ] D) (A : E →L[ℂ] ℂ)
    {h : D → E} {g : D → F} {f : D → ℂ} {z : D}
    (n : ℕ) (hg0 : g z ≠ 0)
    (hA : ∀ᶠ y in 𝓝 z, A (h y) = 1)
    (hinj : Function.Injective (fderiv ℂ h z))
    (hh : ∀ᶠ y in 𝓝 z, DifferentiableAt ℂ h y)
    (hg : ∀ᶠ y in 𝓝 z, DifferentiableAt ℂ g y)
    (hf : ∀ᶠ y in 𝓝 z, DifferentiableAt ℂ f y)
    (hmax : ∀ᶠ y in 𝓝 z,
      ‖f y‖ * ‖h y‖ ^ 2 / (‖g y‖ ^ 2) ^ n ≤
        ‖f z‖ * ‖h z‖ ^ 2 / (‖g z‖ ^ 2) ^ n) :
    f z = 0 := by
  by_contra hf0
  have hAz : A (h z) = 1 := hA.self_of_nhds
  have hh0 : h z ≠ 0 := by
    intro hz
    rw [hz, map_zero] at hAz
    exact zero_ne_one hAz
  have hkernel (v : D)
      (hv : ∃ c : ℂ, fderiv ℂ g z v = c • g z) : v = 0 := by
    let γ : ℂ → D := fun t => z + t • v
    have hγ0 : γ 0 = z := by simp only [γ, zero_smul, add_zero]
    have hγ (t : ℂ) : HasDerivAt γ v t := by
      simpa only [γ, id, one_smul] using
        (((hasDerivAt_id t).smul_const v).const_add z)
    have ht : Tendsto γ (𝓝 (0 : ℂ)) (𝓝 z) := by
      simpa only [hγ0] using (hγ 0).continuousAt.tendsto
    have hhd : DifferentiableAt ℂ h (γ 0) := by
      rw [hγ0]
      exact hh.self_of_nhds
    have hgd : DifferentiableAt ℂ g (γ 0) := by
      rw [hγ0]
      exact hg.self_of_nhds
    have hd := hhd.hasFDerivAt.comp_hasDerivAt (0 : ℂ) (hγ 0)
    have gd := hgd.hasFDerivAt.comp_hasDerivAt (0 : ℂ) (hγ 0)
    rw [hγ0] at hd gd
    have hr : ∃ c : ℂ, fderiv ℂ h z v = c • (h ∘ γ) 0 := by
      apply radial_deriv_of_projective_max (h := h ∘ γ) (g := g ∘ γ)
        (f := f ∘ γ) n hd gd
      · simpa only [Function.comp_apply, hγ0] using hh0
      · simpa only [Function.comp_apply, hγ0] using hg0
      · simpa only [Function.comp_apply, hγ0] using hf0
      · filter_upwards [ht.eventually hh] with t hht
        exact hht.comp t (hγ t).differentiableAt
      · filter_upwards [ht.eventually hg] with t hgt
        exact hgt.comp t (hγ t).differentiableAt
      · filter_upwards [ht.eventually hf] with t hft
        exact hft.comp t (hγ t).differentiableAt
      · simpa only [Function.comp_apply, hγ0] using ht.eventually hmax
      · simpa only [Function.comp_apply, hγ0] using hv
    obtain ⟨c, hc⟩ := hr
    rw [Function.comp_apply, hγ0] at hc
    have hconst : HasDerivAt (fun _ : ℂ => (1 : ℂ))
        (A (fderiv ℂ h z v)) 0 := by
      apply (A.hasFDerivAt.comp_hasDerivAt (0 : ℂ) hd).congr_of_eventuallyEq
      filter_upwards [ht.eventually hA] with t hat
      exact hat.symm
    have hc0 := hconst.unique (hasDerivAt_const (0 : ℂ) (1 : ℂ))
    rw [hc, map_smul, hAz, smul_eq_mul, mul_one] at hc0
    apply hinj
    rw [hc, hc0, zero_smul, map_zero]
  let B : D →ₗ[ℂ] D := e.toLinearMap.comp (fderiv ℂ g z).toLinearMap
  have hB : Function.Injective B := by
    intro u v huv
    have he : fderiv ℂ g z u = fderiv ℂ g z v := e.injective huv
    apply sub_eq_zero.mp
    apply hkernel
    exact ⟨0, by rw [map_sub, he, sub_self, zero_smul]⟩
  have hsurj : Function.Surjective B := by
    rw [← LinearMap.injective_iff_surjective]
    exact hB
  obtain ⟨v, hv⟩ := hsurj (e (g z))
  have he : fderiv ℂ g z v = g z := e.injective hv
  have hv0 := hkernel v ⟨1, by rw [one_smul, he]⟩
  rw [hv0, map_zero] at he
  exact hg0 he.symm

end ComplexFiberBundle.Geometry.FlatBundles.LinearSlice

end

noncomputable section

open Set Filter
open scoped Topology Manifold

namespace ComplexFiberBundle.Geometry.FlatBundles.LinearSlice

/- Li–Sheng, Proposition 5.23(ii), line 2061. For the projective graph
argument a polynomial of degree 2n gives a scale-invariant weight when
the squared norm of the projection occurs with exponent n+1. Compactness
and the local maximum principle turn decay at the slice into global
vanishing. No choice of continuous global homogeneous lift is needed. -/

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

def projectiveWeight (G : E →L[ℂ] F) (P : E → ℂ) (n : ℕ) (v : E) : ℝ :=
  ‖P v‖ * ‖v‖ ^ 2 / (‖G v‖ ^ 2) ^ (n + 1)

lemma projectiveWeight_smul (G : E →L[ℂ] F) (P : E → ℂ) (n : ℕ)
    (hP : ∀ (a : ℂ) (v : E), P (a • v) = a ^ (2 * n) * P v)
    (a : ℂ) (ha : a ≠ 0) (v : E) :
    projectiveWeight G P n (a • v) = projectiveWeight G P n v := by
  have hnum : ‖P (a • v)‖ * ‖a • v‖ ^ 2 =
      (‖a‖ ^ 2) ^ (n + 1) * (‖P v‖ * ‖v‖ ^ 2) := by
    rw [hP, norm_mul, norm_pow, norm_smul, mul_pow, pow_mul, pow_succ]
    ring
  unfold projectiveWeight
  rw [hnum, map_smul, norm_smul, mul_pow, mul_pow]
  exact mul_div_mul_left _ _ (pow_ne_zero (n + 1)
    (pow_ne_zero 2 (norm_ne_zero_iff.mpr ha)))

/-- A homogeneous polynomial whose weight tends to zero at every point
of the linear slice vanishes on the entire compact immersed image,
provided it vanishes on the slice itself. This includes an empty source
and a projection with zero-dimensional target. -/
theorem vanishing_of_slice_decay
    {D X : Type*} [NormedAddCommGroup D] [NormedSpace ℂ D]
    [FiniteDimensional ℂ D] [TopologicalSpace X] [CompactSpace X]
    [ChartedSpace D X]
    (e : F ≃ₗ[ℂ] D) (q : X → E) (G : E →L[ℂ] F)
    (P : E → ℂ) (n : ℕ)
    (hP : ∀ (a : ℂ) (v : E), P (a • v) = a ^ (2 * n) * P v)
    (hdP : Differentiable ℂ P)
    (hlift : ∀ x : X, G (q x) ≠ 0 →
      ∃ A : E →L[ℂ] ℂ, (∀ᶠ y in 𝓝 x, A (q y) ≠ 0) ∧
        let w := (fun y : X => (A (q y))⁻¹ • q y) ∘ (chartAt D x).symm
        (∀ᶠ z in 𝓝 (chartAt D x x), DifferentiableAt ℂ w z) ∧
          Function.Injective (fderiv ℂ w (chartAt D x x)))
    (hslice : ∀ x : X, G (q x) = 0 → P (q x) = 0 ∧
      Tendsto (projectiveWeight G P n ∘ q) (𝓝 x) (𝓝 0)) :
    ∀ x : X, P (q x) = 0 := by
  let W := projectiveWeight G P n ∘ q
  have hzero (x : X) (hx : G (q x) = 0) : W x = 0 := by
    change ‖P (q x)‖ * ‖q x‖ ^ 2 / (‖G (q x)‖ ^ 2) ^ (n + 1) = 0
    rw [(hslice x hx).1, norm_zero, zero_mul, zero_div]
  have hlocal (x : X) (hx : G (q x) ≠ 0) :
      ContinuousAt W x ∧ (IsLocalMax W x → W x = 0) := by
    obtain ⟨A, hA, hreg⟩ := hlift x hx
    let c := chartAt D x
    let z := c x
    let w : D → E := (fun y : X => (A (q y))⁻¹ • q y) ∘ c.symm
    let V := projectiveWeight G P n ∘ w
    have hd : (∀ᶠ t in 𝓝 z, DifferentiableAt ℂ w t) ∧
        Function.Injective (fderiv ℂ w z) := hreg
    have hxc : x ∈ c.source := mem_chart_source D x
    have hzt : z ∈ c.target := c.map_source hxc
    have hzx : c.symm z = x := c.left_inv hxc
    have ht : Tendsto c.symm (𝓝 z) (𝓝 x) := by
      have ht' : Tendsto c.symm (𝓝 z) (𝓝 (c.symm z)) :=
        (c.symm.continuousAt hzt).tendsto
      rwa [hzx] at ht'
    have heq : V =ᶠ[𝓝 z] W ∘ c.symm := by
      filter_upwards [ht.eventually hA] with t hat
      exact projectiveWeight_smul G P n hP _ (inv_ne_zero hat) _
    have heqz : V z = W x :=
      heq.self_of_nhds.trans (congrArg W hzx)
    have hG : G (w z) ≠ 0 := by
      change G ((A (q (c.symm z)))⁻¹ • q (c.symm z)) ≠ 0
      rw [hzx, map_smul]
      exact smul_ne_zero (inv_ne_zero hA.self_of_nhds) hx
    have hnorm : ∀ᶠ t in 𝓝 z, A (w t) = 1 := by
      filter_upwards [ht.eventually hA] with t hat
      change A ((A (q (c.symm t)))⁻¹ • q (c.symm t)) = 1
      rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hat]
    constructor
    · have hw := hd.1.self_of_nhds.continuousAt
      have hV : ContinuousAt V z := by
        exact (((hdP (w z)).continuousAt.comp hw).norm.mul
          (hw.norm.pow 2)).div
          (((G.continuous.continuousAt.comp hw).norm.pow 2).pow (n + 1))
          (pow_ne_zero (n + 1) (pow_ne_zero 2 (norm_ne_zero_iff.mpr hG)))
      have hc : Tendsto c (𝓝 x) (𝓝 z) := (c.continuousAt hxc).tendsto
      have hcomp : Tendsto (V ∘ c) (𝓝 x) (𝓝 (W x)) := by
        rw [← heqz]
        exact hV.tendsto.comp hc
      apply hcomp.congr'
      filter_upwards [hc.eventually heq, c.open_source.mem_nhds hxc] with y hy hys
      exact hy.trans (congrArg W (c.left_inv hys))
    · intro hm
      change ∀ᶠ y in 𝓝 x, W y ≤ W x at hm
      have hmv : ∀ᶠ t in 𝓝 z, V t ≤ V z := by
        filter_upwards [heq, ht.eventually hm] with t ht' hm'
        rw [ht', heqz]
        exact hm'
      have hpz : P (w z) = 0 := by
        apply vanishing_at_projective_max (h := w) (g := G ∘ w)
          (f := P ∘ w) e A (n + 1) hG hnorm hd.2 hd.1
        · filter_upwards [hd.1] with t ht'
          exact G.differentiableAt.comp t ht'
        · filter_upwards [hd.1] with t ht'
          exact (hdP (w t)).comp t ht'
        · exact hmv
      rw [← heqz]
      change ‖P (w z)‖ * ‖w z‖ ^ 2 / (‖G (w z)‖ ^ 2) ^ (n + 1) = 0
      rw [hpz, norm_zero, zero_mul, zero_div]
  have hcont : Continuous W := by
    apply continuous_iff_continuousAt.mpr
    intro x
    by_cases hx : G (q x) = 0
    · change Tendsto W (𝓝 x) (𝓝 (W x))
      rw [hzero x hx]
      exact (hslice x hx).2
    · exact (hlocal x hx).1
  intro x
  by_cases hx : G (q x) = 0
  · exact (hslice x hx).1
  by_contra hp
  have hqx : q x ≠ 0 := by
    intro h
    exact hx (by rw [h, map_zero])
  have hpos : 0 < W x :=
    div_pos (mul_pos (norm_pos_iff.mpr hp) (pow_pos (norm_pos_iff.mpr hqx) 2))
      (pow_pos (pow_pos (norm_pos_iff.mpr hx) 2) (n + 1))
  obtain ⟨y, _, hy⟩ := isCompact_univ.exists_isMaxOn
    (show (univ : Set X).Nonempty from ⟨x, mem_univ x⟩) hcont.continuousOn
  have hwy : W y = 0 := by
    by_cases hg : G (q y) = 0
    · exact hzero y hg
    · apply (hlocal y hg).2
      exact Eventually.of_forall fun t => hy (mem_univ t)
  have hle : W x ≤ W y := hy (mem_univ x)
  rw [hwy] at hle
  exact hpos.not_ge hle

end ComplexFiberBundle.Geometry.FlatBundles.LinearSlice

end

noncomputable section

open Filter
open scoped Topology Asymptotics

namespace ComplexFiberBundle.Geometry.FlatBundles.LinearSlice

/- Li–Sheng, Proposition 5.23(ii), line 2061. At a transverse point
of the projective slice, the normalized projection controls distance
in the source chart. A sufficiently high vanishing jet therefore gives
the decay required by vanishing_of_slice_decay. -/

private lemma transverse_chart_bound
    {D F : Type*} [NormedAddCommGroup D] [NormedSpace ℂ D]
    [FiniteDimensional ℂ D] [NormedAddCommGroup F] [NormedSpace ℂ F]
    (e : F ≃ₗ[ℂ] D) {g : D → F} {z : D}
    (hg : DifferentiableAt ℂ g z) (hz : g z = 0)
    (hinj : Function.Injective (fderiv ℂ g z)) :
    ∃ C : ℝ, ∀ᶠ t in 𝓝 z, ‖t - z‖ ≤ C * ‖g t‖ := by
  let _ : FiniteDimensional ℂ F :=
    FiniteDimensional.of_injective e.toLinearMap e.injective
  let L : D →ₗ[ℂ] D := e.toLinearMap.comp (fderiv ℂ g z).toLinearMap
  have hi : Function.Injective L := by
    intro u v h
    exact hinj (e.injective h)
  have hs : Function.Surjective L := by
    rw [← LinearMap.injective_iff_surjective]
    exact hi
  let B : D ≃ₗ[ℂ] D := LinearEquiv.ofBijective L ⟨hi, hs⟩
  let H : F →L[ℂ] D :=
    (B.symm.toLinearMap.comp e.toLinearMap).toContinuousLinearMap
  have hcomp : H.comp (fderiv ℂ g z) = ContinuousLinearMap.id ℂ D := by
    apply ContinuousLinearMap.ext
    intro v
    exact B.symm_apply_apply v
  have hd : HasFDerivAt (H ∘ g) (H.comp (fderiv ℂ g z)) z :=
    H.hasFDerivAt.comp z hg.hasFDerivAt
  rw [hcomp] at hd
  have herr := hd.isLittleO.def (show (0 : ℝ) < 1 / 2 from one_half_pos)
  refine ⟨2 * ‖H‖, ?_⟩
  filter_upwards [herr] with t ht
  change ‖H (g t) - H (g z) - (t - z)‖ ≤ (1 / 2 : ℝ) * ‖t - z‖ at ht
  rw [hz, map_zero, sub_zero] at ht
  have haux : ‖t - z‖ ≤ ‖H (g t)‖ + (1 / 2 : ℝ) * ‖t - z‖ := by
    calc
      ‖t - z‖ = ‖H (g t) - (H (g t) - (t - z))‖ := by
        rw [sub_sub_cancel]
      _ ≤ ‖H (g t)‖ + ‖H (g t) - (t - z)‖ := norm_sub_le _ _
      _ ≤ _ := add_le_add_right ht _
  calc
    ‖t - z‖ = 2 * (‖t - z‖ - (1 / 2 : ℝ) * ‖t - z‖) := by ring
    _ ≤ 2 * ‖H (g t)‖ :=
      mul_le_mul_of_nonneg_left (sub_le_iff_le_add.mpr haux) zero_le_two
    _ ≤ 2 * (‖H‖ * ‖g t‖) :=
      mul_le_mul_of_nonneg_left (H.le_opNorm (g t)) zero_le_two
    _ = 2 * ‖H‖ * ‖g t‖ := (mul_assoc _ _ _).symm

/-- Vanishing through order 2(n+1) in a source chart suffices for
continuous extension of the projective weight by zero at a transverse
slice point. The little-o condition is taken on the full neighborhood,
so the argument also covers a zero-dimensional source chart. -/
theorem projectiveWeight_decay_of_slice_jet
    {D E F : Type*} [NormedAddCommGroup D] [NormedSpace ℂ D]
    [FiniteDimensional ℂ D]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (e : F ≃ₗ[ℂ] D) (G : E →L[ℂ] F) (P : E → ℂ) (n : ℕ)
    {w : D → E} {z : D} (hw : DifferentiableAt ℂ w z)
    (hz : G (w z) = 0)
    (hinj : Function.Injective (fderiv ℂ (G ∘ w) z))
    (hjet : (fun t => ‖P (w t)‖) =o[𝓝 z]
      (fun t => ‖t - z‖ ^ (2 * (n + 1)))) :
    P (w z) = 0 ∧ Tendsto (projectiveWeight G P n ∘ w) (𝓝 z) (𝓝 0) := by
  obtain ⟨C, hC⟩ := transverse_chart_bound e
    (G.differentiableAt.comp z hw) hz hinj
  have hk : 2 * (n + 1) ≠ 0 :=
    Nat.ne_of_gt (Nat.mul_pos (by decide) (Nat.succ_pos n))
  constructor
  · have h := (hjet.def zero_lt_one).self_of_nhds
    simpa only [sub_self, norm_zero, zero_pow hk, one_mul, norm_norm,
      norm_le_zero_iff] using h
  · have hb : (fun t => ‖t - z‖ ^ (2 * (n + 1))) =O[𝓝 z]
        (fun t => ‖G (w t)‖ ^ (2 * (n + 1))) := by
      apply Asymptotics.IsBigO.of_bound (C ^ (2 * (n + 1)))
      filter_upwards [hC] with t ht
      rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _),
        Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _), ← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) ht _
    have hdiv := (hjet.trans_isBigO hb).tendsto_div_nhds_zero
    have hprod := hdiv.mul (hw.continuousAt.tendsto.norm.pow 2)
    rw [zero_mul] at hprod
    refine hprod.congr' (Eventually.of_forall fun t => ?_)
    change ‖P (w t)‖ / ‖G (w t)‖ ^ (2 * (n + 1)) * ‖w t‖ ^ 2 =
      ‖P (w t)‖ * ‖w t‖ ^ 2 / (‖G (w t)‖ ^ 2) ^ (n + 1)
    rw [pow_mul, div_mul_eq_mul_div]

end ComplexFiberBundle.Geometry.FlatBundles.LinearSlice

end

noncomputable section

open Filter
open scoped Topology Manifold Asymptotics

namespace ComplexFiberBundle.Geometry.FlatBundles.LinearSlice

/- Li–Sheng, Proposition 5.23(ii), line 2061. For a homogeneous
polynomial of degree n, vanishing of its Taylor coefficients through
order n gives an O(‖t-z‖^(n+1)) estimate. Taking the fourth power
provides the strict decay required by the projective maximum principle
without increasing the order of the jets that must be prescribed. -/

private lemma fourth_power_jet_decay
    {D : Type*} [NormedAddCommGroup D] {z : D} {f : D → ℂ} (n : ℕ)
    (h : f =O[𝓝 z] (fun t => ‖t - z‖ ^ (n + 1))) :
    (fun t => ‖f t ^ 4‖) =o[𝓝 z]
      (fun t => ‖t - z‖ ^ (2 * (2 * n + 1))) := by
  have hb : (fun t => ‖f t ^ 4‖) =O[𝓝 z]
      (fun t => (‖t - z‖ ^ (n + 1)) ^ 4) :=
    (h.pow 4).norm_left
  apply hb.trans_isLittleO
  have ht : Tendsto (fun t : D => ‖t - z‖ ^ 2) (𝓝 z) (𝓝 0) := by
    have hsub : Continuous (fun t : D => t - z) :=
      continuous_id.sub continuous_const
    simpa only [sub_self, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)] using
      (hsub.tendsto z).norm.pow 2
  apply Asymptotics.isLittleO_iff.mpr
  intro ε hε
  filter_upwards [ht.eventually (gt_mem_nhds hε)] with t ht'
  change ‖(‖t - z‖ ^ (n + 1)) ^ 4‖ ≤
    ε * ‖‖t - z‖ ^ (2 * (2 * n + 1))‖
  rw [Real.norm_of_nonneg (pow_nonneg (pow_nonneg (norm_nonneg _) _) _),
    Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _), ← pow_mul,
    show (n + 1) * 4 = 2 + 2 * (2 * n + 1) by ring, pow_add]
  exact mul_le_mul_of_nonneg_right (le_of_lt ht')
    (pow_nonneg (norm_nonneg _) _)

/-- The normalized homogeneous lift expressed in the source chart. -/
def normalizedChartLift (D : Type*) {X E : Type*}
    [TopologicalSpace D] [TopologicalSpace X] [ChartedSpace D X]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    (q : X → E) (A : E →L[ℂ] ℂ) (x : X) : D → E :=
  (fun y : X => (A (q y))⁻¹ • q y) ∘ (chartAt D x).symm

/-- On a compact projectively immersed source, a degree n homogeneous
polynomial is determined on the image by its jets through order n at a
transverse linear slice. The estimate uses the full neighborhood and
also applies when the source has dimension zero or is empty. -/
theorem vanishing_of_transverse_jets
    {D E F X : Type*} [NormedAddCommGroup D] [NormedSpace ℂ D]
    [FiniteDimensional ℂ D]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [TopologicalSpace X] [CompactSpace X] [ChartedSpace D X]
    (e : F ≃ₗ[ℂ] D) (q : X → E) (G : E →L[ℂ] F)
    (A : X → E →L[ℂ] ℂ) (P : E → ℂ) (n : ℕ)
    (hP : ∀ (a : ℂ) (v : E), P (a • v) = a ^ n * P v)
    (hdP : Differentiable ℂ P)
    (hA : ∀ x, ∀ᶠ y in 𝓝 x, A x (q y) ≠ 0)
    (hlift : ∀ x,
      let w := normalizedChartLift D q (A x) x
      (∀ᶠ t in 𝓝 (chartAt D x x), DifferentiableAt ℂ w t) ∧
        Function.Injective (fderiv ℂ w (chartAt D x x)))
    (htrans : ∀ x, G (q x) = 0 →
      Function.Injective (fderiv ℂ (G ∘ normalizedChartLift D q (A x) x)
        (chartAt D x x)))
    (hjet : ∀ x, G (q x) = 0 →
      (P ∘ normalizedChartLift D q (A x) x) =O[𝓝 (chartAt D x x)]
        (fun t => ‖t - chartAt D x x‖ ^ (n + 1))) :
    ∀ x, P (q x) = 0 := by
  let Q : E → ℂ := fun v => P v ^ 4
  have hQ : ∀ (a : ℂ) (v : E), Q (a • v) = a ^ (2 * (2 * n)) * Q v := by
    intro a v
    change P (a • v) ^ 4 = a ^ (2 * (2 * n)) * P v ^ 4
    rw [hP, mul_pow, ← pow_mul, show n * 4 = 2 * (2 * n) by ring]
  have hall : ∀ x, Q (q x) = 0 := by
    apply vanishing_of_slice_decay e q G Q (2 * n) hQ (hdP.pow 4)
    · intro x _
      exact ⟨A x, hA x, hlift x⟩
    · intro x hx
      let c := chartAt D x
      let z := c x
      let w := normalizedChartLift D q (A x) x
      have hxc : x ∈ c.source := mem_chart_source D x
      have hc : Tendsto c (𝓝 x) (𝓝 z) := (c.continuousAt hxc).tendsto
      have hrel : ∀ᶠ y in 𝓝 x, w (c y) = (A x (q y))⁻¹ • q y := by
        filter_upwards [c.open_source.mem_nhds hxc] with y hy
        change (A x (q (c.symm (c y))))⁻¹ • q (c.symm (c y)) = _
        rw [c.left_inv hy]
      have hwz : w z = (A x (q x))⁻¹ • q x := hrel.self_of_nhds
      have hz : G (w z) = 0 := by
        rw [hwz, map_smul, hx, smul_zero]
      have hd : DifferentiableAt ℂ w z := (hlift x).1.self_of_nhds
      have hj : (fun t => ‖Q (w t)‖) =o[𝓝 z]
          (fun t => ‖t - z‖ ^ (2 * (2 * n + 1))) :=
        fourth_power_jet_decay n (hjet x hx)
      obtain ⟨hzero, hlim⟩ := projectiveWeight_decay_of_slice_jet
        e G Q (2 * n) hd hz (htrans x hx) hj
      constructor
      · rw [hwz, hQ] at hzero
        exact (mul_eq_zero.mp hzero).resolve_left
          (pow_ne_zero _ (inv_ne_zero (hA x).self_of_nhds))
      · apply (hlim.comp hc).congr'
        filter_upwards [hrel, hA x] with y hy hay
        change projectiveWeight G Q (2 * n) (w (c y)) =
          projectiveWeight G Q (2 * n) (q y)
        rw [hy]
        exact projectiveWeight_smul G Q (2 * n) hQ _ (inv_ne_zero hay) _
  intro x
  by_contra h
  exact (pow_ne_zero 4 h) (hall x)

end ComplexFiberBundle.Geometry.FlatBundles.LinearSlice

end

noncomputable section
open Filter Set Asymptotics
open scoped Topology Polynomial
namespace ComplexFiberBundle.Geometry.FlatBundles.LinearSlice.Chow

/-! Leading Taylor terms on a finite transverse fiber. The variable
`none` records degree minus order of vanishing. The variables `some i`
record local coordinates. The key point is to use a Noetherian module
of polynomials on the finite fiber, not a comparison of dimensions. -/

abbrev Domain (d : ℕ) := Fin d → ℂ
abbrev RingD (d : ℕ) := MvPolynomial (Option (Fin d)) ℂ
variable {d : ℕ} {B : Type*} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Homogeneous polynomials on an arbitrary complex normed space, given
by finite sums and products of continuous linear functionals. -/
inductive Form (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] :
    ℕ → (E → ℂ) → Prop
  | zero (n : ℕ) : Form E n (fun _ => 0)
  | const (a : ℂ) : Form E 0 (fun _ => a)
  | linear (u : E →L[ℂ] ℂ) : Form E 1 u
  | add {n : ℕ} {f g : E → ℂ} : Form E n f → Form E n g →
      Form E n (fun x => f x + g x)
  | mul {n m : ℕ} {f g : E → ℂ} : Form E n f → Form E m g →
      Form E (n+m) (fun x => f x * g x)

lemma Form.scale {n : ℕ} {f : E → ℂ} (hf : Form E n f) (a : ℂ) (x : E) :
    f (a • x) = a^n * f x := by
  induction hf with
  | zero => simp
  | const => simp
  | linear => simp
  | add _ _ hi hj => dsimp only; rw [hi,hj,mul_add]
  | mul _ _ hi hj => dsimp only; rw [hi,hj,pow_add];ring

lemma Form.cmul {n : ℕ} {f : E → ℂ} (hf : Form E n f) (a : ℂ) :
    Form E n (fun x => a * f x) := by
  simpa only [zero_add] using (Form.const (E := E) a).mul hf

lemma Form.sub {n : ℕ} {f g : E → ℂ} (hf : Form E n f) (hg : Form E n g) :
    Form E n (fun x => f x - g x) := by
  simpa only [neg_one_mul,sub_eq_add_neg] using hf.add (hg.cmul (-1))

lemma Form.pow {n : ℕ} {f : E → ℂ} (hf : Form E n f) (m : ℕ) :
    Form E (n*m) (fun x => f x ^ m) := by
  induction m with
  | zero => simpa only [mul_zero,pow_zero] using (Form.const (E := E) 1)
  | succ m hm => simp only [pow_succ,Nat.mul_succ];exact hm.mul hf

lemma Form.analyticAt {n : ℕ} {f : E → ℂ} (hf : Form E n f) (x : E) :
    AnalyticAt ℂ f x := by
  induction hf with
  | zero => exact analyticAt_const
  | const => exact analyticAt_const
  | linear u => exact u.analyticAt x
  | add _ _ hi hj => exact hi.add hj
  | mul _ _ hi hj => exact hi.mul hj

structure Fiber (B : Type*) (d : ℕ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] where
  w : B → Domain d → E
  p : E
  U : E →L[ℂ] ℂ
  L : Fin d → (E →L[ℂ] ℂ)
  Up : U p = 0
  Lp : ∀ i, L i p = 0
  analytic : ∀ b, AnalyticAt ℂ (w b) 0
  unit : ∀ b, ∀ᶠ t in 𝓝 0, U (w b t) = 1
  parameters : ∀ b, ∀ᶠ t in 𝓝 0, ∀ i, L i (w b t) = t i

open Polynomial in
private def subst (t : Domain d) : RingD d →+* ℂ[X][X] :=
  MvPolynomial.eval₂Hom (C.comp C) (fun | none => X | some i => C (X * C (t i)))

private def component (v : B → RingD d) (k m : ℕ) (b : B) (t : Domain d) : ℂ :=
  (((subst t) (v b)).coeff k).coeff m

namespace Fiber

variable (H : Fiber B d E)

/-- The leading part v at order m is realized in degree k+m.
Above the threshold N the realizing polynomial must also vanish at p. -/
private def Realizes (N k m : ℕ) (v : B → Domain d → ℂ) : Prop :=
  ∃ P : E → ℂ, Form E (k+m) P ∧ (N < k+m → P H.p = 0) ∧
    ∀ b, (fun t => P (H.w b t) - v b t) =O[𝓝 0] (fun t => ‖t‖ ^ (m+1))

private def Good (N : ℕ) (v : B → RingD d) : Prop :=
  ∀ k m, H.Realizes N k m (component v k m)

variable {H} {N k m : ℕ} {v v' : B → RingD d}

private lemma realizes_zero (H : Fiber B d E) (N k m : ℕ) :
    H.Realizes N k m 0 := by
  refine ⟨_,Form.zero _,fun _ => rfl,fun b => ?_⟩
  simp only [Pi.zero_apply,sub_zero]
  exact isBigO_zero _ _

private lemma good_zero (H : Fiber B d E) (N : ℕ) : H.Good N 0 := by
  intro k m
  have hz : component (0 : B → RingD d) k m = 0 := by
    funext b t
    simp [component]
  rw [hz]
  exact H.realizes_zero _ _ _

private lemma Good.add (h : H.Good N v) (h' : H.Good N v') : H.Good N (v + v') := by
  intro k m
  obtain ⟨P,hP,hp,hb⟩ := h k m
  obtain ⟨Q,hQ,hq,hc⟩ := h' k m
  refine ⟨_,hP.add hQ,fun hn => by rw [hp hn,hq hn,add_zero],fun b => ?_⟩
  apply (hb b).add (hc b) |>.congr_left
  intro t
  simp only [component,Pi.add_apply,map_add,Polynomial.coeff_add]
  ring

private lemma Good.cmul (h : H.Good N v) (a : ℂ) :
    H.Good N ((MvPolynomial.C a : RingD d) • v) := by
  intro k m
  obtain ⟨P,hP,hp,hb⟩ := h k m
  refine ⟨_,hP.cmul a,fun hn => by rw [hp hn,mul_zero],fun b => ?_⟩
  apply (hb b).const_mul_left a |>.congr_left
  intro t
  simp only [component,Pi.smul_apply,smul_eq_mul,map_mul,subst,
    MvPolynomial.eval₂Hom_C,RingHom.comp_apply,Polynomial.coeff_C_mul,mul_sub]

private lemma Good.shift (h : H.Good N v) (i : Option (Fin d)) :
    H.Good N ((MvPolynomial.X i : RingD d) • v) := by
  intro k m
  cases i with
  | none =>
    cases k with
    | zero =>
      have hz : component ((MvPolynomial.X none : RingD d) • v) 0 m = 0 := by
        funext b t
        simp [component,Pi.smul_apply,smul_eq_mul,subst]
      rw [hz]
      exact H.realizes_zero _ _ _
    | succ k =>
      obtain ⟨P,hP,_,hb⟩ := h k m
      have hh : Form E (k.succ+m) (fun x => P x * H.U x) := by
        rw [show k.succ+m = k+m+1 by omega]
        exact hP.mul (Form.linear _)
      refine ⟨_,hh,fun _ => by rw [H.Up,mul_zero],fun b => ?_⟩
      apply (hb b).congr' _ (EventuallyEq.refl _ _)
      filter_upwards [H.unit b] with t hu
      simp only [hu,mul_one,component,Pi.smul_apply,smul_eq_mul,map_mul,subst,
        MvPolynomial.eval₂Hom_X',Polynomial.coeff_X_mul]
  | some i =>
    cases m with
    | zero =>
      have hz : component ((MvPolynomial.X (some i) : RingD d) • v) k 0 = 0 := by
        funext b t
        simp only [component,Pi.smul_apply,smul_eq_mul,map_mul,subst,
          MvPolynomial.eval₂Hom_X',Polynomial.coeff_C_mul,mul_assoc,Polynomial.coeff_X_mul_zero,
          Pi.zero_apply]
      rw [hz]
      exact H.realizes_zero _ _ _
    | succ m =>
      obtain ⟨P,hP,_,hb⟩ := h k m
      have hh : Form E (k+m.succ) (fun x => P x * H.L i x) := by
        rw [show k+m.succ = k+m+1 by omega]
        exact hP.mul (Form.linear _)
      refine ⟨_,hh,fun _ => by rw [H.Lp,mul_zero],fun b => ?_⟩
      have ht : (fun t : Domain d => t i) =O[𝓝 0] fun t => ‖t‖ := by
        apply IsBigO.of_bound 1
        filter_upwards with t
        simpa only [Real.norm_of_nonneg (norm_nonneg _),one_mul] using norm_le_pi_norm t i
      have hprod := (hb b).mul ht
      apply hprod.congr'
      · filter_upwards [H.parameters b] with t hu
        simp only [hu,component,Pi.smul_apply,smul_eq_mul,map_mul,subst,
          MvPolynomial.eval₂Hom_X',Polynomial.coeff_C_mul,mul_assoc,Polynomial.coeff_X_mul]
        ring
      · exact Eventually.of_forall fun t => (pow_succ _ _).symm

private lemma Good.smul (h : H.Good N v) (g : RingD d) : H.Good N (g • v) := by
  induction g using MvPolynomial.induction_on with
  | C a => exact h.cmul a
  | add _ _ h1 h2 => rw [add_smul];exact h1.add h2
  | mul_X p i h1 => rw [mul_comm,mul_smul];exact h1.shift i

private def admissible (H : Fiber B d E) : ℕ →o Submodule (RingD d) (B → RingD d) where
  toFun N :=
    { carrier := {v | H.Good N v}
      zero_mem' := H.good_zero N
      add_mem' := fun h h' => Good.add h h'
      smul_mem' := fun g _ h => Good.smul h g }
  monotone' := by
    intro n m hnm v h k r
    obtain ⟨P,hP,hp,hb⟩ := h k r
    exact ⟨P,hP,fun ha => hp (lt_of_le_of_lt hnm ha),hb⟩

/-- Every leading term of sufficiently high degree can be realized
by a polynomial of the same degree vanishing at the exterior point. -/
private lemma uniform_bound (H : Fiber B d E) [Finite B] :
    ∃ n : ℕ, ∀ m v, n ≤ m → H.Good m v → H.Good n v := by
  let _ := Fintype.ofFinite B
  obtain ⟨n,hn⟩ := monotone_stabilizes_iff_noetherian.mpr inferInstance H.admissible
  refine ⟨n,fun m v h h' => ?_⟩
  change v ∈ H.admissible n
  rw [hn m h]
  exact h'

private def mono (m k : ℕ) (f : Fin m → Fin d) (a : ℂ) : RingD d :=
  (MvPolynomial.X none) ^ k *
    (MvPolynomial.C a * ∏ i, MvPolynomial.X (some (f i)))

open Polynomial in
private lemma mono_value (m k : ℕ) (f : Fin m → Fin d) (a : ℂ) (t : Domain d) :
    (subst t) (mono m k f a) =
      X^k * C (X^m * C ((∏ i, t (f i)) * a)) := by
  simp only [mono,subst,map_mul,map_pow,map_prod,MvPolynomial.eval₂Hom_X',
    MvPolynomial.eval₂Hom_C,RingHom.comp_apply,Finset.prod_mul_distrib,
    Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  ring

private lemma encode (k m : ℕ)
    (T : B → ContinuousMultilinearMap ℂ (fun _ : Fin m => Domain d) ℂ) :
    ∃ v : B → RingD d, ∀ r s, component v r s =
      if (r,s) = (k,m) then (fun b t => T b (fun _ => t)) else 0 := by
  let e : Fin d → Domain d := fun i j => if i = j then 1 else 0
  let a : B → (Fin m → Fin d) → ℂ := fun b f => T b (fun i => e (f i))
  let v := fun b => ∑ f : Fin m → Fin d, mono m k f (a b f)
  have hv (b : B) (t : Domain d) :
      (subst t) (v b) =
        Polynomial.X^k * Polynomial.C (Polynomial.X^m *
          Polynomial.C (T b (fun _ => t))) := by
    have hT : T b (fun _ => t) = ∑ f : Fin m → Fin d, (∏ i, t (f i)) * a b f := by
      have hid : (fun _ : Fin m => t) = (fun _ => ∑ i, t i • e i) :=
        funext (fun _ => pi_eq_sum_univ t)
      rw [hid,(T b).map_sum (fun _ i => t i • e i)]
      exact Finset.sum_congr rfl fun f _ =>
        (T b).map_smul_univ (fun i => t (f i)) (fun i => e (f i))
    simp only [v,map_sum,mono_value,hT,Finset.mul_sum]
  refine ⟨v,fun r s => ?_⟩
  funext b t
  rw [component,hv]
  by_cases hr : r = k
  · subst r
    simp only [Polynomial.coeff_mul_C,Polynomial.coeff_X_pow,ite_true,one_mul,
      Prod.mk.injEq,true_and]
    by_cases hs : s = m <;> simp [hs]
  · rw [Polynomial.coeff_mul_C,Polynomial.coeff_X_pow,ite_eq_right hr,zero_mul]
    simp [hr]

private lemma power_step (m : ℕ) :
    (fun t : Domain d => ‖t‖^(m+1)) =O[𝓝 0] (fun t => ‖t‖^m) := by
  apply IsBigO.of_bound 1
  filter_upwards [Metric.ball_mem_nhds (0 : Domain d) zero_lt_one] with t ht
  have hle : ‖t‖ ≤ 1 := by simpa only [dist_zero_right] using (Metric.mem_ball.mp ht).le
  simp only [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _),one_mul]
  rw [pow_succ]
  exact mul_le_of_le_one_right (pow_nonneg (norm_nonneg _) _) hle

private lemma diagonal_zero (T : ContinuousMultilinearMap ℂ (fun _ : Fin m => Domain d) ℂ)
    (h : (fun t => T (fun _ => t)) =O[𝓝 0] (fun t => ‖t‖^(m+1))) (v : Domain d) :
    T (fun _ => v) = 0 := by
  obtain ⟨C,hC⟩ := isBigO_iff.mp h
  have hm : Tendsto (fun z : ℂ => z • v) (𝓝[≠] 0) (𝓝 0) := by
    have hcont : Continuous (fun z : ℂ => z • v) := by fun_prop
    simpa using (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℂ)))
  have hc : Tendsto (fun z : ℂ => C * (‖z‖ * ‖v‖^(m+1))) (𝓝[≠] 0) (𝓝 0) := by
    have hcont : Continuous (fun z : ℂ => C * (‖z‖ * ‖v‖^(m+1))) := by fun_prop
    simpa using (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℂ)))
  apply norm_le_zero_iff.mp
  apply ge_of_tendsto hc
  filter_upwards [hm.eventually hC,self_mem_nhdsWithin] with z hz hne
  have hn : 0 < ‖z‖^m := pow_pos (norm_pos_iff.mpr hne) _
  apply le_of_mul_le_mul_left _ hn
  rw [T.map_smul_univ (fun _ => z) (fun _ => v)] at hz
  rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)] at hz
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin,norm_smul,
    norm_pow,mul_pow] at hz
  refine hz.trans_eq ?_
  rw [pow_succ]
  ring

private lemma head (f : Domain d → ℂ) (ha : AnalyticAt ℂ f 0) (m : ℕ)
    (h : f =O[𝓝 0] fun t => ‖t‖^m) :
    ∃ T : ContinuousMultilinearMap ℂ (fun _ : Fin m => Domain d) ℂ,
      (fun t => f t - T (fun _ => t)) =O[𝓝 0] (fun t => ‖t‖^(m+1)) := by
  obtain ⟨p,hp⟩ := ha
  have he (k : ℕ) (hk : f =O[𝓝 0] fun t => ‖t‖^k) :
      ∀ t, p.partialSum k t = 0 := by
    induction k with
    | zero => simp [FormalMultilinearSeries.partialSum]
    | succ k ih =>
      have hi := ih (hk.trans (power_step _))
      have ho : (fun t => f t - p k (fun _ => t)) =O[𝓝 0] fun t => ‖t‖^(k+1) := by
        have hsum (t) : p.partialSum (k+1) t = p.partialSum k t + p k (fun _ => t) :=
          Finset.sum_range_succ _ k
        simpa only [zero_add,hsum,hi] using hp.isBigO_sub_partialSum_pow (k+1)
      have hz : (fun t => p k (fun _ => t)) =O[𝓝 0] fun t => ‖t‖^(k+1) := by
        simpa only [sub_sub_cancel] using hk.sub ho
      intro t
      rw [FormalMultilinearSeries.partialSum,Finset.sum_range_succ]
      exact (congrArg₂ (· + ·) (hi t) (diagonal_zero _ hz t)).trans (zero_add _)
  refine ⟨p m,?_⟩
  have hsum (t) : p.partialSum (m+1) t = p.partialSum m t + p m (fun _ => t) :=
    Finset.sum_range_succ _ m
  simpa only [zero_add,hsum,he m h] using hp.isBigO_sub_partialSum_pow (m+1)

/-- Fix a high degree n. Starting with any polynomial of degree n,
preserve its value at p and kill its jets at every point of the fiber. -/
theorem kill_jets (H : Fiber B d E) [Finite B] :
    ∃ N : ℕ, ∀ n > N, ∀ P : E → ℂ, Form E n P →
      ∃ Q : E → ℂ, Form E n Q ∧ Q H.p = P H.p ∧
        ∀ b, (Q ∘ H.w b) =O[𝓝 0] (fun t => ‖t‖^(n+1)) := by
  obtain ⟨N,hN⟩ := H.uniform_bound
  refine ⟨N,?_⟩
  intro n hn P hP
  have aux (m : ℕ) (hm : m ≤ n+1) :
      ∃ Q : E → ℂ, Form E n Q ∧ Q H.p = P H.p ∧
        ∀ b, (Q ∘ H.w b) =O[𝓝 0] (fun t => ‖t‖^m) := by
    induction m with
    | zero =>
      refine ⟨P,hP,rfl,fun b => ?_⟩
      have hc : ContinuousAt (P ∘ H.w b) 0 :=
        ((hP.analyticAt _).comp (H.analytic b)).continuousAt
      apply IsBigO.of_bound (‖P (H.w b 0)‖ + 1)
      filter_upwards [hc.norm (gt_mem_nhds (lt_add_one _))] with t ht
      simpa only [pow_zero,norm_one,mul_one] using le_of_lt ht
    | succ m ih =>
      obtain ⟨Q,hQ,hq,hb⟩ := ih (by omega)
      have hlead (b : B) := head (Q ∘ H.w b)
        ((hQ.analyticAt _).comp (H.analytic b)) m (hb b)
      choose T hT using hlead
      obtain ⟨v,hv⟩ := encode (n-m) m T
      have hn' : n-m+m = n := by omega
      have hg : H.Good n v := by
        intro k r
        rw [hv]
        split
        · rename_i he
          obtain ⟨hk,hr⟩ := Prod.mk.inj he
          subst k
          subst r
          have hQ' : Form E (n-m+m) Q := by rw [hn']; exact hQ
          exact ⟨Q,hQ',fun ha => by omega,hT⟩
        · exact H.realizes_zero _ _ _
      have hr := hN n v hn.le hg (n-m) m
      rw [hv,ite_eq_left rfl] at hr
      obtain ⟨R,hR,hr,hc⟩ := hr
      rw [hn'] at hR hr
      refine ⟨_,hQ.sub hR,by rw [hr hn,sub_zero,hq],fun b => ?_⟩
      apply ((hT b).sub (hc b)).congr_left
      intro t
      simp only [Function.comp_apply]
      ring
  exact aux (n+1) le_rfl

end Fiber
end ComplexFiberBundle.Geometry.FlatBundles.LinearSlice.Chow
end

noncomputable section
open Filter Set Asymptotics
open scoped Topology Manifold ContDiff
namespace ComplexFiberBundle.Geometry.FlatBundles.LinearSlice.Chow

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {X : Type*} [TopologicalSpace X] [ChartedSpace (Domain d) X]

/-- Local inverse coordinates on the transverse fiber. -/
private lemma straighten (w : Domain d → E) (z : Domain d)
    (U : E →L[ℂ] ℂ) (L : Fin d → (E →L[ℂ] ℂ))
    (hw : AnalyticAt ℂ w z)
    (hu : ∀ᶠ s in 𝓝 z, U (w s) = 1)
    (hz : (fun i => L i (w z)) = 0)
    (hd : Function.Bijective (fderiv ℂ (fun s i => L i (w s)) z)) :
    ∃ a : Domain d → E, AnalyticAt ℂ a 0 ∧
      (∀ᶠ t in 𝓝 0, U (a t) = 1) ∧
      (∀ᶠ t in 𝓝 0, ∀ i, L i (a t) = t i) ∧
      ∀ (Q : E → ℂ) (n : ℕ), (Q ∘ a) =O[𝓝 0] (fun t => ‖t‖^n) →
        (Q ∘ w) =O[𝓝 z] (fun t => ‖t-z‖^n) := by
  let f := fun s i => L i (w s)
  have hf : AnalyticAt ℂ f z := ((ContinuousLinearMap.pi L).analyticAt _).comp hw
  let e := (LinearEquiv.ofBijective (fderiv ℂ f z).toLinearMap hd).toContinuousLinearEquiv
  have hj : HasFDerivAt f (e : Domain d →L[ℂ] Domain d) z := hf.differentiableAt.hasFDerivAt
  have hc : ContDiffAt ℂ ω f z := hf.contDiffAt
  have hn : (ω : WithTop ℕ∞) ≠ 0 := by simp
  let g := hc.localInverse hj hn
  have hg : AnalyticAt ℂ g (f z) := (hc.to_localInverse hj hn).analyticAt
  have hi : ∀ᶠ s in 𝓝 z, g (f s) = s := (hc.hasStrictFDerivAt hj hn).eventually_left_inverse
  have hi' : ∀ᶠ s in 𝓝 (f z), f (g s) = s := (hc.hasStrictFDerivAt hj hn).eventually_right_inverse
  have hf0 : f z = 0 := hz
  have hg0 : g 0 = z := hf0 ▸ hi.self_of_nhds
  rw [hf0] at hg hi'
  have hu' : Tendsto g (𝓝 0) (𝓝 z) := by simpa only [hg0] using hg.continuousAt.tendsto
  refine ⟨w ∘ g,AnalyticAt.comp (show AnalyticAt ℂ w (g 0) from hg0.symm ▸ hw) hg,
    hu'.eventually hu,?_,?_⟩
  · filter_upwards [hi'] with t ht
    exact fun i => congrFun ht i
  intro Q n hb
  have ht : Tendsto f (𝓝 z) (𝓝 0) := hf0 ▸ hf.continuousAt.tendsto
  have hp : (fun s => ‖f s‖) =O[𝓝 z] fun s => ‖s-z‖ := by
    simpa only [hf0,sub_zero] using hf.differentiableAt.isBigO_sub.norm_left.norm_right
  apply ((hb.comp_tendsto ht).trans (hp.pow n)).congr' _ (EventuallyEq.refl _ _)
  filter_upwards [hi] with s hs
  simp only [Function.comp_apply,hs]

/-- The model of smooth projective manifolds used below is a system
of homogeneous coordinates, taken up to simultaneous rescaling. -/
structure ProjectiveImmersion (q : X → E) : Prop where
  nonzero : ∀ x, q x ≠ 0
  analytic : ∀ x, ∀ U : E →L[ℂ] ℂ, U (q x) ≠ 0 →
    AnalyticAt ℂ (normalizedChartLift (Domain d) q U x) (chartAt (Domain d) x x)
  immersion : ∀ x, ∀ U : E →L[ℂ] ℂ, U (q x) ≠ 0 →
    Function.Injective (fderiv ℂ (normalizedChartLift (Domain d) q U x) (chartAt (Domain d) x x))

lemma ProjectiveImmersion.nonzero_near {q : X → E} (hq : ProjectiveImmersion (d := d) q)
    {U : E →L[ℂ] ℂ} {x : X} (hu : U (q x) ≠ 0) :
    ∀ᶠ y in 𝓝 x, U (q y) ≠ 0 := by
  let c := chartAt (Domain d) x
  let w := normalizedChartLift (Domain d) q U x
  have hx : x ∈ c.source := mem_chart_source _ _
  have hc : ContinuousAt (fun y => U (w (c y))) x :=
    U.continuous.continuousAt.comp ((hq.analytic x U hu).continuousAt.comp (c.continuousAt hx))
  have hm : U (w (c x)) ≠ 0 := by
    simp only [w,normalizedChartLift,Function.comp_apply,show chartAt (Domain d) x = c from rfl,
      c.left_inv hx,map_smul,smul_eq_mul,inv_mul_cancel₀ hu,one_ne_zero,ne_eq,not_false_eq_true]
  filter_upwards [hc (isOpen_ne.mem_nhds hm),c.open_source.mem_nhds hx] with y hy hy'
  intro hz
  apply hy
  change U ((U (q (c.symm (c y))))⁻¹ • q (c.symm (c y))) = 0
  rw [c.left_inv hy',hz,inv_zero,zero_smul,map_zero]

private lemma chart_unit {q : X → E} (hq : ProjectiveImmersion (d := d) q)
    {x : X} {U : E →L[ℂ] ℂ} (hu : U (q x) ≠ 0) :
    ∀ᶠ t in 𝓝 (chartAt (Domain d) x x),
      U (normalizedChartLift (Domain d) q U x t) = 1 := by
  let c := chartAt (Domain d) x
  have hx : x ∈ c.source := mem_chart_source _ _
  have hc : Tendsto c.symm (𝓝 (c x)) (𝓝 x) := by
    simpa only [c.left_inv hx] using (c.symm.continuousAt (c.map_source hx)).tendsto
  filter_upwards [hc.eventually (hq.nonzero_near hu)] with t ht
  exact (map_smul U _ _).trans (inv_mul_cancel₀ ht)

abbrev Hilbert (d : ℕ) := EuclideanSpace ℂ (Fin d)
def std (d : ℕ) : Hilbert d ≃L[ℂ] Domain d := PiLp.continuousLinearEquiv 2 ℂ _

/-- A transverse system of d+1 linear forms through p. -/
structure Projection (q : X → E) (p : E) (d : ℕ) [ChartedSpace (Domain d) X] where
  L : Fin d → (E →L[ℂ] ℂ)
  U : E →L[ℂ] ℂ
  Lp : ∀ i, L i p = 0
  Up : U p = 0
  finite : {x | ∀ i, L i (q x) = 0}.Finite
  regular : ∀ x, (∀ i, L i (q x) = 0) →
    U (q x) ≠ 0 ∧
    Function.Bijective (fderiv ℂ (fun t i => L i (normalizedChartLift (Domain d) q U x t))
      (chartAt (Domain d) x x))

variable [CompactSpace X] [IsManifold 𝓘(ℂ,Domain d) 1 X]

omit [CompactSpace X] in
private lemma toManifold {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {x : X} {f : X → F}
    (h : DifferentiableAt ℂ (f ∘ (chartAt (Domain d) x).symm) (chartAt (Domain d) x x)) :
    MDifferentiableAt 𝓘(ℂ,Domain d) 𝓘(ℂ,F) f x := by
  let c := chartAt (Domain d) x
  have hx : x ∈ c.source := mem_chart_source _ _
  have hc : MDifferentiableAt 𝓘(ℂ,Domain d) 𝓘(ℂ,Domain d) c x :=
    mdifferentiableAt_atlas (chart_mem_atlas _ _) hx
  apply ((mdifferentiableAt_iff_differentiableAt.mpr h).comp x hc).congr_of_eventuallyEq
  filter_upwards [c.open_source.mem_nhds hx] with y hy
  exact congrArg f (c.left_inv hy).symm

omit [CompactSpace X] in
private lemma fromManifold {x : X} {f : X → Domain d}
    (h : DifferentiableAt ℂ (f ∘ (chartAt (Domain d) x).symm) (chartAt (Domain d) x x))
    (hb : Function.Bijective (mfderiv 𝓘(ℂ,Domain d) 𝓘(ℂ,Domain d) f x)) :
    Function.Bijective (fderiv ℂ (f ∘ (chartAt (Domain d) x).symm) (chartAt (Domain d) x x)) := by
  rw [(toManifold h).mfderiv,show Set.range (𝓘(ℂ,Domain d)) = Set.univ from Set.range_id,fderivWithin_univ] at hb
  exact hb

theorem projection_exists {q : X → E} (hq : ProjectiveImmersion (d := d) q)
    {p : E} (hp : p ≠ 0) (hext : ∀ x, ¬ ∃ c : ℂ, q x = c • p)
    {N : ℕ} (e : E ≃L[ℂ] Domain (N+1)) : Nonempty (Projection q p d) := by
  let r := e ∘ q
  have hne : e p ≠ 0 := fun he => hp (e.injective (he.trans (map_zero _).symm))
  have hr (x : X) (U : Domain (N+1) →L[ℂ] ℂ) (hu : U (r x) ≠ 0) :
      MDifferentiableAt 𝓘(ℂ,Domain d) 𝓘(ℂ,Domain (N+1)) (affineLift r U) x := by
    apply toManifold
    have hw := hq.analytic x (U.comp e.toContinuousLinearMap) hu
    apply DifferentiableAt.congr_of_eventuallyEq ((e.differentiableAt).comp _ hw.differentiableAt)
    filter_upwards with t
    simp only [Function.comp_apply,affineLift,r,normalizedChartLift,map_smul,
      ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe]
  have hx' (x : X) : ¬ ∃ c : ℂ, r x = c • e p := by
    rintro ⟨c,hc⟩
    exact hext x ⟨c,e.injective (hc.trans (map_smul _ _ _).symm)⟩
  obtain ⟨L,U,hL,hU,hfin,_,ht⟩ := exists_projection_through_exterior_point r hr (e p) hne hx'
  let g := fun i => (L i).comp e.toContinuousLinearMap
  let u := U.comp e.toContinuousLinearMap
  refine ⟨⟨g,u,hL,hU,hfin,?_⟩⟩
  intro x hx
  obtain ⟨hu,hb⟩ := ht x hx
  refine ⟨hu,?_⟩
  let f : X → Domain d := fun y i => L i (r y) / U (r y)
  let w := normalizedChartLift (Domain d) q u x
  have he : (fun t i => g i (w t)) = f ∘ (chartAt (Domain d) x).symm := by
    funext t i
    simp only [w,normalizedChartLift,Function.comp_apply,map_smul,smul_eq_mul,f,g,u,r,
      ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,div_eq_mul_inv,mul_comm]
  change Function.Bijective (fderiv ℂ (fun t i => g i (w t)) _)
  rw [he]
  apply fromManifold _ hb
  rw [← he]
  exact (ContinuousLinearMap.pi g).differentiableAt.comp _ (hq.analytic x u hu).differentiableAt

omit [IsManifold 𝓘(ℂ,Domain d) 1 X] in
/-- Polynomial separation for a compact, projectively immersed
complex manifold. No connectedness or algebraic presentation is used. -/
theorem separate_of_projection [CompleteSpace E] {q : X → E}
    (hq : ProjectiveImmersion (d := d) q) {p : E} (hp : p ≠ 0)
    (T : Projection q p d) :
    ∃ (n : ℕ) (Q : E → ℂ), Form E n Q ∧ Q p ≠ 0 ∧ ∀ x, Q (q x) = 0 := by
  classical
  let B : Set X := {x | ∀ i, T.L i (q x) = 0}
  have hB : B.Finite := T.finite
  let _ : Finite ↥B := hB
  let z := fun x : X => chartAt (Domain d) x x
  let w := fun x => normalizedChartLift (Domain d) q T.U x
  have hs (x : ↥B) :=
    straighten (w x.val) (z x.val) T.U T.L
      (hq.analytic x.val _ (T.regular x.val x.property).1)
      (chart_unit hq (T.regular x.val x.property).1)
      (by
        funext i
        simp only [w,z,normalizedChartLift,Function.comp_apply,
          (chartAt (Domain d) x.val).left_inv (mem_chart_source _ _),map_smul,x.property i,
          smul_zero,Pi.zero_apply])
      (T.regular x.val x.property).2
  choose a ha hu hl hb using hs
  let H : Fiber ↥B d E := ⟨a,p,T.U,T.L,T.Up,T.Lp,ha,hu,hl⟩
  obtain ⟨N,hN⟩ := H.kill_jets
  let n := N+1
  let V := innerSL ℂ p
  have hV : V p ≠ 0 := inner_self_ne_zero.mpr hp
  have hP : Form E n (fun v => (V v) ^ n) := by
    simpa only [one_mul] using (Form.linear V).pow n
  obtain ⟨Q,hQ,hpQ,hj⟩ := hN n (Nat.lt_succ_self _) _ hP
  refine ⟨n,Q,hQ,hpQ.trans_ne (pow_ne_zero _ hV),?_⟩
  let L := ContinuousLinearMap.pi T.L
  let G := (std d).symm.toContinuousLinearMap.comp L
  have hG (x : X) (hx : G (q x) = 0) : x ∈ B := by
    have hl' : L (q x) = 0 := (std d).symm.injective (hx.trans (map_zero _).symm)
    exact fun i => congrFun hl' i
  let A : X → E →L[ℂ] ℂ := fun x => if G (q x) = 0 then T.U else innerSL ℂ (q x)
  have hA (x : X) : A x (q x) ≠ 0 := by
    unfold A
    split
    · rename_i hx
      exact (T.regular x (hG x hx)).1
    · exact inner_self_ne_zero.mpr (hq.nonzero x)
  apply vanishing_of_transverse_jets (std d).toLinearEquiv q G A Q n hQ.scale
    (fun x => (hQ.analyticAt x).differentiableAt)
  · exact fun x => hq.nonzero_near (hA x)
  · intro x
    exact ⟨(hq.analytic x _ (hA x)).eventually_analyticAt.mono (fun _ h => h.differentiableAt),
      hq.immersion x _ (hA x)⟩
  · intro x hx
    have hreg := T.regular x (hG x hx)
    have hw := (hq.analytic x _ hreg.1).differentiableAt
    have ht : Function.Injective (fderiv ℂ (L ∘ w x) (z x)) := hreg.2.1
    rw [show A x = T.U from ite_eq_left hx]
    change Function.Injective (fderiv ℂ ((std d).symm.toContinuousLinearMap ∘ (L ∘ w x)) (z x))
    rw [fderiv_comp _ (ContinuousLinearMap.differentiableAt _)
      (L.differentiableAt.comp _ hw),ContinuousLinearMap.fderiv]
    exact (std d).symm.injective.comp ht
  · intro x hx
    rw [show A x = T.U from ite_eq_left hx]
    exact hb ⟨x,hG x hx⟩ Q _ (hj _)

theorem separate [FiniteDimensional ℂ E] {q : X → E}
    (hq : ProjectiveImmersion (d := d) q) {p : E} (hp : p ≠ 0)
    (hext : ∀ x, ¬ ∃ c : ℂ, q x = c • p) :
    ∃ (n : ℕ) (Q : E → ℂ), Form E n Q ∧ Q p ≠ 0 ∧ ∀ x, Q (q x) = 0 := by
  have hn : Nontrivial E := ⟨p,0,hp⟩
  obtain ⟨n,h⟩ := Nat.exists_eq_succ_of_ne_zero (Module.finrank_pos (R := ℂ) (M := E)).ne'
  let e : E ≃L[ℂ] Domain (n+1) := ContinuousLinearEquiv.ofFinrankEq (by simpa [Domain] using h)
  obtain ⟨T⟩ := projection_exists hq hp hext e
  exact separate_of_projection hq hp T

end ComplexFiberBundle.Geometry.FlatBundles.LinearSlice.Chow
end

noncomputable section
open Filter Set
open scoped Topology Manifold
namespace ComplexFiberBundle.Geometry.FlatBundles.LinearSlice.Chow

abbrev V (I : Type*) := EuclideanSpace ℂ I

variable {I J : Type*} [Fintype I] [Fintype J]

/-- Translate homogeneous forms into actual homogeneous multivariate polynomials. -/
theorem Form.polynomial {n : ℕ} {Q : V I → ℂ} (h : Form (V I) n Q) :
    ∃ P : MvPolynomial I ℂ, P.IsHomogeneous n ∧
      ∀ u : V I, MvPolynomial.eval u.ofLp P = Q u := by
  classical
  induction h with
  | zero n => exact ⟨0,MvPolynomial.isHomogeneous_zero _ _ _,fun u => map_zero _⟩
  | const a => exact ⟨_,MvPolynomial.isHomogeneous_C I a,fun _ => MvPolynomial.eval_C _⟩
  | linear L =>
    let e := PiLp.continuousLinearEquiv 2 ℂ (fun _ : I => ℂ)
    let b : I → V I := fun i => e.symm (fun j => if i = j then 1 else 0)
    let f : I → MvPolynomial I ℂ := fun i => MvPolynomial.X i * MvPolynomial.C (L (b i))
    refine ⟨∑ i, f i, MvPolynomial.IsHomogeneous.sum _ _ _ ?_,?_⟩
    · intro i _
      exact (MvPolynomial.isHomogeneous_X ℂ i).mul (MvPolynomial.isHomogeneous_C _ _)
    intro u
    have he : u = ∑ i, u i • b i := by
      have hv := congrArg e.symm (pi_eq_sum_univ (e u))
      simp only [map_sum,map_smul,ContinuousLinearEquiv.symm_apply_apply] at hv
      exact hv
    simp only [f,map_sum,map_mul,MvPolynomial.eval_X,MvPolynomial.eval_C]
    simpa only [map_sum,map_smul,smul_eq_mul] using (congrArg L he).symm
  | add _ _ ih jh =>
    obtain ⟨P,hP,hp⟩ := ih
    obtain ⟨R,hR,hr⟩ := jh
    exact ⟨_,hP.add hR,fun u => by simp only [map_add,hp,hr]⟩
  | mul _ _ ih jh =>
    obtain ⟨P,hP,hp⟩ := ih
    obtain ⟨R,hR,hr⟩ := jh
    exact ⟨_,hP.mul hR,fun u => by simp only [map_mul,hp,hr]⟩

def segre (u : V I) (v : V J) : V (I × J) :=
  WithLp.toLp 2 (fun a => u a.1 * v a.2)

omit [Fintype I] [Fintype J] in
private lemma segre_smul (u : V I) (v : V J) (a b : ℂ) :
    segre (a • u) (b • v) = (a*b) • segre u v := by
  apply PiLp.ext
  intro k
  change a * u k.1 * (b * v k.2) = a*b * (u k.1 * v k.2)
  ring

private lemma exists_nonzero {u : V I} (h : u ≠ 0) : ∃ i, u i ≠ 0 := by
  by_contra! hh
  exact h (PiLp.ext hh)

lemma segre_nonzero {u : V I} {v : V J} (hu : u ≠ 0) (hv : v ≠ 0) :
    segre u v ≠ 0 := by
  obtain ⟨i,hi⟩ := exists_nonzero hu
  obtain ⟨j,hj⟩ := exists_nonzero hv
  exact fun h => mul_ne_zero hi hj (congrArg (fun w : V (I × J) => w (i,j)) h)

private lemma segre_analytic {D : Type*} [NormedAddCommGroup D] [NormedSpace ℂ D]
    {u : D → V I} {v : D → V J} {x : D} (hu : AnalyticAt ℂ u x) (hv : AnalyticAt ℂ v x) :
    AnalyticAt ℂ (fun t => segre (u t) (v t)) x := by
  let e := PiLp.continuousLinearEquiv 2 ℂ (fun _ : I × J => ℂ)
  have he : AnalyticAt ℂ (fun t (k : I × J) => (u t) k.1 * (v t) k.2) x := by
    apply AnalyticAt.pi (Fm := fun _ : I × J => ℂ) (f := fun k t => (u t) k.1 * (v t) k.2)
    intro k
    exact (((EuclideanSpace.proj k.1 : V I →L[ℂ] ℂ).analyticAt _).comp hu).mul
      (((EuclideanSpace.proj k.2 : V J →L[ℂ] ℂ).analyticAt _).comp hv)
  exact (e.symm.toContinuousLinearMap.analyticAt _).comp he

def column (j : J) : V (I × J) →L[ℂ] V I :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : I => ℂ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (fun i => EuclideanSpace.proj (i,j)))

def row (i : I) : V (I × J) →L[ℂ] V J :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : J => ℂ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (fun j => EuclideanSpace.proj (i,j)))

omit [Fintype I] [Fintype J] in
lemma column_segre (j : J) (u : V I) (v : V J) : column j (segre u v) = v j • u :=
  PiLp.ext (fun i => mul_comm (u i) (v j))

omit [Fintype I] [Fintype J] in
lemma row_segre (i : I) (u : V I) (v : V J) : row i (segre u v) = u i • v := rfl

variable {d m : ℕ} {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace (Domain d) X] [ChartedSpace (Domain m) Y]
    {u : X → V I} {v : Y → V J} {ψ : X → Y}

/-- Smooth projective coordinates. We only need the embedding on
complex points. Algebraicity of its image follows from separation. -/
structure ProjectiveEmbedding (d : ℕ) {X : Type*} [TopologicalSpace X]
    [ChartedSpace (Domain d) X] (u : X → V I) : Prop extends
    ProjectiveImmersion (d := d) u where
  separates : ∀ x x' (a : ℂ), u x = a • u x' → x = x'

def Holomorphic (d m : ℕ) {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace (Domain d) X] [ChartedSpace (Domain m) Y] (ψ : X → Y) : Prop :=
  Continuous ψ ∧ ∀ x,
    AnalyticAt ℂ ((chartAt (Domain m) (ψ x)) ∘ ψ ∘ (chartAt (Domain d) x).symm)
      (chartAt (Domain d) x x)

lemma segre_separates (hu : ProjectiveEmbedding d u) (hv : ProjectiveEmbedding m v)
    {x x' : X} {y y' : Y} {a : ℂ}
    (h : segre (u x) (v y) = a • segre (u x') (v y')) : x = x' ∧ y = y' := by
  obtain ⟨i,hi⟩ := exists_nonzero (hu.nonzero x)
  obtain ⟨j,hj⟩ := exists_nonzero (hv.nonzero y)
  constructor
  · have he := congrArg (column j) h
    rw [map_smul,column_segre,column_segre] at he
    apply hu.separates x x' ((v y j)⁻¹ * (a * v y' j))
    rw [mul_smul,mul_smul,← he,inv_smul_smul₀ hj]
  · have he := congrArg (row i) h
    rw [map_smul,row_segre,row_segre] at he
    apply hv.separates y y' ((u x i)⁻¹ * (a * u x' i))
    rw [mul_smul,mul_smul,← he,inv_smul_smul₀ hi]

def graphLift (u : X → V I) (v : Y → V J) (ψ : X → Y) (x : X) :=
  segre (u x) (v (ψ x))

private lemma normalized_scaled {A : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
    (U : A →L[ℂ] ℂ) {a : ℂ} (ha : a ≠ 0) (w : A) :
    (U (a • w))⁻¹ • (a • w) = (U w)⁻¹ • w := by
  rw [map_smul,smul_eq_mul,mul_inv_rev,← mul_smul,mul_assoc,inv_mul_cancel₀ ha,mul_one]

private lemma graph_analytic (hu : ProjectiveImmersion (d := d) u)
    (hv : ProjectiveImmersion (d := m) v) (hψ : Holomorphic d m ψ)
    (x : X) (W : V (I × J) →L[ℂ] ℂ) (hW : W (graphLift u v ψ x) ≠ 0) :
    AnalyticAt ℂ (normalizedChartLift (Domain d) (graphLift u v ψ) W x) (chartAt (Domain d) x x) := by
  let c := chartAt (Domain d) x
  let e := chartAt (Domain m) (ψ x)
  let z := c x
  have hx : x ∈ c.source := mem_chart_source _ _
  have hy : ψ x ∈ e.source := mem_chart_source _ _
  let U := innerSL ℂ (u x)
  let V' := innerSL ℂ (v (ψ x))
  have hu0 : U (u x) ≠ 0 := inner_self_ne_zero.mpr (hu.nonzero x)
  have hv0 : V' (v (ψ x)) ≠ 0 := inner_self_ne_zero.mpr (hv.nonzero _)
  have hc : Tendsto c.symm (𝓝 z) (𝓝 x) := by
    simpa only [c.left_inv hx] using (c.symm.continuousAt (c.map_source hx)).tendsto
  have he : Tendsto (ψ ∘ c.symm) (𝓝 z) (𝓝 (ψ x)) := hψ.1.continuousAt.tendsto.comp hc
  let α := normalizedChartLift (Domain d) u U x
  let β := fun t => (V' (v (ψ (c.symm t))))⁻¹ • v (ψ (c.symm t))
  have hβ : AnalyticAt ℂ β z := by
    have hve : AnalyticAt ℂ (normalizedChartLift (Domain m) v V' (ψ x))
        ((e ∘ ψ ∘ c.symm) z) := by
      simp only [Function.comp_apply,z,c.left_inv hx]
      exact hv.analytic _ _ hv0
    apply (hve.comp (hψ.2 x)).congr
    filter_upwards [he (e.open_source.mem_nhds hy)] with t ht
    change (V' (v (e.symm (e (ψ (c.symm t))))))⁻¹ • v (e.symm (e (ψ (c.symm t)))) = β t
    change ψ (c.symm t) ∈ e.source at ht
    rw [e.left_inv ht]
  let f := fun t => segre (α t) (β t)
  have hf : AnalyticAt ℂ f z := segre_analytic (hu.analytic x U hu0) hβ
  let s := fun y => (U (u y))⁻¹ * (V' (v (ψ y)))⁻¹
  have hs (t) : f t = s (c.symm t) • graphLift u v ψ (c.symm t) := segre_smul _ _ _ _
  have hs0 : W (f z) ≠ 0 := by
    rw [hs,show z = c x from rfl,c.left_inv hx,map_smul,smul_eq_mul]
    exact mul_ne_zero (mul_ne_zero (inv_ne_zero hu0) (inv_ne_zero hv0)) hW
  apply (((W.analyticAt _).comp hf).inv hs0 |>.smul hf).congr
  filter_upwards [hc.eventually (hu.nonzero_near hu0),he.eventually (hv.nonzero_near hv0)]
    with t ht ht'
  change (W (f t))⁻¹ • f t = _
  rw [hs]
  exact normalized_scaled W (mul_ne_zero (inv_ne_zero ht) (inv_ne_zero ht')) _

lemma graphImmersion (hu : ProjectiveImmersion (d := d) u)
    (hv : ProjectiveImmersion (d := m) v) (hψ : Holomorphic d m ψ) :
    ProjectiveImmersion (d := d) (graphLift u v ψ) := by
  refine ⟨fun x => segre_nonzero (hu.nonzero x) (hv.nonzero (ψ x)),graph_analytic hu hv hψ,?_⟩
  intro x W hW
  let c := chartAt (Domain d) x
  let z := c x
  have hx : x ∈ c.source := mem_chart_source _ _
  let U := innerSL ℂ (u x)
  have hu0 : U (u x) ≠ 0 := inner_self_ne_zero.mpr (hu.nonzero x)
  obtain ⟨j,hj⟩ := exists_nonzero (hv.nonzero (ψ x))
  let R : V (I × J) →L[ℂ] V I := column j
  let f := normalizedChartLift (Domain d) (graphLift u v ψ) W x
  let g := fun s => (U (R s))⁻¹ • R s
  let a := fun y => (W (graphLift u v ψ y))⁻¹ * v (ψ y) j
  have hr (t) : R (f t) = a (c.symm t) • u (c.symm t) := by
    change column j ((W (graphLift u v ψ (c.symm t)))⁻¹ • graphLift u v ψ (c.symm t)) = _
    rw [map_smul,graphLift,column_segre,← mul_smul]
    rfl
  have ha : U (R (f z)) ≠ 0 := by
    rw [hr,show z = c x from rfl,c.left_inv hx,map_smul,smul_eq_mul]
    exact mul_ne_zero (mul_ne_zero (inv_ne_zero hW) hj) hu0
  have hf : AnalyticAt ℂ f z := graph_analytic hu hv hψ x W hW
  have hg : AnalyticAt ℂ g (f z) :=
    (((U.comp R).analyticAt _).inv ha).smul (R.analyticAt _)
  have hc : ContinuousAt (fun t => U (R (f t))) z :=
    (U.comp R).continuous.continuousAt.comp hf.continuousAt
  have he : (g ∘ f) =ᶠ[𝓝 z] normalizedChartLift (Domain d) u U x := by
    filter_upwards [hc (isOpen_ne.mem_nhds ha)] with t ht
    have ht' : a (c.symm t) ≠ 0 := by
      intro hz
      apply ht
      change U (R (f t)) = 0
      rw [hr,hz,zero_smul,map_zero]
    change (U (R (f t)))⁻¹ • R (f t) = _
    rw [hr]
    exact normalized_scaled U ht' _
  have hi := hu.immersion x U hu0
  change Function.Injective (fderiv ℂ (normalizedChartLift (Domain d) u U x) z) at hi
  rw [← he.fderiv_eq,fderiv_comp _ hg.differentiableAt hf.differentiableAt] at hi
  exact fun a b h => hi (congrArg (fderiv ℂ g (f z)) h)

/-- In homogeneous coordinates these are the common zero loci of
homogeneous equations in the Segre coordinates. An equation of degree
n in these coordinates is bihomogeneous of degree (n,n). -/
def ProjectiveProductClosed (u : X → V I) (v : Y → V J) (S : Set (X × Y)) : Prop :=
  ∃ equations : Set (MvPolynomial (I × J) ℂ),
    (∀ f ∈ equations, ∃ n, f.IsHomogeneous n) ∧
    ∀ a, a ∈ S ↔ ∀ f ∈ equations,
      MvPolynomial.eval (fun ij => u a.1 ij.1 * v a.2 ij.2) f = 0

/-- Projective case of the graph argument for Proposition 5.23(ii).
No assumption of algebraicity of the holomorphic map is used. Compactness
of the target is not needed. Both projective coordinate systems are
arbitrary and need not be globally continuous representatives. -/
theorem projectiveHolomorphicGraphClosed
    [CompactSpace X] [IsManifold 𝓘(ℂ,Domain d) 1 X]
    (hu : ProjectiveEmbedding d u) (hv : ProjectiveEmbedding m v)
    (hψ : Holomorphic d m ψ) :
    ProjectiveProductClosed u v {a : X × Y | ψ a.1 = a.2} := by
  let q := graphLift u v ψ
  have hq := graphImmersion hu.toProjectiveImmersion hv.toProjectiveImmersion hψ
  let S := {P : MvPolynomial (I × J) ℂ | (∃ n, P.IsHomogeneous n) ∧
    ∀ x, MvPolynomial.eval (q x).ofLp P = 0}
  refine ⟨S,fun _ h => h.1,?_⟩
  rintro ⟨x,y⟩
  constructor
  · intro he P hP
    change ψ x = y at he
    subst y
    exact hP.2 x
  · intro he
    change ψ x = y
    by_contra hn
    let p := segre (u x) (v y)
    have hp : p ≠ 0 := segre_nonzero (hu.nonzero x) (hv.nonzero y)
    have hext : ∀ a, ¬ ∃ c : ℂ, q a = c • p := by
      rintro a ⟨c,hc⟩
      have hh := segre_separates hu hv (x := a) (x' := x) (y := ψ a) (y' := y) hc
      exact hn ((congrArg ψ hh.1).symm.trans hh.2)
    obtain ⟨n,Q,hQ,hpQ,hx⟩ := separate hq hp hext
    obtain ⟨P,hP,hPQ⟩ := hQ.polynomial
    have hPS : P ∈ S := ⟨⟨n,hP⟩,fun a => (hPQ _).trans (hx a)⟩
    exact hpQ ((hPQ p).symm.trans (he P hPS))

end ComplexFiberBundle.Geometry.FlatBundles.LinearSlice.Chow
end
