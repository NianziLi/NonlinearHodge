import NonlinearBKNMorphism.Analysis.ChernLu.NormalLinear
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Tactic.Linarith

open Filter Set Metric
open scoped Topology ContDiff NNReal

/-!
# Parallel frames along a smooth curve in a Hermitian chart

A homogeneous linear equation can be solved on a compact interval from
an arbitrary time, using a time step independent of the initial vector.
This permits propagation of a frame from the final endpoint. The Chern
equation preserves the full Hermitian Gram matrix.
-/

noncomputable section
namespace NonlinearBKNMorphism.Schwarz

section Linear

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {A : ℝ → V →L[ℝ] V} {a m b : ℝ}

private def Solvable (A : ℝ → V →L[ℝ] V) (a b : ℝ) : Prop :=
  ∀ t₀ ∈ Icc a b, ∀ u : V, ∃ p : ℝ → V, p t₀ = u ∧
    ∀ t ∈ Icc a b, HasDerivWithinAt p (A t (p t)) (Icc a b) t

private theorem short_linear [CompleteSpace V] {C : ℝ} (hc : 0 < C)
    (hA : ContinuousOn A (Icc a b)) (hC : ∀ t ∈ Icc a b, ‖A t‖ ≤ C)
    (h : b - a ≤ 1 / (2 * C)) : Solvable A a b := by
  intro t₀ ht₀ u
  let K : ℝ≥0 := ⟨C,hc.le⟩
  let R : ℝ≥0 := ‖u‖₊ + 1
  have hPL : IsPicardLindelof (fun t v => A t v) (⟨t₀, ht₀⟩ : Icc a b)
      u R 0 (2 * K * R) K := by
    constructor
    · intro t ht
      exact ((A t).lipschitzWith.weaken (show ‖A t‖₊ ≤ K from hC t ht)).lipschitzOnWith
    · intro v _
      exact hA.clm_apply continuousOn_const
    · intro t ht v hv
      rw [mem_closedBall, dist_eq_norm] at hv
      have hv' : ‖v‖ ≤ 2 * (R : ℝ) := by
        have hu : ‖u‖ ≤ (R : ℝ) := by simp [R]
        linarith [norm_le_norm_sub_add v u]
      simp only [NNReal.coe_mul, NNReal.coe_ofNat]
      calc
        ‖A t v‖ ≤ ‖A t‖ * ‖v‖ := (A t).le_opNorm v
        _ ≤ C * (2 * R) := mul_le_mul (hC t ht) hv' (norm_nonneg v) hc.le
        _ = 2 * (K : ℝ) * R := by change _ = 2 * C * (R : ℝ); ring
    · simp only [NNReal.coe_mul, NNReal.coe_zero, NNReal.coe_ofNat, sub_zero]
      have hm : max (b - t₀) (t₀ - a) ≤ 1 / (2 * C) :=
        max_le (by linarith [ht₀.1]) (by linarith [ht₀.2])
      change 2 * C * (R : ℝ) * max (b - t₀) (t₀ - a) ≤ _
      refine (mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ 2 * C * (R : ℝ))).trans ?_
      field_simp
      exact le_rfl
  exact hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀

private theorem join_linear (ham : a ≤ m) (hmb : m ≤ b)
    (hl : Solvable A a m) (hr : Solvable A m b) : Solvable A a b := by
  intro t₀ ht₀ u
  obtain ⟨p,q,hp,hq,hj,hi⟩ : ∃ p q : ℝ → V,
      (∀ t ∈ Icc a m, HasDerivWithinAt p (A t (p t)) (Icc a m) t) ∧
      (∀ t ∈ Icc m b, HasDerivWithinAt q (A t (q t)) (Icc m b) t) ∧
      p m = q m ∧ (if t₀ ≤ m then p t₀ else q t₀) = u := by
    by_cases h : t₀ ≤ m
    · obtain ⟨p,hp,hp'⟩ := hl t₀ ⟨ht₀.1,h⟩ u
      obtain ⟨q,hq,hq'⟩ := hr m (left_mem_Icc.mpr hmb) (p m)
      exact ⟨p,q,hp',hq',hq.symm,(ite_eq_left h).trans hp⟩
    · obtain ⟨q,hq,hq'⟩ := hr t₀ ⟨(not_le.mp h).le,ht₀.2⟩ u
      obtain ⟨p,hp,hp'⟩ := hl m (right_mem_Icc.mpr ham) (q m)
      exact ⟨p,q,hp',hq',hp,(ite_eq_right h).trans hq⟩
  let f := fun t => if t ≤ m then p t else q t
  have fl : ∀ t ∈ Icc a m, f t = p t := fun _ ht => ite_eq_left ht.2
  have fr : ∀ t ∈ Icc m b, f t = q t := by
    intro t ht
    rcases ht.1.eq_or_lt with rfl | h
    · exact (ite_eq_left le_rfl).trans hj
    · exact ite_eq_right h.not_ge
  have dl (t) (ht : t ∈ Icc a m) : HasDerivWithinAt f (A t (f t)) (Icc a m) t := by
    rw [fl t ht]
    exact (hp t ht).congr_of_mem fl ht
  have dr (t) (ht : t ∈ Icc m b) : HasDerivWithinAt f (A t (f t)) (Icc m b) t := by
    rw [fr t ht]
    exact (hq t ht).congr_of_mem fr ht
  refine ⟨f,hi,fun t ht => ?_⟩
  rcases lt_trichotomy t m with h | rfl | h
  · apply (dl t ⟨ht.1,h.le⟩).mono_of_mem_nhdsWithin
    filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds h)] with x hx hxm
    exact ⟨hx.1,le_of_lt hxm⟩
  · rw [← Icc_union_Icc_eq_Icc ham hmb]
    exact (dl t (right_mem_Icc.mpr ham)).union (dr t (left_mem_Icc.mpr hmb))
  · apply (dr t ⟨h.le,ht.2⟩).mono_of_mem_nhdsWithin
    filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
      (lt_mem_nhds h)] with x hx hxm
    exact ⟨le_of_lt hxm,hx.2⟩

private theorem solvable_linear [CompleteSpace V] (hA : ContinuousOn A (Icc a b)) :
    Solvable A a b := by
  obtain ⟨K,hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hA
  let C := max K 1
  have hc : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hC (t) (ht : t ∈ Icc a b) : ‖A t‖ ≤ C := (hK t ht).trans (le_max_left _ _)
  let δ := 1 / (2 * C)
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt ((b - a) / δ) (by norm_num : (1 : ℝ) < 2)
  have h : b - a ≤ 2 ^ n * δ := ((div_lt_iff₀ hδ).mp hn).le
  clear hK hn
  induction n generalizing a b with
  | zero =>
    rw [pow_zero, one_mul] at h
    exact short_linear hc hA hC h
  | succ n ih =>
    by_cases hab : a ≤ b
    · let m := (a+b)/2
      have ham : a ≤ m := by dsimp [m]; linarith
      have hmb : m ≤ b := by dsimp [m]; linarith
      have l := Icc_subset_Icc_right (b := a) hmb
      have r := Icc_subset_Icc_left (b := b) ham
      rw [pow_succ] at h
      exact join_linear ham hmb
        (ih (hA.mono l) (fun t ht => hC t (l ht)) (by dsimp [m]; linarith))
        (ih (hA.mono r) (fun t ht => hC t (r ht)) (by dsimp [m]; linarith))
    · exact fun _ ht₀ => (hab (ht₀.1.trans ht₀.2)).elim

/-- Smooth solutions through arbitrary initial data. The interval endpoints
also satisfy the two-sided derivative equation. -/
theorem linear_transport [CompleteSpace V] (hA : ∀ t ∈ Icc a b, ContDiffAt ℝ ∞ A t)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Icc a b) (u : V) :
    ∃ p : ℝ → V, p t₀ = u ∧ ∀ t ∈ Icc a b, ContDiffAt ℝ ∞ p t ∧
      HasDerivAt p (A t (p t)) t := by
  have hab := ht₀.1.trans ht₀.2
  have hc (t) (ht : t ∈ Icc a b) : ∀ᶠ s in 𝓝 t, ContinuousAt A s := by
    exact (((hA t ht).of_le (m := 1) (by simp)).eventually (by simp)).mono
      fun _ hs => hs.continuousAt
  obtain ⟨ε,hε,he⟩ := nhds_basis_closedBall.mem_iff.mp (hc a (left_mem_Icc.mpr hab))
  obtain ⟨δ,hδ,hd⟩ := nhds_basis_closedBall.mem_iff.mp (hc b (right_mem_Icc.mpr hab))
  rw [Real.closedBall_eq_Icc] at he hd
  have hext : ContinuousOn A (Icc (a-ε) (b+δ)) := by
    intro t ht
    apply ContinuousAt.continuousWithinAt
    rcases le_total t a with ha | ha
    · exact he ⟨ht.1,by linarith⟩
    rcases le_total t b with hb | hb
    · exact (hA t ⟨ha,hb⟩).continuousAt
    · exact hd ⟨by linarith,ht.2⟩
  have hsub (t) (ht : t ∈ Icc a b) : t ∈ Ioo (a-ε) (b+δ) :=
    ⟨by linarith [ht.1],by linarith [ht.2]⟩
  obtain ⟨p,hp,hp'⟩ := solvable_linear hext t₀ (Ioo_subset_Icc_self (hsub t₀ ht₀)) u
  have hder (s) (hs : s ∈ Ioo (a-ε) (b+δ)) : HasDerivAt p (A s (p s)) s :=
    (hp' s (Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2)
  refine ⟨p,hp,fun t ht => ⟨?_,hder t (hsub t ht)⟩⟩
  have hu := isOpen_Ioo.mem_nhds (hsub t ht)
  apply contDiffAt_infty.mpr
  intro n
  induction n with
  | zero =>
    exact contDiffAt_zero.mpr
      ⟨_,hu,fun s hs => (hder s hs).continuousAt.continuousWithinAt⟩
  | succ n ih =>
    rw [Nat.cast_succ, contDiffAt_succ_iff_hasFDerivAt]
    refine ⟨fun s => (ContinuousLinearMap.id ℝ ℝ).smulRight (A s (p s)),
      ⟨_,hu,fun s hs => (hder s hs).hasFDerivAt⟩,?_⟩
    exact contDiffAt_const.smulRight (((hA t ht).of_le (by simp)).clm_apply ih)

end Linear

section Hermitian

open ChernLu.Normal Complex

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    {M : V → V →L[ℂ] V} {y : V} {c : ℝ → V} {a b t : ℝ}

/-- The matrix of the Chern connection in holomorphic coordinates. -/
def chernSymbol (M : V → V →L[ℂ] V) (y : V) : V →L[ℂ] V →L[ℂ] V :=
  (ContinuousLinearMap.compL ℂ V V V (Ring.inverse (M y))).comp
    (linearPart (fderiv ℝ M y))

theorem chernSymbol_spec (h : IsUnit (M y)) (v w : V) :
    M y (chernSymbol M y v w) = linearPart (fderiv ℝ M y) v w := by
  change (M y * Ring.inverse (M y)) (linearPart (fderiv ℝ M y) v w) = _
  rw [Ring.mul_inverse_cancel _ h]
  rfl

private def coefficient (M : V → V →L[ℂ] V) (c : ℝ → V) (t : ℝ) : V →L[ℝ] V :=
  -(chernSymbol M (c t) (deriv c t)).restrictScalars ℝ

private theorem coefficient_smooth (hc : ContDiffAt ℝ ∞ c t)
    (hm : ContDiffAt ℝ ∞ M (c t)) (hu : IsUnit (M (c t))) :
    ContDiffAt ℝ ∞ (coefficient M c) t := by
  have hd : ContDiffAt ℝ ∞ (deriv c) t :=
    (hc.fderiv_right (m := ∞) (by simp)).clm_apply (contDiffAt_const (c := (1 : ℝ)))
  have hi : ContDiffAt ℝ ∞ Ring.inverse (M (c t)) := contDiffAt_ringInverse ℝ hu.unit
  have hf := (hm.fderiv_right (m := ∞) (by simp)).comp t hc
  have hL : ContDiffAt ℝ ∞
      (fun s => linearPart (fderiv ℝ M (c s)) (deriv c s)) t :=
    ((hf.clm_apply hd).sub ((hf.clm_apply (hd.const_smul I)).const_smul I)).const_smul ((2:ℂ)⁻¹)
  have hB := (hi.comp t (hm.comp t hc)).mul hL
  exact ((ContinuousLinearMap.restrictScalarsL ℂ V V ℝ ℝ).contDiff.contDiffAt.comp t hB).neg

private theorem gram_derivative {p q : ℝ → V} (hc : ContDiffAt ℝ ∞ c t)
    (hm : ContDiffAt ℝ ∞ M (c t)) (hu : IsUnit (M (c t)))
    (hs : ∀ᶠ z in 𝓝 (c t), star (M z) = M z)
    (hp : HasDerivAt p (-(chernSymbol M (c t) (deriv c t) (p t))) t)
    (hq : HasDerivAt q (-(chernSymbol M (c t) (deriv c t) (q t))) t) :
    HasDerivAt (fun s => inner ℂ (M (c s) (p s)) (q s)) 0 t := by
  have hM := (hm.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t
    (hc.differentiableAt (by simp)).hasDerivAt
  have hr := (ContinuousLinearMap.restrictScalarsL ℂ V V ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hM
  have hg := (hr.clm_apply hp).inner ℂ hq
  let Γ := chernSymbol M (c t) (deriv c t)
  let L := linearPart (fderiv ℝ M (c t)) (deriv c t)
  have he : inner ℂ (M (c t) (p t)) (-Γ (q t)) +
      inner ℂ (fderiv ℝ M (c t) (deriv c t) (p t) + M (c t) (-Γ (p t))) (q t) = 0 := by
    have hself : star (M (c t)) = M (c t) := hs.self_of_nhds
    have split : star L + L = fderiv ℝ M (c t) (deriv c t) := jet_split hs (deriv c t)
    have hΓ (w) : M (c t) (Γ w) = L w := chernSymbol_spec hu _ _
    have hmove (v w) : inner ℂ (M (c t) v) w = inner ℂ v (M (c t) w) := by
      conv_lhs => rw [← hself, ContinuousLinearMap.star_eq_adjoint]
      exact ContinuousLinearMap.adjoint_inner_left _ _ _
    rw [hmove, map_neg, map_neg, hΓ, hΓ, ← split, add_apply,
      add_neg_cancel_right, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_left, inner_neg_right, neg_add_cancel]
  rw [← he]
  exact hg

/-- Extend any family of vectors from a chosen time by parallel transport.
In particular a unitary frame stays unitary. -/
theorem parallel_frame {ι : Type*}
    (hc : ∀ t ∈ Icc a b, ContDiffAt ℝ ∞ c t)
    (hm : ∀ t ∈ Icc a b, ContDiffAt ℝ ∞ M (c t))
    (hu : ∀ t ∈ Icc a b, IsUnit (M (c t)))
    (hs : ∀ t ∈ Icc a b, ∀ᶠ z in 𝓝 (c t), star (M z) = M z)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Icc a b) (p : ι → V) :
    ∃ P : ι → ℝ → V, (∀ i, P i t₀ = p i) ∧
      (∀ i t, t ∈ Icc a b → ContDiffAt ℝ ∞ (P i) t ∧
        HasDerivAt (P i) (-(chernSymbol M (c t) (deriv c t) (P i t))) t) ∧
      ∀ i j t, t ∈ Icc a b →
        inner ℂ (M (c t) (P i t)) (P j t) = inner ℂ (M (c t₀) (p i)) (p j) := by
  have hA (t) (ht : t ∈ Icc a b) : ContDiffAt ℝ ∞ (coefficient M c) t :=
    coefficient_smooth (hc t ht) (hm t ht) (hu t ht)
  choose P hP hP' using fun i => linear_transport hA ht₀ (p i)
  refine ⟨P,hP,hP',fun i j t ht => ?_⟩
  let f := fun s => inner ℂ (M (c s) (P i s)) (P j s)
  have hd (s) (hs' : s ∈ uIcc t₀ t) : HasDerivAt f 0 s := by
    have hx := uIcc_subset_Icc ht₀ ht hs'
    exact gram_derivative (hc s hx) (hm s hx) (hu s hx) (hs s hx)
      (hP' i s hx).2 (hP' j s hx).2
  have eq := intervalIntegral.integral_eq_sub_of_hasDerivAt (f' := fun _ => (0 : ℂ))
    hd intervalIntegrable_const
  rw [← hP i, ← hP j]
  exact sub_eq_zero.mp (by simpa using eq.symm : f t - f t₀ = 0)

end Hermitian

end NonlinearBKNMorphism.Schwarz

