import ComplexFiberBundle.Geometry.KahlerFibrations.CompatibleUnitaryAtlases
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith

noncomputable section

open Set Filter Metric
open scoped ContDiff Topology BigOperators

namespace ComplexFiberBundle.Geometry.KahlerFibrations

set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2700000

/- Li–Sheng, arXiv 2602.13838v3, proof of Proposition 4.10.
The first-jet uniqueness needed for the smooth decomposition can also be
proved in coordinates by differentiating the Killing equation. Symmetry
of the second derivative gives the homogeneous uniqueness calculation.
The resulting local differential inequality gives uniqueness for zero
initial data without a completeness assumption on the metric. -/

abbrev KillingJet (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  E × (E →L[ℝ] E)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def fieldJet (X : E → E) (z : E) : KillingJet E :=
  (X z, fderiv ℝ X z)

/-- The metric Lie derivative on two constant coordinate vectors,
viewed as a real linear functional of the first jet. -/
def killingTest (g : E → E →L[ℝ] E →L[ℝ] ℝ) (u w z : E) :
    KillingJet E →L[ℝ] ℝ :=
  let p₁ := ContinuousLinearMap.fst ℝ E (E →L[ℝ] E)
  let p₂ := ContinuousLinearMap.snd ℝ E (E →L[ℝ] E)
  (fderiv ℝ (fun x => g x u w) z).comp p₁ +
    ((g z).flip w).comp ((ContinuousLinearMap.apply ℝ E u).comp p₂) +
    (g z u).comp ((ContinuousLinearMap.apply ℝ E w).comp p₂)

theorem killingTest_apply (g : E → E →L[ℝ] E →L[ℝ] ℝ)
    (u w z : E) (j : KillingJet E) :
    killingTest g u w z j =
      fderiv ℝ (fun x => g x u w) z j.1 + g z (j.2 u) w + g z u (j.2 w) :=
  rfl

private def prolonged (g : E → E →L[ℝ] E →L[ℝ] ℝ)
    (z : E) (j : KillingJet E) (D : E →L[ℝ] KillingJet E) : Prop :=
  (∀ d, (D d).1 = j.2 d) ∧
  (∀ d u, (D d).2 u = (D u).2 d) ∧
  ∀ u w d, fderiv ℝ (killingTest g u w) z d j +
    killingTest g u w z (D d) = 0

variable {g : E → E →L[ℝ] E →L[ℝ] ℝ} {p : E}

private theorem prolonged_smul {z : E} {j : KillingJet E}
    {D : E →L[ℝ] KillingJet E} (h : prolonged g z j D) (c : ℝ) :
    prolonged g z (c • j) (c • D) := by
  refine ⟨?_, ?_, ?_⟩
  · intro d
    change c • (D d).1 = c • j.2 d
    rw [h.1 d]
  · intro d u
    change c • (D d).2 u = c • (D u).2 d
    rw [h.2.1 d u]
  · intro u w d
    change fderiv ℝ (killingTest g u w) z d (c • j) +
      killingTest g u w z (c • D d) = 0
    rw [map_smul, map_smul, ← smul_add, h.2.2, smul_zero]

/-- A tensor symmetric in its first two entries and skew in its last
two entries vanishes. Positivity then recovers the vector-valued tensor. -/
private theorem prolonged_zero (hs : ∀ u w, g p u w = g p w u)
    (hp : ∀ u, u ≠ 0 → 0 < g p u u)
    (D : E →L[ℝ] KillingJet E) (h : prolonged g p 0 D) : D = 0 := by
  have hf (d : E) : (D d).1 = 0 := h.1 d
  have skew (d u w : E) :
      g p ((D d).2 u) w + g p ((D d).2 w) u = 0 := by
    have e := h.2.2 u w d
    rw [map_zero, zero_add, killingTest_apply, hf d, map_zero, zero_add,
      hs u ((D d).2 w)] at e
    exact e
  have ht (d u w : E) : g p ((D d).2 u) w = 0 := by
    have e₁ := skew d u w
    have e₂ := skew w d u
    have e₃ := skew u w d
    rw [h.2.1 w d] at e₂
    rw [h.2.1 u w, h.2.1 u d] at e₃
    linarith only [e₁, e₂, e₃]
  apply ContinuousLinearMap.ext
  intro d
  apply Prod.ext
  · exact hf d
  · apply ContinuousLinearMap.ext
    intro u
    change (D d).2 u = 0
    by_contra hn
    exact (hp _ hn).ne' (ht d u _)

private theorem smooth_dual {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] {T : E → F →L[ℝ] ℝ}
    (h : ∀ j, ContDiffAt ℝ 1 (fun z => T z j) p) :
    ContDiffAt ℝ 1 T p := by
  classical
  let b := Module.finBasis ℝ F
  let c := fun i => LinearMap.toContinuousLinearMap (b.coord i)
  have rep : T = fun z => ∑ i, T z (b i) • c i := by
    funext z
    apply ContinuousLinearMap.ext
    intro j
    have e := congrArg (fun v : F => T z v) (b.sum_repr j)
    simp only [map_sum, map_smul, smul_eq_mul] at e
    change T z j = (ContinuousLinearMap.apply ℝ ℝ j) (∑ i, T z (b i) • c i)
    rw [map_sum]
    refine e.symm.trans (Finset.sum_congr rfl ?_)
    intro i hi
    change b.repr j i * T z (b i) = T z (b i) * b.repr j i
    exact mul_comm _ _
  have hsum (s : Finset (Fin (Module.finrank ℝ F))) :
      ContDiffAt ℝ 1 (fun z => ∑ i ∈ s, T z (b i) • c i) p := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact contDiffAt_const
    | @insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact ((h (b i)).smul
        (show ContDiffAt ℝ 1 (fun _ : E => c i) p from contDiffAt_const)).add ih
  rw [rep]
  exact hsum Finset.univ

variable [FiniteDimensional ℝ E]

private theorem test_regular
    (hg : ∀ u w, ContDiffAt ℝ ∞ (fun z => g z u w) p) (u w : E) :
    ContDiffAt ℝ 1 (killingTest g u w) p := by
  apply smooth_dual
  intro j
  have hd : ContDiffAt ℝ 1 (fderiv ℝ (fun z => g z u w)) p :=
    (hg u w).fderiv_right (by simp)
  change ContDiffAt ℝ 1 (fun z => fderiv ℝ (fun y => g y u w) z j.1 +
    g z (j.2 u) w + g z u (j.2 w)) p
  exact ((hd.clm_apply contDiffAt_const).add
    ((hg (j.2 u) w).of_le (by simp))).add ((hg u (j.2 w)).of_le (by simp))

private theorem solution_prolonged {X : E → E} {x : E}
    (hX : ContDiffAt ℝ ∞ X x)
    (hg : ∀ u w, ContDiffAt ℝ ∞ (fun z => g z u w) x)
    (hk : ∀ᶠ y in 𝓝 x, ∀ u w, killingTest g u w y (fieldJet X y) = 0) :
    DifferentiableAt ℝ (fieldJet X) x ∧
      prolonged g x (fieldJet X x) (fderiv ℝ (fieldJet X) x) := by
  have hd : ContDiffAt ℝ 1 (fderiv ℝ X) x := hX.fderiv_right (by simp)
  have hj := (hX.differentiableAt (by simp)).hasFDerivAt.prodMk
    (hd.differentiableAt (by simp)).hasFDerivAt
  have hJ : DifferentiableAt ℝ (fieldJet X) x := hj.differentiableAt
  refine ⟨hJ, ?_, ?_, ?_⟩
  · intro d
    unfold fieldJet
    rw [hj.fderiv] <;> rfl
  · intro d u
    unfold fieldJet
    rw [hj.fderiv]
    exact (hX.isSymmSndFDerivAt (by simp)) d u
  · intro u w d
    have hT := (test_regular hg u w).differentiableAt (by simp)
    have hK := hT.hasFDerivAt.clm_apply hJ.hasFDerivAt
    have he : (fun z => killingTest g u w z (fieldJet X z)) =ᶠ[𝓝 x]
        (fun _ => (0 : ℝ)) := hk.mono fun y hy => hy u w
    have hz : fderiv ℝ (fun z => killingTest g u w z (fieldJet X z)) x = 0 := by
      rw [he.fderiv_eq]
      simp
    have e := congrArg (fun L : E →L[ℝ] ℝ => L d) (hK.fderiv.symm.trans hz)
    first
    | exact e
    | exact (add_comm _ _).trans e

private theorem eq_of_frequent {A F : Type*} [TopologicalSpace A]
    [NormedAddCommGroup F] {a : A} {f k : A → F}
    (hf : ContinuousAt f a) (hk : ContinuousAt k a)
    (he : ∃ᶠ z in 𝓝 a, f z = k z) : f a = k a := by
  by_contra hn
  have hm : ({0}ᶜ : Set F) ∈ 𝓝 (f a - k a) :=
    isClosed_singleton.isOpen_compl.mem_nhds (sub_ne_zero.mpr hn)
  have hne : ∀ᶠ z in 𝓝 a, f z - k z ≠ 0 := (hf.sub hk).tendsto hm
  exact he (hne.mono fun z hz e => hz (sub_eq_zero.mpr e))

private theorem continuous_directional {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : E → F} (hf : ContDiffAt ℝ 1 f p) (d : E) :
    ContinuousAt (fun z => fderiv ℝ f z d) p := by
  have hd : ContDiffAt ℝ 0 (fderiv ℝ f) p := hf.fderiv_right (by simp)
  exact hd.continuousAt.clm_apply continuousAt_const

private theorem excludes_nonzero
    (ht : ∀ u w, ContDiffAt ℝ 1 (killingTest g u w) p)
    (hzero : ∀ D, prolonged g p 0 D → D = 0)
    (D : E →L[ℝ] KillingJet E) (hn : D ≠ 0) :
    ∀ᶠ q : (E × KillingJet E) × (E →L[ℝ] KillingJet E) in 𝓝 ((p, 0), D),
      ¬ prolonged g q.1.1 q.1.2 q.2 := by
  let Q := (E × KillingJet E) × (E →L[ℝ] KillingJet E)
  let q₀ : Q := ((p, 0), D)
  by_contra h
  have hfreq : ∃ᶠ q : Q in 𝓝 q₀, prolonged g q.1.1 q.1.2 q.2 := h
  have hx : ContinuousAt (fun q : Q => q.1.1) q₀ := continuous_fst.fst.continuousAt
  have hj : ContinuousAt (fun q : Q => q.1.2) q₀ := continuous_fst.snd.continuousAt
  have hD : ContinuousAt (fun q : Q => q.2) q₀ := continuous_snd.continuousAt
  have he (d : E) : ContinuousAt (fun q : Q => q.2 d) q₀ :=
    hD.clm_apply continuousAt_const
  apply hn
  apply hzero D
  refine ⟨?_, ?_, ?_⟩
  · intro d
    have hc : ContinuousAt (fun q : Q => q.1.2.2 d) q₀ :=
      hj.snd.clm_apply continuousAt_const
    exact eq_of_frequent (he d).fst hc (hfreq.mono fun q hq => hq.1 d)
  · intro d u
    have hc (a b : E) : ContinuousAt (fun q : Q => (q.2 a).2 b) q₀ :=
      (he a).snd.clm_apply continuousAt_const
    exact eq_of_frequent (hc d u) (hc u d) (hfreq.mono fun q hq => hq.2.1 d u)
  · intro u w d
    have h₁ : ContinuousAt (fun q : Q => fderiv ℝ (killingTest g u w) q.1.1 d) q₀ :=
      (continuous_directional (ht u w) d).tendsto.comp hx.tendsto
    have h₂ : ContinuousAt (fun q : Q => killingTest g u w q.1.1) q₀ :=
      (ht u w).continuousAt.tendsto.comp hx.tendsto
    have hsum := (h₁.clm_apply hj).add (h₂.clm_apply (he d))
    have hc : ContinuousAt (fun _ : Q => (0 : ℝ)) q₀ := continuousAt_const
    exact eq_of_frequent hsum hc (hfreq.mono fun q hq => hq.2.2 u w d)

private theorem compact_uniform {A B : Type*} [TopologicalSpace A]
    [TopologicalSpace B] {s : Set B} (hs : IsCompact s) {a : A}
    (P : A → B → Prop)
    (h : ∀ b ∈ s, ∀ᶠ q : A × B in 𝓝 (a, b), P q.1 q.2) :
    ∀ᶠ x in 𝓝 a, ∀ b ∈ s, P x b := by
  classical
  have hloc (b : s) : ∃ U : Set B, IsOpen U ∧ b.val ∈ U ∧
      ∀ᶠ x in 𝓝 a, ∀ y ∈ U, P x y := by
    have hm : {q : A × B | P q.1 q.2} ∈ 𝓝 (a, b.val) := h b.val b.property
    rw [nhds_prod_eq] at hm
    obtain ⟨u, hu, v, hv, huv⟩ := Filter.mem_prod_iff.mp hm
    obtain ⟨W, hW, ho, hb⟩ := mem_nhds_iff.mp hv
    refine ⟨W, ho, hb, ?_⟩
    filter_upwards [hu] with x hx
    intro y hy
    exact huv (show (x, y) ∈ u ×ˢ v from ⟨hx, hW hy⟩)
  choose U ho hm hp using hloc
  have cover : s ⊆ ⋃ i : s, U i := by
    intro b hb
    exact mem_iUnion.mpr ⟨⟨b, hb⟩, hm ⟨b, hb⟩⟩
  obtain ⟨t, ht⟩ := hs.elim_finite_subcover U ho cover
  have hall (r : Finset s) : ∀ᶠ x in 𝓝 a, ∀ i ∈ r, ∀ y ∈ U i, P x y := by
    induction r using Finset.induction_on with
    | empty => simp
    | @insert i r hi ih =>
      filter_upwards [hp i, ih] with x hxi hxr
      intro j hj
      rcases Finset.mem_insert.mp hj with e | hj'
      · subst j
        exact hxi
      · exact hxr j hj'
  filter_upwards [hall t] with x hx
  intro b hb
  obtain ⟨i, hi⟩ := mem_iUnion.mp (ht hb)
  obtain ⟨hit, hbi⟩ := mem_iUnion.mp hi
  exact hx i hit b hbi

/-- Compactness of the unit sphere gives a uniform estimate for the
first derivative of a jet satisfying the differentiated equations. -/
private theorem jet_bound {F A : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    (P : E → F → A → Prop)
    (hscale : ∀ z j D, P z j D → ∀ c : ℝ, P z (c • j) (c • D))
    (hexcl : ∀ D : A, D ≠ 0 →
      ∀ᶠ q : (E × F) × A in 𝓝 ((p, (0 : F)), D), ¬ P q.1.1 q.1.2 q.2) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ z in 𝓝 p,
      ∀ j D, P z j D → ε * ‖D‖ ≤ ‖j‖ := by
  letI : ProperSpace A := FiniteDimensional.proper ℝ A
  let S : Set A := sphere 0 1
  have hS : IsCompact S := isCompact_sphere _ _
  have hm : {q : E × F | ∀ D ∈ S, ¬ P q.1 q.2 D} ∈
      𝓝 (p, 0) := by
    refine compact_uniform hS (a := (p, (0 : F)))
      (fun q D => ¬ P q.1 q.2 D) ?_
    intro D hD
    apply hexcl D
    intro h
    have he : dist D 0 = 1 := by simpa only [S, mem_sphere] using hD
    rw [h, dist_self] at he
    exact zero_ne_one he
  rw [nhds_prod_eq] at hm
  obtain ⟨u, hu, v, hv, huv⟩ := Filter.mem_prod_iff.mp hm
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hv
  refine ⟨ε, hε, ?_⟩
  filter_upwards [hu] with z hz
  intro j D h
  by_cases hD : D = 0
  · rw [hD, norm_zero, mul_zero]
    exact norm_nonneg _
  have hn : 0 < ‖D‖ := norm_pos_iff.mpr hD
  by_contra hbad
  have hj : ‖D‖⁻¹ • j ∈ v := by
    apply hball
    rw [mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn.le),
      mul_comm, ← div_eq_mul_inv]
    exact (div_lt_iff₀ hn).mpr (lt_of_not_ge hbad)
  have hunit : ‖D‖⁻¹ • D ∈ S := by
    change ‖D‖⁻¹ • D ∈ sphere (0 : A) 1
    rw [mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn.le),
      inv_mul_cancel₀ hn.ne']
  have he := huv (show (z, ‖D‖⁻¹ • j) ∈ u ×ˢ v from ⟨hz, hj⟩)
  exact he _ hunit (hscale z j D h ‖D‖⁻¹)

private theorem zero_of_differential_bound {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : E → F} {ε : ℝ} (hε : 0 < ε) (h0 : f p = 0)
    (h : ∀ᶠ z in 𝓝 p, DifferentiableAt ℝ f z ∧ ε * ‖fderiv ℝ f z‖ ≤ ‖f z‖) :
    ∀ᶠ z in 𝓝 p, f z = 0 := by
  letI : ProperSpace E := FiniteDimensional.proper ℝ E
  obtain ⟨R, hR, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp h
  let r := min R (ε / 2)
  have hr : 0 < r := lt_min hR (half_pos hε)
  have hrε : r < ε := (min_le_right R (ε / 2)).trans_lt (half_lt_self hε)
  have hh (z : E) (hz : z ∈ closedBall p r) :
      DifferentiableAt ℝ f z ∧ ε * ‖fderiv ℝ f z‖ ≤ ‖f z‖ :=
    hball (closedBall_subset_closedBall (show r ≤ R from min_le_left _ _) hz)
  have hc : ContinuousOn (fun z => ‖f z‖) (closedBall p r) :=
    fun z hz => (hh z hz).1.continuousAt.norm.continuousWithinAt
  obtain ⟨y, hy, hmax⟩ := (isCompact_closedBall p r).exists_isMaxOn
    ⟨p, mem_closedBall_self hr.le⟩ hc
  have bound (z : E) (hz : z ∈ closedBall p r) : ‖fderiv ℝ f z‖ ≤ ‖f y‖ / ε := by
    apply (le_div_iff₀ hε).mpr
    rw [mul_comm]
    exact (hh z hz).2.trans (hmax hz)
  have hmv := (convex_closedBall p r).norm_image_sub_le_of_norm_fderiv_le
    (fun z hz => (hh z hz).1) bound (mem_closedBall_self hr.le) hy
  have he : ‖f y‖ ≤ ‖f y‖ / ε * ‖y - p‖ := by
    simpa only [h0, sub_zero, zero_sub, norm_neg, norm_sub_rev p y] using hmv
  have hdist : ‖y - p‖ < ε := by
    rw [← dist_eq_norm]
    exact (mem_closedBall.mp hy).trans_lt hrε
  have hnonpos : ‖f y‖ ≤ 0 := by
    apply le_of_not_gt
    intro hpos
    have hlt := mul_lt_mul_of_pos_left hdist (div_pos hpos hε)
    rw [div_mul_cancel₀ _ hε.ne'] at hlt
    exact (not_lt_of_ge he) hlt
  filter_upwards [closedBall_mem_nhds p hr] with z hz
  exact norm_eq_zero.mp (le_antisymm ((hmax hz).trans hnonpos) (norm_nonneg _))

/-- Local uniqueness for the coordinate Killing equation. At a zero of
the field the ordinary and covariant first derivatives agree. -/
theorem killingField_zero_near (m : E → E →L[ℝ] E →L[ℝ] ℝ) (X : E → E)
    {U : Set E} (ho : IsOpen U) (hu : p ∈ U)
    (hs : ∀ u w, m p u w = m p w u)
    (hp : ∀ u, u ≠ 0 → 0 < m p u u)
    (hg : ∀ u w, ContDiffOn ℝ ∞ (fun z => m z u w) U)
    (hX : ContDiffOn ℝ ∞ X U)
    (hK : ∀ z ∈ U, ∀ u w, fderiv ℝ (fun t => m t u w) z (X z) +
      m z (fderiv ℝ X z u) w + m z u (fderiv ℝ X z w) = 0)
    (h0 : fieldJet X p = 0) : ∀ᶠ z in 𝓝 p, X z = 0 := by
  have hreg (z : E) (hz : z ∈ U) (u w : E) :
      ContDiffAt ℝ ∞ (fun t => m t u w) z :=
    (hg u w).contDiffAt (ho.mem_nhds hz)
  obtain ⟨ε, hε, hctrl⟩ := jet_bound (p := p) (prolonged m)
    (fun _ _ _ h c => prolonged_smul h c)
    (excludes_nonzero (g := m) (p := p) (test_regular (hreg p hu))
      (prolonged_zero hs hp))
  have hz : ∀ᶠ z in 𝓝 p, fieldJet X z = 0 := by
    apply zero_of_differential_bound hε h0
    filter_upwards [ho.mem_nhds hu, hctrl] with z hzu hb
    have hk : ∀ᶠ y in 𝓝 z, ∀ u w, killingTest m u w y (fieldJet X y) = 0 := by
      filter_upwards [ho.mem_nhds hzu] with y hy
      exact hK y hy
    have hj := solution_prolonged (hX.contDiffAt (ho.mem_nhds hzu)) (hreg z hzu) hk
    exact ⟨hj.1, hb _ _ hj.2⟩
  exact hz.mono fun z h => congrArg Prod.fst h

end ComplexFiberBundle.Geometry.KahlerFibrations

end
