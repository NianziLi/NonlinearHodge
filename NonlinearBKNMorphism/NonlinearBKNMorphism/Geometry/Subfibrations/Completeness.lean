module

public import Mathlib.Topology.Maps.Proper.Basic
public import Mathlib.Topology.MetricSpace.Cauchy
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Topology.Connected.PathConnected
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Covering.Basic
public import Mathlib.Topology.Connected.TotallyDisconnected
public import Mathlib.Tactic.Linarith

/-!
# The metric completeness step for zero-dimensional sub-fibrations

Li–Sheng, Lemma 5.3 (`lem:Sigma_kahler_k0`). We give a criterion for
a **given** distance upstairs. In particular, this does not construct
a smooth Kähler metric across the ramification locus.
-/

@[expose] public section

open Set Filter Topology Metric

namespace NonlinearBKNMorphism.Subfibrations

variable {M S : Type*} [MetricSpace M] [MetricSpace S] {p : M → S}

/-- The restriction of p to a connected component of the preimage of U. -/
def onComponent (p : M → S) (U : Set S) (x : M) :
    connectedComponentIn (p ⁻¹' U) x → U :=
  fun z => ⟨p z.1, connectedComponentIn_subset (p ⁻¹' U) x z.2⟩

/-- Only the properness part of finiteness on each component is used.
The number of components over a neighborhood need not be finite. -/
def LocallyProperOnSheets (p : M → S) : Prop :=
  ∀ s, ∃ U ∈ 𝓝 s, ∀ x ∈ p ⁻¹' U, IsProperMap (onComponent p U x)

/-- A common sequence of radii tending to zero suffices. -/
def SmallConnectedBalls (M : Type*) [MetricSpace M] : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ r : ℝ, 0 < r ∧ r < ε ∧ ∀ x : M, IsPreconnected (ball x r)

/-- A Cauchy tail cannot change sheets above a neighborhood of the limit. -/
theorem tail_in_one_component (hp : LipschitzWith 1 p) (hb : SmallConnectedBalls M)
    {u : ℕ → M} (hu : CauchySeq u) {s : S} (hs : Tendsto (p ∘ u) atTop (𝓝 s))
    {U : Set S} (hU : U ∈ 𝓝 s) :
    ∃ x ∈ p ⁻¹' U, ∀ᶠ n in atTop, u n ∈ connectedComponentIn (p ⁻¹' U) x := by
  obtain ⟨ε,hε,hsub⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨r,hr,hrε,hc⟩ := hb ε hε
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hu r hr
  obtain ⟨k,hk,hd⟩ := ((eventually_ge_atTop N).and
    (hs.eventually (ball_mem_nhds s (sub_pos.mpr hrε)))).exists
  have hx : ball (u k) r ⊆ p ⁻¹' U := by
    intro z hz
    have hl : dist (p z) (p (u k)) ≤ dist z (u k) := by
      simpa using hp.dist_le_mul z (u k)
    apply hsub
    rw [mem_ball]
    change dist z (u k) < r at hz
    change dist (p (u k)) s < ε - r at hd
    linarith [dist_triangle (p z) (p (u k)) s]
  exact ⟨u k,hx (mem_ball_self hr), (eventually_ge_atTop N).mono fun n hn =>
    (hc _).subset_connectedComponentIn (mem_ball_self hr) hx (hN n hn k hk)⟩

/-- Compactness is used on one sheet, not on the whole preimage.
The compact set downstairs is cut out of a convergent sequence with its
limit, so the base need not be locally compact. -/
theorem complete_of_locallyProperOnSheets [CompleteSpace S]
    (hp : LipschitzWith 1 p) (hb : SmallConnectedBalls M)
    (h : LocallyProperOnSheets p) : CompleteSpace M := by
  apply Metric.complete_of_cauchySeq_tendsto
  intro u hu
  obtain ⟨s, hs⟩ := cauchySeq_tendsto_of_complete (hp.uniformContinuous.comp_cauchySeq hu)
  obtain ⟨U,hU,hproper⟩ := h s
  obtain ⟨x,hx,hc⟩ := tail_in_one_component hp hb hu hs hU
  obtain ⟨r,hr,hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hU
  let K := insert s (range (p ∘ u)) ∩ closedBall s r
  have hK : K ⊆ U := inter_subset_right.trans hsub
  have hk : IsCompact K := hs.isCompact_insert_range.inter_right isClosed_closedBall
  have hcpt : IsCompact ((Subtype.val : U → S) ⁻¹' K) := by
    rw [Subtype.isCompact_iff, image_preimage_eq_of_subset (show K ⊆ range (Subtype.val : U → S) by simpa using hK)]
    exact hk
  have hh := ((hproper x hx).isCompact_preimage hcpt).image continuous_subtype_val
  have he : ∀ᶠ n in atTop, u n ∈ Subtype.val ''
      ((onComponent p U x) ⁻¹' ((Subtype.val : U → S) ⁻¹' K)) := by
    filter_upwards [hc, hs.eventually (closedBall_mem_nhds s hr)] with n hn hk'
    have hnK : (p ∘ u) n ∈ K := ⟨Or.inr (mem_range_self n),hk'⟩
    exact ⟨⟨u n,hn⟩,hnK,rfl⟩
  obtain ⟨y,-,hy⟩ := hh.isComplete (map u atTop) hu (le_principal_iff.mpr he)
  exact ⟨y,hy⟩

/-- A length metric presented by curves parametrized proportionally
to arc length, extended constantly outside the unit interval. Only
the Lipschitz bound is required, not attainment of shortest distances. -/
def ShortCurves (M : Type*) [MetricSpace M] : Prop :=
  ∀ (x y : M) (r : ℝ), dist x y < r →
    ∃ g : ℝ → M, Continuous g ∧ g 0 = x ∧ g 1 = y ∧
      ∀ s t, dist (g s) (g t) ≤ r * dist s t

theorem ShortCurves.smallConnectedBalls (h : ShortCurves M) : SmallConnectedBalls M := by
  intro ε hε
  obtain ⟨r,hr,hεr⟩ := exists_between hε
  refine ⟨r,hr,hεr,fun x => IsConnected.isPreconnected (IsPathConnected.isConnected ?_)⟩
  refine ⟨x,mem_ball_self hr,?_⟩
  intro y hy
  obtain ⟨a,ha,har⟩ := exists_between (show dist x y < r by rw [dist_comm]; exact hy)
  obtain ⟨g,hg,h0,h1,hd⟩ := h x y a ha
  apply JoinedIn.ofLine hg.continuousOn h0 h1
  rintro _ ⟨t,ht,rfl⟩
  have hl := hd t 0
  rw [h0, Real.dist_eq, sub_zero, abs_of_nonneg ht.1] at hl
  exact lt_of_le_of_lt (hl.trans (mul_le_of_le_one_right
    (dist_nonneg.trans ha.le) ht.2)) har

/-- Local nonexpansion, for instance equality of distances near each
point for a Riemannian covering, implies global nonexpansion. -/
theorem lipschitz_of_local_nonexpansion (h : ShortCurves M) (hp : Continuous p)
    (hl : ∀ x, ∀ᶠ y in 𝓝 x, dist (p y) (p x) ≤ dist y x) : LipschitzWith 1 p := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [NNReal.coe_one,one_mul]
  by_contra! he
  obtain ⟨r,hr,hr'⟩ := exists_between he
  obtain ⟨g,hg,h0,h1,hd⟩ := h x y r hr
  let E := {t | dist (p (g t)) (p x) ≤ r * t}
  have hc : IsClosed E :=
    isClosed_le ((hp.comp hg).dist continuous_const) (continuous_const.mul continuous_id)
  have he0 : (0 : ℝ) ∈ E := by simp [E,h0]
  have hsub : Icc (0 : ℝ) 1 ⊆ E := by
    apply (hc.inter isClosed_Icc).Icc_subset_of_forall_mem_nhdsWithin he0
    intro t ht
    have he' : dist (p (g t)) (p x) ≤ r*t := ht.1
    have htend : Tendsto g (𝓝[>] t) (𝓝 (g t)) := hg.continuousAt.continuousWithinAt
    filter_upwards [htend.eventually (hl (g t)), self_mem_nhdsWithin] with s hs hts
    have hd' := hd s t
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (le_of_lt hts))] at hd'
    change dist (p (g s)) (p x) ≤ r*s
    linarith [dist_triangle (p (g s)) (p (g t)) (p x)]
  have hfinal : dist (p (g 1)) (p x) ≤ r * 1 := hsub (right_mem_Icc.mpr zero_le_one)
  rw [h1,dist_comm,mul_one] at hfinal
  exact hr'.not_ge hfinal

/-- Unramified local-isometry case of the metric criterion. -/
theorem complete_of_local_isometry [CompleteSpace S] (h : ShortCurves M)
    (hp : Continuous p) (hl : ∀ x, ∀ᶠ y in 𝓝 x, dist (p y) (p x) = dist y x)
    (hs : LocallyProperOnSheets p) : CompleteSpace M :=
  complete_of_locallyProperOnSheets
    (lipschitz_of_local_nonexpansion h hp fun x => (hl x).mono fun _ he => he.le)
    h.smallConnectedBalls hs

/-- The unramified case directly from a covering and a local isometry.
A sequence above an evenly covered set stabilizes in the discrete factor. -/
theorem complete_of_isometric_covering [CompleteSpace S] (h : ShortCurves M)
    (hp : IsCoveringMap p) (hl : ∀ x, ∀ᶠ y in 𝓝 x, dist (p y) (p x) = dist y x) :
    CompleteSpace M := by
  have hn := lipschitz_of_local_nonexpansion h hp.continuous
    (fun x => (hl x).mono fun _ he => he.le)
  apply Metric.complete_of_cauchySeq_tendsto
  intro u hu
  obtain ⟨s,hs⟩ := cauchySeq_tendsto_of_complete (hn.uniformContinuous.comp_cauchySeq hu)
  obtain ⟨inst,U,hsU,ho,-,H,hH⟩ := hp s
  have hU := ho.mem_nhds hsU
  obtain ⟨x,hx,hc⟩ := tail_in_one_component hn h.smallConnectedBalls hu hs hU
  let z : p ⁻¹' U := ⟨x,hx⟩
  let g : U → M := fun a => (H.symm (a, (H z).2)).val
  have hg : Continuous g := by unfold g; fun_prop
  obtain ⟨r,hr,hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hU
  let K := insert s (range (p ∘ u)) ∩ closedBall s r
  have hK : K ⊆ U := inter_subset_right.trans hsub
  have hk : IsCompact K := hs.isCompact_insert_range.inter_right isClosed_closedBall
  have hcpt : IsCompact ((Subtype.val : U → S) ⁻¹' K) := by
    rw [Subtype.isCompact_iff, image_preimage_eq_of_subset (show K ⊆ range (Subtype.val : U → S)
      by simpa using hK)]
    exact hk
  have he : ∀ᶠ n in atTop, u n ∈ g '' ((Subtype.val : U → S) ⁻¹' K) := by
    filter_upwards [hc,hs.eventually (closedBall_mem_nhds s hr)] with n hn' hd
    rw [connectedComponentIn_eq_image hx] at hn'
    obtain ⟨w,hw,hew⟩ := hn'
    have hdis : (H w).2 = (H z).2 :=
      ((isPreconnected_connectedComponent (x := z)).image (fun y => (H y).2)
        H.continuous.snd.continuousOn).subsingleton
        (mem_image_of_mem _ hw) (mem_image_of_mem _ mem_connectedComponent)
    refine ⟨(H w).1, ?_, ?_⟩
    · change (H w).1.val ∈ K
      rw [hH,hew]
      exact ⟨Or.inr ⟨n,rfl⟩,hd⟩
    · unfold g
      rw [← hdis,Prod.mk.eta,H.symm_apply_apply,hew]
  obtain ⟨y,-,hy⟩ := (hcpt.image hg).isComplete (map u atTop) hu (le_principal_iff.mpr he)
  exact ⟨y,hy⟩

end NonlinearBKNMorphism.Subfibrations

