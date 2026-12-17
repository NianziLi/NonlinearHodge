import ComplexFiberBundle.Algebra.LieGroups.ProperPolynomialRestriction
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open Filter Function Set Topology
open scoped ContDiff Manifold Topology
open NzLean.HolomorphicConnections.SimplyConnectedLocalIsomorphismLift

namespace ComplexFiberBundle.Algebra.LieGroups

open PolynomialLocus

/- Li and Sheng, Nonlinear Riemann–Hilbert correspondence, arXiv 2602.13838v3,
proof of Lemma 3.23 near line 1455. This is the finite covering kernel step.
We use the clopen-set formulation of connectedness of the nonvanishing locus.
A function equal to zero on one part and to the square of the holomorphic
function on the other extends differentiably across the zeros. The identity
theorem on complex lines then propagates its vanishing. -/

set_option maxHeartbeats 2400000

private lemma fillConnectedSpace {X : Type*} [TopologicalSpace X] [ConnectedSpace X]
    {S : Set X} (ho : IsOpen S) (hc : IsOpen Sᶜ) (hne : S.Nonempty) (x : X) :
    x ∈ S := by
  by_contra hx
  obtain ⟨y, hy⟩ := hne
  have hsub : (univ : Set X) ⊆ S ∪ Sᶜ := by
    intro z _
    exact Classical.em (z ∈ S)
  obtain ⟨z, hz⟩ := isPreconnected_univ S Sᶜ ho hc hsub
    ⟨y, mem_univ _, hy⟩ ⟨x, mem_univ _, hx⟩
  simp only [mem_inter_iff, mem_compl_iff, mem_univ, true_and] at hz
  exact hz.2 hz.1

section Coverings

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {q : Y → X}

private lemma openSheetProjection {U : Set Y} (hU : IsOpen U) :
    IsOpenMap (Subtype.val : U → Y) := by
  intro W hW
  obtain ⟨V, hV, he⟩ : ∃ V : Set Y, IsOpen V ∧ (Subtype.val : U → Y) ⁻¹' V = W :=
    isOpen_induced_iff.mp hW
  rw [← he, Set.image_preimage_eq_inter_range, Subtype.range_val]
  exact hV.inter hU

/-- The inverse on the sheet through a specified point, extended arbitrarily
outside the covering neighborhood. -/
private lemma coverInverseGerm (hq : IsCoveringMap q) (y : Y) :
    ∃ s : X → Y, (∀ᶠ x in 𝓝 (q y), ContinuousAt s x) ∧
      (∀ᶠ z in 𝓝 y, s (q z) = z) ∧
      (∀ᶠ x in 𝓝 (q y), q (s x) = x) := by
  classical
  obtain ⟨hd, U, hx, ho, hv, t, ht⟩ := hq (q y)
  letI : DiscreteTopology ↥(q ⁻¹' {q y}) := hd
  let w : ↥(q ⁻¹' U) := ⟨y, hx⟩
  let k := (t w).2
  let s : X → Y := fun x =>
    if h : x ∈ U then (t.symm (⟨x, h⟩, k)).1 else y
  have se (u : U) : s u = (t.symm (u, k)).1 := by
    simp only [s, dif_pos u.2]
  have sc : ContinuousOn s U := by
    rw [continuousOn_iff_continuous_restrict]
    change Continuous (fun u : U => s u)
    rw [show (fun u : U => s u) = (fun u : U => (t.symm (u, k)).1) from funext se]
    fun_prop
  refine ⟨s, ?_, ?_, ?_⟩
  · filter_upwards [ho.mem_nhds hx] with x h
    exact sc.continuousAt (ho.mem_nhds h)
  · let W : Set ↥(q ⁻¹' U) := {v | (t v).2 = k}
    have hw : IsOpen W :=
      (isOpen_discrete ({k} : Set ↥(q ⁻¹' {q y}))).preimage
        (continuous_snd.comp t.continuous)
    have hwo : IsOpen (Subtype.val '' W) := openSheetProjection hv W hw
    have hy : y ∈ Subtype.val '' W := ⟨w, rfl, rfl⟩
    filter_upwards [hwo.mem_nhds hy] with z hz
    obtain ⟨v, h, rfl⟩ := hz
    change (t v).2 = k at h
    rw [← ht v, se, ← h]
    exact congrArg Subtype.val (t.symm_apply_apply v)
  · filter_upwards [ho.mem_nhds hx] with x h
    let u : U := ⟨x, h⟩
    have he := ht (t.symm (u, k))
    rw [t.apply_symm_apply] at he
    exact (congrArg q (se u)).trans he.symm

private lemma coverSurjective [ConnectedSpace X] [Nonempty Y]
    (hq : IsCoveringMap q) : Surjective q := by
  have ho : IsOpen (Set.range q) := by
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨y, rfl⟩
    obtain ⟨s, _, _, hs⟩ := coverInverseGerm hq y
    filter_upwards [hs] with z hz
    exact ⟨s z, hz⟩
  have hc : IsOpen (Set.range q)ᶜ := by
    rw [isOpen_iff_mem_nhds]
    intro x hx
    obtain ⟨_, U, hu, hU, _, t, _⟩ := hq x
    filter_upwards [hU.mem_nhds hu] with z hz
    rintro ⟨y, rfl⟩
    let e := (t ⟨y, hz⟩).2
    exact hx ⟨e.1, e.2⟩
  obtain ⟨y⟩ := ‹Nonempty Y›
  intro x
  exact fillConnectedSpace ho hc ⟨q y, y, rfl⟩ x

/-- The Hausdorff property needed for compact images follows from the sheets. -/
private lemma coverHausdorff [T2Space X] (hq : IsCoveringMap q) : T2Space Y := by
  constructor
  intro y z hyz
  by_cases he : q y = q z
  · obtain ⟨hd, U, hx, _, hv, t, _⟩ := hq (q y)
    letI : DiscreteTopology ↥(q ⁻¹' {q y}) := hd
    have hz : q z ∈ U := by rw [← he]; exact hx
    let v : ↥(q ⁻¹' U) := ⟨y, hx⟩
    let w : ↥(q ⁻¹' U) := ⟨z, hz⟩
    have hne : t v ≠ t w := by
      intro h
      exact hyz (congrArg Subtype.val (t.injective h))
    obtain ⟨A, B, hA, hB, ha, hb, hdj⟩ := t2_separation hne
    refine ⟨Subtype.val '' (t ⁻¹' A), Subtype.val '' (t ⁻¹' B),
      openSheetProjection hv _ (hA.preimage t.continuous),
      openSheetProjection hv _ (hB.preimage t.continuous),
      ⟨v, ha, rfl⟩, ⟨w, hb, rfl⟩, ?_⟩
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨a, ha', rfl⟩ ⟨b, hb', h⟩
    have hba : b = a := Subtype.ext h
    subst b
    exact Set.disjoint_left.mp hdj ha' hb'
  · obtain ⟨A, B, hA, hB, ha, hb, hdj⟩ := t2_separation he
    refine ⟨q ⁻¹' A, q ⁻¹' B, hA.preimage hq.continuous,
      hB.preimage hq.continuous, ha, hb, ?_⟩
    exact Set.disjoint_left.mpr fun _ hu hv => Set.disjoint_left.mp hdj hu hv

end Coverings

/-- Either choice has derivative zero where the underlying function vanishes.
Away from its zeros the choice is locally fixed. -/
private lemma squareChoiceDifferentiable {b g : ℂ → ℂ} {z : ℂ}
    (hd : DifferentiableAt ℂ b z)
    (hval : ∀ t, g t = 0 ∨ g t = b t * b t)
    (hloc : b z ≠ 0 → (∀ᶠ t in 𝓝 z, g t = 0) ∨
      (∀ᶠ t in 𝓝 z, g t = b t * b t)) :
    DifferentiableAt ℂ g z := by
  by_cases hz : b z = 0
  · have hg : g z = 0 := by
      rcases hval z with h | h
      · exact h
      · rw [h, hz, zero_mul]
    have d : HasDerivAt (fun t => b t * b t) 0 z := by
      simpa only [hz, mul_zero, zero_mul, add_zero] using!
        hd.hasDerivAt.mul hd.hasDerivAt
    suffices dg : HasDerivAt g 0 z from dg.differentiableAt
    rw [hasDerivAt_iff_tendsto_slope_zero] at d ⊢
    intro V hV
    have dv : ∀ᶠ t in 𝓝[≠] (0 : ℂ),
        t⁻¹ • (b (z + t) * b (z + t) - b z * b z) ∈ V := d hV
    change ∀ᶠ t in 𝓝[≠] (0 : ℂ), t⁻¹ • (g (z + t) - g z) ∈ V
    filter_upwards [dv] with t ht
    rcases hval (z + t) with h | h
    · rw [h, hg, sub_self, smul_zero]
      exact mem_of_mem_nhds hV
    · rw [h, hg]
      simpa only [hz, mul_zero] using ht
  · rcases hloc hz with h | h
    · have hc : DifferentiableAt ℂ (fun _ : ℂ => (0 : ℂ)) z := by fun_prop
      exact hc.congr_of_eventuallyEq h
    · exact (hd.mul hd).congr_of_eventuallyEq h

/-- Complex lines through two points of the smaller ball remain in the
larger ball for parameters in the disk of radius two. -/
private lemma zeroOnSmallBall {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {c : E} {r : ℝ} (b g : E → ℂ)
    (hd : ∀ u ∈ Metric.ball c r, DifferentiableAt ℂ b u)
    (hval : ∀ u, g u = 0 ∨ g u = b u * b u)
    (hloc : ∀ u ∈ Metric.ball c r, b u ≠ 0 →
      (∀ᶠ t in 𝓝 u, g t = 0) ∨ (∀ᶠ t in 𝓝 u, g t = b t * b t))
    {v : E} (hv : v ∈ Metric.ball c (r / 5))
    (hseed : ∀ᶠ u in 𝓝 v, g u = 0) :
    ∀ w ∈ Metric.ball c (r / 5), g w = 0 := by
  intro w hw
  let L : ℂ → E := fun z => v + z • (w - v)
  let D := Metric.ball (0 : ℂ) 2
  have l0 : L 0 = v := by simp [L]
  have l1 : L 1 = w := by
    change v + (1 : ℂ) • (w - v) = w
    rw [one_smul, add_comm, sub_add_cancel]
  have dl : Differentiable ℂ L := by
    unfold L
    fun_prop
  have hin (z : ℂ) (hz : z ∈ D) : L z ∈ Metric.ball c r := by
    have hz' : ‖z‖ < 2 := by
      simpa only [D, Metric.mem_ball, dist_zero_right] using hz
    have he : dist (L z) v = ‖z‖ * dist w v := by
      simp only [L, dist_eq_norm, add_sub_cancel_left, norm_smul]
    have hm := mul_le_mul_of_nonneg_right hz'.le (show 0 ≤ dist w v from dist_nonneg)
    have ht := dist_triangle w c v
    rw [dist_comm c v] at ht
    rw [Metric.mem_ball]
    refine lt_of_le_of_lt (dist_triangle (L z) v c) ?_
    rw [he]
    linarith only [hm, ht, Metric.mem_ball.mp hv, Metric.mem_ball.mp hw]
  have diff : DifferentiableOn ℂ (g ∘ L) D := by
    intro z hz
    have db : DifferentiableAt ℂ (b ∘ L) z := (hd _ (hin z hz)).comp z (dl z)
    refine (squareChoiceDifferentiable (g := g ∘ L) db
      (fun t => hval (L t)) ?_).differentiableWithinAt
    intro hne
    have tl : Tendsto L (𝓝 z) (𝓝 (L z)) := (dl z).continuousAt
    rcases hloc _ (hin z hz) hne with h | h
    · exact Or.inl (tl.eventually h)
    · exact Or.inr (tl.eventually h)
  have ha : AnalyticOnNhd ℂ (g ∘ L) D := diff.analyticOnNhd Metric.isOpen_ball
  have ha0 : AnalyticOnNhd ℂ (fun _ : ℂ => (0 : ℂ)) D := by
    intro z _
    apply analyticAt_const
  have hc : IsPreconnected D := (convex_ball (0 : ℂ) 2).isPreconnected
  have h0 : (0 : ℂ) ∈ D := by norm_num [D, Metric.mem_ball]
  have h1 : (1 : ℂ) ∈ D := by norm_num [D, Metric.mem_ball, dist_zero_right]
  have heq : g ∘ L =ᶠ[𝓝 (0 : ℂ)] (fun _ => (0 : ℂ)) := by
    have tl : Tendsto L (𝓝 0) (𝓝 (L 0)) := (dl 0).continuousAt
    rw [l0] at tl
    exact tl.eventually hseed
  have h : g (L 1) = 0 := ha.eqOn_of_preconnected_of_eventuallyEq ha0 hc h0 heq h1
  rw [l1] at h
  exact h

section Charts

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {H : Type*} [TopologicalSpace H] [ChartedSpace E H]
  {Y : Type*} [TopologicalSpace Y] {q : Y → H}

/-- Pull back a chart on the base to a single covering sheet. -/
private lemma coverCoordinates (hq : IsCoveringMap q) {b : H → ℂ}
    (hb : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,ℂ) ⊤ b) (y : Y) :
    ∃ (c : Y → E) (i : E → Y) (r : ℝ), 0 < r ∧ ContinuousAt c y ∧
      (∀ᶠ z in 𝓝 y, i (c z) = z) ∧
      ∀ u ∈ Metric.ball (c y) r, ContinuousAt i u ∧
        DifferentiableAt ℂ (b ∘ q ∘ i) u := by
  obtain ⟨s, cs, ls, rs⟩ := coverInverseGerm hq y
  let a := chartAt E (q y)
  let c : Y → E := a ∘ q
  let i : E → Y := s ∘ a.symm
  have ax : q y ∈ a.source := mem_chart_source E (q y)
  have atx : a (q y) ∈ a.target := a.map_source ax
  have cc : ContinuousAt c y :=
    Tendsto.comp (a.continuousAt ax) (hq.continuous.continuousAt (x := y))
  have ta : Tendsto a.symm (𝓝 (a (q y))) (𝓝 (a.symm (a (q y)))) :=
    a.symm.continuousAt atx
  rw [a.left_inv ax] at ta
  have li : ∀ᶠ z in 𝓝 y, i (c z) = z := by
    have hqa : ∀ᶠ z in 𝓝 y, q z ∈ a.source :=
      hq.continuous.continuousAt (a.open_source.mem_nhds ax)
    filter_upwards [ls, hqa] with z hz hz'
    change s (a.symm (a (q z))) = z
    rw [a.left_inv hz', hz]
  have full : Set.range (𝓘(ℂ,E) : E → E) ∈ 𝓝 (a (q y)) :=
    Filter.mem_of_superset Filter.univ_mem (fun z _ => ⟨z, rfl⟩)
  have cb : ContDiffAt ℂ ⊤ (b ∘ a.symm) (a (q y)) :=
    (contMDiffAt_iff.mp (hb (q y))).2.contDiffAt full
  have cb1 : ContDiffAt ℂ 1 (b ∘ a.symm) (a (q y)) := cb.of_le le_top
  have cd : ContDiffAt ℂ 1 (b ∘ q ∘ i) (c y) := by
    apply cb1.congr_of_eventuallyEq
    filter_upwards [ta.eventually rs] with u hu
    exact congrArg b hu
  have reg : ∀ᶠ u in 𝓝 (c y), ContinuousAt i u ∧
      DifferentiableAt ℂ (b ∘ q ∘ i) u := by
    filter_upwards [a.open_target.mem_nhds atx, ta.eventually cs,
      cd.eventually (by simp)] with u hu hu' du
    exact ⟨Tendsto.comp hu' (a.symm.continuousAt hu), du.differentiableAt (by simp)⟩
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp reg
  exact ⟨c, i, r, hr, cc, li, fun _ hu => hsub hu⟩

/-- A part locally separated from its complement on the nonvanishing locus
and containing a neighborhood contains the entire nonvanishing locus. -/
private lemma containsNonvanishingLocus [ConnectedSpace Y] (hq : IsCoveringMap q)
    {b : H → ℂ} (hb : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,ℂ) ⊤ b) (A : Set Y)
    (hloc : ∀ y, b (q y) ≠ 0 → A ∈ 𝓝 y ∨ Aᶜ ∈ 𝓝 y)
    (hseed : ∃ y, A ∈ 𝓝 y) :
    ∀ y, b (q y) ≠ 0 → y ∈ A := by
  classical
  let g : Y → ℂ := fun z => if z ∈ A then 0 else b (q z) * b (q z)
  have g0 {z : Y} (hz : z ∈ A) : g z = 0 := if_pos hz
  have g1 {z : Y} (hz : z ∉ A) : g z = b (q z) * b (q z) := if_neg hz
  let S := interior {z : Y | g z = 0}
  have hne : S.Nonempty := by
    obtain ⟨y, hy⟩ := hseed
    refine ⟨y, mem_interior_iff_mem_nhds.mpr ?_⟩
    filter_upwards [hy] with z hz
    exact g0 hz
  have hc : IsOpen Sᶜ := by
    rw [isOpen_iff_mem_nhds]
    intro y hy
    change y ∉ S at hy
    obtain ⟨c, i, r, hr, cc, li, reg⟩ := coverCoordinates hq hb y
    have hp : 0 < r / 5 := by linarith only [hr]
    have small : ∀ᶠ z in 𝓝 y, c z ∈ Metric.ball (c y) (r / 5) :=
      cc (Metric.ball_mem_nhds _ hp)
    have near := small.and li
    filter_upwards [near] with z hz
    change z ∉ S
    intro hzS
    apply hy
    have hcz : c z ∈ Metric.ball (c y) r := by
      rw [Metric.mem_ball]
      linarith only [hr, Metric.mem_ball.mp hz.1]
    have ti : Tendsto i (𝓝 (c z)) (𝓝 (i (c z))) := (reg _ hcz).1
    have hgz : ∀ᶠ t in 𝓝 (i (c z)), g t = 0 := by
      rw [hz.2]
      exact mem_interior_iff_mem_nhds.mp hzS
    have seed : ∀ᶠ u in 𝓝 (c z), (g ∘ i) u = 0 := ti.eventually hgz
    have whole : ∀ w ∈ Metric.ball (c y) (r / 5), (g ∘ i) w = 0 := by
      refine zeroOnSmallBall (c := c y) (r := r) (b ∘ q ∘ i) (g ∘ i)
        (fun u hu => (reg u hu).2) ?_ ?_ hz.1 seed
      · intro u
        by_cases h : i u ∈ A
        · exact Or.inl (g0 h)
        · exact Or.inr (g1 h)
      · intro u hu hbu
        have t : Tendsto i (𝓝 u) (𝓝 (i u)) := (reg u hu).1
        rcases hloc (i u) hbu with h | h
        · left
          filter_upwards [t h] with v hv
          exact g0 hv
        · right
          filter_upwards [t h] with v hv
          exact g1 hv
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [near] with t ht
    have hgt : g (i (c t)) = 0 := whole _ ht.1
    rw [ht.2] at hgt
    exact hgt
  intro y hy
  have hys : y ∈ S := fillConnectedSpace isOpen_interior hc hne y
  have hg : g y = 0 := interior_subset hys
  by_contra hn
  exact mul_ne_zero hy hy ((g1 hn).symm.trans hg)

/-- An inverse germ for the original map gives an open image germ for its lift. -/
private lemma liftedRangeNeighborhood (hq : IsCoveringMap q) {n : ℕ}
    {F : Space n → H} (L : ContinuousMap (Space n) Y)
    (hL : ∀ x, q (L x) = F x) (x : Space n)
    (hi : HasHolomorphicInverseAt (Space n) E F x) :
    Set.range L ∈ 𝓝 (L x) := by
  obtain ⟨s, hs, ls, rs⟩ := hi
  obtain ⟨i, _, li, _⟩ := coverInverseGerm hq (L x)
  have sx : s (F x) = x := ls.self_of_nhds
  have ts : Tendsto s (𝓝 (F x)) (𝓝 (s (F x))) := hs.continuousAt
  rw [sx] at ts
  have tl : Tendsto L (𝓝 x) (𝓝 (L x)) := L.continuous.continuousAt
  have tq : Tendsto q (𝓝 (L x)) (𝓝 (F x)) := by
    rw [← hL x]
    exact hq.continuous.continuousAt
  have h : ∀ᶠ z in 𝓝 (F x), i (q (L (s z))) = L (s z) :=
    ts.eventually (tl.eventually li)
  filter_upwards [li, tq.eventually h, tq.eventually rs] with z hz hz' hz''
  refine ⟨s (q z), ?_⟩
  rw [← hz', hL, hz'', hz]

end Charts

private lemma compactChartNeighborhood (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {H : Type*} [TopologicalSpace H] [ChartedSpace E H]
    {x : H} {U : Set H} (ho : IsOpen U) (hx : x ∈ U) :
    ∃ K : Set H, K ∈ 𝓝 x ∧ IsCompact K ∧ K ⊆ U := by
  letI : ProperSpace E := FiniteDimensional.proper ℂ E
  let a := chartAt E x
  have ax : x ∈ a.source := mem_chart_source E x
  have atx : a x ∈ a.target := a.map_source ax
  have ta : Tendsto a.symm (𝓝 (a x)) (𝓝 (a.symm (a x))) :=
    a.symm.continuousAt atx
  rw [a.left_inv ax] at ta
  have hu : a.target ∩ a.symm ⁻¹' U ∈ 𝓝 (a x) :=
    inter_mem (a.open_target.mem_nhds atx) (ta (ho.mem_nhds hx))
  obtain ⟨r, hr, hs⟩ := Metric.mem_nhds_iff.mp hu
  let D := Metric.closedBall (a x) (r / 2)
  have hd : D ⊆ a.target ∩ a.symm ⁻¹' U := by
    intro v hv
    apply hs
    exact Metric.mem_ball.mpr (lt_of_le_of_lt (Metric.mem_closedBall.mp hv)
      (half_lt_self hr))
  refine ⟨a.symm '' D, ?_, ?_, ?_⟩
  · have hD : D ∈ 𝓝 (a x) := Metric.closedBall_mem_nhds _ (half_pos hr)
    filter_upwards [a.open_source.mem_nhds ax, a.continuousAt ax hD] with z hz hz'
    exact ⟨a z, hz', a.left_inv hz⟩
  · have hD : IsCompact D := isCompact_closedBall _ _
    apply hD.image_of_continuousOn
    intro v hv
    exact (a.symm.continuousAt (hd hv).1).continuousWithinAt
  · rintro _ ⟨v, hv, rfl⟩
    exact (hd hv).2

/-- Two loops with the same lifted endpoint have homotopic lifts by simple
connectedness. Projecting the homotopy proves injectivity of endpoint lifting. -/
private lemma finiteFundamentalGroupOfCover
    {G H : Type*} [Group G] [TopologicalSpace G] [SimplyConnectedSpace G]
    [Group H] [TopologicalSpace H] (q : G →* H) (hq : IsCoveringMap q)
    (hk : Finite q.ker) : Finite (FundamentalGroup H 1) := by
  let e : ↥(q ⁻¹' {(1 : H)}) := ⟨1, map_one q⟩
  let f : ContinuousMap G H := ⟨q, hq.continuous⟩
  let endpoint : Path.Homotopic.Quotient (1 : H) 1 → ↥(q ⁻¹' {(1 : H)}) :=
    fun γ => hq.monodromy γ e
  have project (u : Path (1 : H) 1) :
      f.comp (hq.liftPath u e (u.source.trans e.2.symm)) = u.toContinuousMap := by
    apply ContinuousMap.ext
    intro t
    exact congr($(hq.liftPath_lifts ..) t)
  have hinj : Injective endpoint := by
    intro γ δ h
    obtain ⟨u⟩ := γ
    obtain ⟨v⟩ := δ
    let A := hq.liftPath u e (u.source.trans e.2.symm)
    let B := hq.liftPath v e (v.source.trans e.2.symm)
    have hab : A 1 = B 1 := congrArg Subtype.val h
    let P : Path (e : G) (A 1) := ⟨A, hq.liftPath_zero .., rfl⟩
    let Q : Path (e : G) (A 1) := ⟨B, hq.liftPath_zero .., hab.symm⟩
    have hom : ContinuousMap.HomotopicRel (f.comp A) (f.comp B) {0, 1} :=
      ContinuousMap.HomotopicRel.comp_continuousMap
        (SimplyConnectedSpace.paths_homotopic P Q) f
    have hu : f.comp A = u.toContinuousMap := project u
    have hv : f.comp B = v.toContinuousMap := project v
    rw [hu, hv] at hom
    change Path.Homotopic.Quotient.mk u = Path.Homotopic.Quotient.mk v
    rw [Path.Homotopic.Quotient.eq]
    exact hom
  letI : Finite ↥(q ⁻¹' {(1 : H)}) := hk
  refine Finite.of_injective (fun γ : FundamentalGroup H 1 => endpoint γ.asHom) ?_
  intro γ δ h
  ext : 1
  exact hinj h

/-- A polynomial composite with invertible differential forces the kernel of
every universal covering homomorphism and the fundamental group to be finite.
Only the topological covering and simple connectedness of its source are needed. -/
theorem finiteCoverFromPolynomialComposite
    {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] {H : Type*} [TopologicalSpace H] [ChartedSpace E H]
    [Group H] [T2Space H] [ConnectedSpace H] [LieGroup 𝓘(ℂ,E) ⊤ H]
    (hdim : Module.finrank ℂ E = n)
    (F : Space n → H) (p : H → Space n)
    (hF : ContMDiff 𝓘(ℂ,Space n) 𝓘(ℂ,E) ⊤ F)
    (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,Space n) ⊤ p)
    (hpoly : ∃ Q : Fin n → MvPolynomial (Fin n) ℂ,
      ∀ x : Space n, ∀ i : Fin n, p (F x) i = MvPolynomial.eval x (Q i))
    (h0 : ∃ L : Space n ≃L[ℂ] Space n,
      HasFDerivAt (p ∘ F) (L : Space n →L[ℂ] Space n) 0)
    {G : Type*} [Group G] [TopologicalSpace G] [SimplyConnectedSpace G]
    (q : G →* H) (hq : IsCoveringMap q) :
    Finite q.ker ∧ Finite (FundamentalGroup H 1) := by
  classical
  obtain ⟨b, hb, hU, _, hne, hproper, hinv, hfin⟩ :=
    existsProperPolynomialRestriction hdim F p hF hp hpoly h0
  let U : Set H := {g | b g ≠ 0}
  obtain ⟨a, ha⟩ := hne
  letI : T2Space G := coverHausdorff hq
  obtain ⟨e, he⟩ := coverSurjective hq (F a)
  let f : ContinuousMap (Space n) H := ⟨F, hF.continuous⟩
  obtain ⟨L, ⟨_, hlift⟩, _⟩ := hq.existsUnique_continuousMap_lifts f a e he
  have hL (x : Space n) : q (L x) = F x := congrFun hlift x
  have hop (x : Space n) (hx : F x ∈ U) : Set.range L ∈ 𝓝 (L x) :=
    liftedRangeNeighborhood hq L hL x (hinv x hx)
  have hloc : ∀ y : G, b (q y) ≠ 0 →
      Set.range L ∈ 𝓝 y ∨ (Set.range L)ᶜ ∈ 𝓝 y := by
    intro y hy
    by_cases him : y ∈ Set.range L
    · left
      obtain ⟨x, rfl⟩ := him
      apply hop x
      change b (F x) ≠ 0
      rwa [hL x] at hy
    · right
      obtain ⟨K, hN, hK, hsub⟩ :=
        compactChartNeighborhood E (x := q y) hU hy
      have hclosed : IsClosed (L '' (F ⁻¹' K)) :=
        ((hproper K hK hsub).image L.continuous).isClosed
      have hout : y ∈ (L '' (F ⁻¹' K))ᶜ := by
        rintro ⟨x, _, hx⟩
        exact him ⟨x, hx⟩
      have near : ∀ᶠ z in 𝓝 y, q z ∈ K := hq.continuous.continuousAt hN
      filter_upwards [hclosed.isOpen_compl.mem_nhds hout, near] with z hz hqz
      rintro ⟨x, rfl⟩
      apply hz
      refine ⟨x, ?_, rfl⟩
      change F x ∈ K
      rw [← hL x]
      exact hqz
  have hit := containsNonvanishingLocus hq hb (Set.range L) hloc
    ⟨L a, hop a ha⟩
  have hk : Finite q.ker := by
    have hsub : (q.ker : Set G) ⊆
        (fun x => L x * (L a)⁻¹) '' (F ⁻¹' {F a}) := by
      intro k hker
      have hk1 : q k = 1 := hker
      have hka : q (k * L a) = F a := by rw [map_mul, hk1, one_mul, hL]
      have hr : k * L a ∈ Set.range L := by
        apply hit
        rw [hka]
        exact ha
      obtain ⟨x, hx⟩ := hr
      refine ⟨x, ?_, ?_⟩
      · change F x = F a
        rw [← hL x, hx, hka]
      · change L x * (L a)⁻¹ = k
        rw [hx, mul_assoc, mul_inv_cancel, mul_one]
    have hset : (q.ker : Set G).Finite :=
      ((hfin (F a) ha).image (fun x => L x * (L a)⁻¹)).subset hsub
    letI : Fintype q.ker := hset.fintype
    infer_instance
  exact ⟨hk, finiteFundamentalGroupOfCover q hq hk⟩

end ComplexFiberBundle.Algebra.LieGroups
