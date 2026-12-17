import Mathlib.Analysis.Complex.Liouville
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import ComplexFiberBundle.Geometry.AssociatedBundles.FiniteOrbitDifferentialTest
import ComplexFiberBundle.Geometry.AssociatedBundles.ActionKernelCosetCoordinates

/-
Li–Sheng, Holomorphic connections, Corollary 3.2, source line 1106.
This is the quotient Lie group step in the effective reduction `EffectiveQuotientInfinitesimalAction`.
The model of the quotient is the transverse factor of the product chart
in `ActionKernelCosetCoordinates`. The differential calculation uses `FiniteOrbitDifferentialTest` for both actions, where
the orbit differentials are identified with differentiation along the
exponential curves. Countability is inherited whenever G is second countable.
-/

noncomputable section

open Set Filter Topology TopologicalSpace
open scoped Manifold ContDiff Topology

namespace NzLean.HolomorphicConnections

open OrbitTest CosetChart

namespace QuotientCharts

section Regularity

open Metric

/-- The one-variable Cauchy estimate applied to the remainder after
linearization gives continuity of the complex Fréchet derivative. -/
private theorem complexC1 {P F : Type*}
    [NormedAddCommGroup P] [NormedSpace ℂ P]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {s : Set P} {f : P → F} (ho : IsOpen s)
    (hd : ∀ z ∈ s, DifferentiableAt ℂ f z) : ContDiffOn ℂ 1 f s := by
  have dc : ContinuousOn (fderiv ℂ f) s := by
    intro x hx
    apply ContinuousAt.continuousWithinAt
    rw [Metric.continuousAt_iff]
    intro ε hε
    have hq : 0 < ε / 4 := by positivity
    have small : ∀ᶠ z in 𝓝 x,
        ‖f z - f x - fderiv ℂ f x (z - x)‖ ≤ ε / 4 * ‖z - x‖ :=
      (hd x hx).hasFDerivAt.isLittleO.bound hq
    have near : {z | z ∈ s ∧
        ‖f z - f x - fderiv ℂ f x (z - x)‖ ≤ ε / 4 * ‖z - x‖} ∈ 𝓝 x :=
      inter_mem (ho.mem_nhds hx) small
    obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp near
    refine ⟨δ / 2, half_pos hδ, ?_⟩
    intro y hy
    by_cases he : y = x
    · subst y
      simpa using hε
    have hr : 0 < dist y x := dist_pos.mpr he
    rw [dist_eq_norm]
    apply lt_of_le_of_lt _ (half_lt_self hε)
    apply ContinuousLinearMap.opNorm_le_bound _ (half_pos hε).le
    intro v
    by_cases hv : v = 0
    · simp [hv]
    have hp : 0 < ‖v‖ := norm_pos_iff.mpr hv
    let R := dist y x / ‖v‖
    have hR : 0 < R := div_pos hr hp
    let L : ℂ → P := fun z => y + z • v
    let K : ℂ → F := fun z => f (L z) - f x - fderiv ℂ f x (L z - x)
    have hL (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) R) :
        dist (L z) x ≤ 2 * dist y x := by
      have hz' : ‖z‖ ≤ R := by
        simpa only [mem_closedBall, dist_zero_right] using hz
      have hvz : ‖z‖ * ‖v‖ ≤ dist y x := (le_div_iff₀ hp).mp hz'
      calc
        dist (L z) x ≤ dist (L z) y + dist y x := dist_triangle _ _ _
        _ = ‖z‖ * ‖v‖ + dist y x := by
          simp only [L, dist_eq_norm, add_sub_cancel_left, norm_smul]
        _ ≤ dist y x + dist y x := add_le_add hvz le_rfl
        _ = 2 * dist y x := (two_mul _).symm
    have hb (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) R) :
        L z ∈ s ∧ ‖K z‖ ≤ ε / 4 * ‖L z - x‖ := by
      have hmem : L z ∈ ball x δ :=
        mem_ball.mpr ((hL z hz).trans_lt (by linarith))
      exact hsub hmem
    have dl (z : ℂ) : HasDerivAt L v z := by
      simpa only [L, one_smul] using
        (((hasDerivAt_id' z).smul_const v).const_add y)
    have dk (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) R) :
        HasDerivAt K ((fderiv ℂ f (L z) - fderiv ℂ f x) v) z := by
      exact (((hd (L z) (hb z hz).1).hasFDerivAt.comp_hasDerivAt z
        (dl z)).sub_const (f x)).sub
          ((fderiv ℂ f x).hasFDerivAt.comp_hasDerivAt z ((dl z).sub_const x))
    have hdisk : DifferentiableOn ℂ K (closedBall (0 : ℂ) R) :=
      fun z hz => (dk z hz).differentiableAt.differentiableWithinAt
    have hsp : ∀ z ∈ sphere (0 : ℂ) R, ‖K z‖ ≤ ε / 2 * dist y x := by
      intro z hz
      have hz' : z ∈ closedBall (0 : ℂ) R :=
        mem_closedBall.mpr (mem_sphere.mp hz).le
      calc
        ‖K z‖ ≤ ε / 4 * ‖L z - x‖ := (hb z hz').2
        _ = ε / 4 * dist (L z) x := by rw [dist_eq_norm]
        _ ≤ ε / 4 * (2 * dist y x) :=
          mul_le_mul_of_nonneg_left (hL z hz') hq.le
        _ = ε / 2 * dist y x := by ring
    have hc : ‖deriv K 0‖ ≤ (ε / 2 * dist y x) / R := by
      apply Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
      all_goals
        first
        | assumption
        | exact ⟨hdisk.mono ball_subset_closedBall,
            hdisk.continuousOn.mono
              (closure_minimal ball_subset_closedBall isClosed_closedBall)⟩
    have h0 : L 0 = y := by simp [L]
    rw [(dk 0 (mem_closedBall_self hR.le)).deriv, h0] at hc
    refine hc.trans ((div_le_iff₀ hR).mpr ?_)
    have hmul : R * ‖v‖ = dist y x := div_mul_cancel₀ _ hp.ne'
    rw [mul_assoc, mul_comm ‖v‖ R, hmul]
  have df : DifferentiableOn ℂ f s :=
    fun x hx => (hd x hx).differentiableWithinAt
  apply (contDiffOn_succ_iff_fderiv_of_isOpen (n := 0) ho).mpr
  simp [df, contDiffOn_zero, dc]

end Regularity

section Maps

variable {E V F P X Y Z : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [NormedAddCommGroup P] [NormedSpace ℂ P]
  [TopologicalSpace X] [ChartedSpace E X]
  [TopologicalSpace Y] [ChartedSpace V Y]
  [TopologicalSpace Z] [ChartedSpace F Z]

private theorem fixedPlot (x : X) (p : P) :
    InChart E (fun _ : P => x) p := by
  refine ⟨continuousAt_const, ?_⟩
  change DifferentiableAt ℂ (fun _ : P => coord E x x) p
  exact differentiableAt_const _

private theorem zeroPlot (x : X) : InChart E (uncoord E x) 0 := by
  constructor
  · change Tendsto (uncoord E x) (𝓝 0) (𝓝 (uncoord E x 0))
    rw [uncoord_zero]
    exact uncoord_tendsto E x
  · rw [uncoord_zero]
    apply (differentiableAt_id : DifferentiableAt ℂ (id : E → E) 0).congr_of_eventuallyEq
    filter_upwards [coord_uncoord E x] with t ht
    change coord E x (uncoord E x t) = t at ht
    simp only [Function.comp_apply, id, ht]

private theorem pullPlot {p : P} {g : P → V} {f : V → X}
    (hf : InChart E f (g p)) (hg : DifferentiableAt ℂ g p) :
    InChart E (fun t => f (g t)) p :=
  ⟨hf.1.comp hg.continuousAt, hf.2.comp p hg⟩

private theorem plotOut {p : P} {r : P → X} {u : X → V}
    (hr : InChart E r p)
    (hu : DifferentiableAt ℂ (u ∘ uncoord E (r p)) 0) :
    DifferentiableAt ℂ (u ∘ r) p := by
  have h0 : (coord E (r p) ∘ r) p = 0 := sub_self _
  have hd : DifferentiableAt ℂ (u ∘ uncoord E (r p))
      ((coord E (r p) ∘ r) p) := by
    rw [h0]
    exact hu
  apply (hd.comp p hr.2).congr_of_eventuallyEq
  have he : ∀ᶠ t in 𝓝 p, r t ∈ (chartAt E (r p)).source :=
    hr.1 ((chartAt E (r p)).open_source.mem_nhds (mem_chart_source E (r p)))
  filter_upwards [he] with t ht
  simp only [Function.comp_apply, uncoord_coord E (r p) ht]

private theorem pushPlot {p : P} {r : P → X} {f : X → Y}
    (hr : InChart E r p) (hc : ContinuousAt f (r p))
    (hd : DifferentiableAt ℂ (localMap E V f (r p)) 0) :
    InChart V (fun t => f (r t)) p :=
  ⟨hc.comp hr.1,
    plotOut (u := fun a => coord V (f (r p)) (f a)) hr hd⟩

private theorem mapPlot {p : P} {r : P → X} {f : X → Y}
    (hf : ChartDiff E V f) (hr : InChart E r p) :
    InChart V (fun t => f (r t)) p :=
  pushPlot hr hf.1.continuousAt (hf.2 _)

private theorem plotCongr {p : P} {r s : P → X}
    (hr : InChart E r p) (he : s =ᶠ[𝓝 p] r) : InChart E s p := by
  constructor
  · apply hr.1.congr
    filter_upwards [he] with t ht
    simp only [ht]
  · rw [he.eq_of_nhds]
    apply hr.2.congr_of_eventuallyEq
    filter_upwards [he] with t ht
    simp only [Function.comp_apply, ht]

private theorem pairPlot {p : P} {r : P → X} {s : P → Y} {m : X → Y → Z}
    (hm : HolomorphicPair E V F m)
    (hr : InChart E r p) (hs : InChart V s p) :
    InChart F (fun t => m (r t) (s t)) p := by
  have hct : ContinuousAt (fun t => (r t, s t)) p := hr.1.prodMk hs.1
  refine ⟨hm.1.continuousAt.comp hct, ?_⟩
  obtain ⟨U, ho, h0, hd⟩ := hm.2 (r p) (s p)
  let k : P → E × V := fun t => (coord E (r p) (r t), coord V (s p) (s t))
  have dk : DifferentiableAt ℂ k p := hr.2.prodMk hs.2
  have hk : k p ∈ U := by
    have e : k p = (0, 0) := Prod.ext (sub_self _) (sub_self _)
    rw [e]
    exact h0
  apply ((hd.differentiableAt (ho.mem_nhds hk)).comp p dk).congr_of_eventuallyEq
  have he : ∀ᶠ t in 𝓝 p, r t ∈ (chartAt E (r p)).source :=
    hr.1 ((chartAt E (r p)).open_source.mem_nhds (mem_chart_source E (r p)))
  have hv : ∀ᶠ t in 𝓝 p, s t ∈ (chartAt V (s p)).source :=
    hs.1 ((chartAt V (s p)).open_source.mem_nhds (mem_chart_source V (s p)))
  filter_upwards [he, hv] with t ht hu
  simp only [Function.comp_apply, jointCoords, k,
    uncoord_coord E (r p) ht, uncoord_coord V (s p) hu]

private theorem derivativeCongr {x : X} {f g : X → Y}
    (he : f =ᶠ[𝓝 x] g) : chartD E V f x = chartD E V g x := by
  have eq : localMap E V f x =ᶠ[𝓝 (0 : E)] localMap E V g x := by
    filter_upwards [(uncoord_tendsto E x).eventually he] with t ht
    change f (uncoord E x t) = g (uncoord E x t) at ht
    simp only [localMap, he.eq_of_nhds, ht]
  unfold chartD
  rw [eq.fderiv_eq]

private theorem composeD {x : X} {f : X → Y} {g : Y → Z}
    (hc : ContinuousAt f x)
    (hf : DifferentiableAt ℂ (localMap E V f x) 0)
    (hg : DifferentiableAt ℂ (localMap V F g (f x)) 0) :
    chartD E F (g ∘ f) x =
      (chartD V F g (f x)).comp (chartD E V f x) := by
  have ht : Tendsto (fun t => f (uncoord E x t)) (𝓝 0) (𝓝 (f x)) :=
    hc.tendsto.comp (uncoord_tendsto E x)
  have eq : localMap E F (g ∘ f) x =ᶠ[𝓝 (0 : E)]
      localMap V F g (f x) ∘ localMap E V f x := by
    have hn : ∀ᶠ t in 𝓝 (0 : E),
        f (uncoord E x t) ∈ (chartAt V (f x)).source :=
      ht ((chartAt V (f x)).open_source.mem_nhds (mem_chart_source V (f x)))
    filter_upwards [hn] with t h
    simp only [localMap, Function.comp_apply, uncoord_coord V (f x) h]
  have hg' : DifferentiableAt ℂ (localMap V F g (f x))
      (localMap E V f x 0) := by
    rw [localMap_zero]
    exact hg
  unfold chartD
  rw [eq.fderiv_eq, fderiv_comp (0 : E) hg' hf, localMap_zero]
  rfl

private theorem orbitAt {m : X → Y → Y} (hm : HolomorphicPair E V V m)
    (x : X) (y : Y) :
    DifferentiableAt ℂ (localMap E V (fun a => m a y) x) 0 := by
  have h := (pairPlot hm (zeroPlot (E := E) x)
    (fixedPlot (E := V) y (0 : E))).2
  change DifferentiableAt ℂ (fun t => coord V (m (uncoord E x 0) y)
    (m (uncoord E x t) y)) 0 at h
  rw [uncoord_zero] at h
  exact h

private theorem transition [IsManifold 𝓘(ℂ, E) 1 X]
    {e e' : OpenPartialHomeomorph X E}
    (he : e ∈ atlas E X) (he' : e' ∈ atlas E X)
    {u : E} (hu : u ∈ e.target) (hv : e.symm u ∈ e'.source) :
    DifferentiableAt ℂ (fun z => e' (e.symm z)) u := by
  let d := e.symm.trans e'
  have h := ((contDiffGroupoid 1 𝓘(ℂ, E)).compatible he he').1
  change ContDiffOn ℂ 1 d (d.source ∩ Set.range (id : E → E)) at h
  rw [Set.range_id, Set.inter_univ] at h
  have hm : u ∈ d.source := ⟨hu, hv⟩
  exact (h.contDiffAt (d.open_source.mem_nhds hm)).differentiableAt (by simp)

private theorem readPlot [IsManifold 𝓘(ℂ, E) 1 X]
    {r : P → X} {p : P} {e : OpenPartialHomeomorph X E}
    (hr : InChart E r p) (he : e ∈ atlas E X) (hm : r p ∈ e.source) :
    DifferentiableAt ℂ (e ∘ r) p := by
  apply plotOut hr
  let a := chartAt E (r p)
  have ha : a.symm (a (r p)) ∈ e.source := by
    rw [a.left_inv (mem_chart_source E (r p))]
    exact hm
  have ht := transition (chart_mem_atlas E (r p)) he
    (a.map_source (mem_chart_source E (r p))) ha
  have hd : DifferentiableAt ℂ (fun z => e (a.symm z))
      ((0 : E) + a (r p)) := by
    rw [zero_add]
    exact ht
  have dk : DifferentiableAt ℂ (fun z : E => z + a (r p)) 0 :=
    differentiableAt_id.add_const _
  change DifferentiableAt ℂ
    ((fun z : E => e (a.symm z)) ∘ (fun z : E => z + a (r p))) (0 : E)
  exact hd.comp (0 : E) dk

private theorem uncoordNear [IsManifold 𝓘(ℂ, E) 1 X] (x : X) :
    ∀ᶠ u in 𝓝 (0 : E), InChart E (uncoord E x) u := by
  let e := chartAt E x
  let k : E → E := fun t => t + e x
  have hk : Continuous k := continuous_id.add continuous_const
  have h0 : k 0 ∈ e.target := by
    change (0 : E) + e x ∈ e.target
    rw [zero_add]
    exact e.map_source (mem_chart_source E x)
  have ht : ∀ᶠ u in 𝓝 (0 : E), k u ∈ e.target :=
    hk.continuousAt (e.open_target.mem_nhds h0)
  filter_upwards [ht] with u hu
  let y := e.symm (k u)
  have h := transition (chart_mem_atlas E x) (chart_mem_atlas E y)
    hu (mem_chart_source E y)
  have dk : DifferentiableAt ℂ k u := differentiableAt_id.add_const _
  exact ⟨(e.symm.continuousAt hu).comp hk.continuousAt,
    (h.comp u dk).sub_const (chartAt E y y)⟩

omit [NormedSpace ℂ E] in
private theorem coordAt (x : X) : ContinuousAt (coord E x) x :=
  ((chartAt E x).continuousAt (mem_chart_source E x)).sub continuousAt_const

/-- Testing with the two inverse charts turns pointwise composition of
holomorphic parametrizations into joint holomorphy on an open set. -/
private theorem pairFromPlots
    [IsManifold 𝓘(ℂ, E) 1 X] [IsManifold 𝓘(ℂ, V) 1 Y]
    [IsManifold 𝓘(ℂ, F) 1 Z] {m : X → Y → Z}
    (h : ∀ (r : E × V → X) (s : E × V → Y) (p : E × V),
      InChart E r p → InChart V s p →
        InChart F (fun t => m (r t) (s t)) p) :
    HolomorphicPair E V F m := by
  have near (x : X) (y : Y) :
      ∀ᶠ p in 𝓝 ((0 : E), (0 : V)), InChart F
        (fun t : E × V => m (uncoord E x t.1) (uncoord V y t.2)) p := by
    have h₁ : Tendsto (Prod.fst : E × V → E)
        (𝓝 ((0 : E), (0 : V))) (𝓝 0) := continuous_fst.continuousAt
    have h₂ : Tendsto (Prod.snd : E × V → V)
        (𝓝 ((0 : E), (0 : V))) (𝓝 0) := continuous_snd.continuousAt
    filter_upwards [h₁.eventually (uncoordNear (E := E) x),
      h₂.eventually (uncoordNear (E := V) y)] with p hp hq
    exact h (fun t => uncoord E x t.1) (fun t => uncoord V y t.2) p
      (pullPlot (g := Prod.fst) (p := p) hp
        (ContinuousLinearMap.fst ℂ E V).differentiableAt)
      (pullPlot (g := Prod.snd) (p := p) hq
        (ContinuousLinearMap.snd ℂ E V).differentiableAt)
  constructor
  · apply continuous_iff_continuousAt.mpr
    rintro ⟨x, y⟩
    let f : E × V → Z := fun t => m (uncoord E x t.1) (uncoord V y t.2)
    let k : X × Y → E × V := fun t => (coord E x t.1, coord V y t.2)
    have h₁ : ContinuousAt (Prod.fst : X × Y → X) (x, y) :=
      continuous_fst.continuousAt
    have h₂ : ContinuousAt (Prod.snd : X × Y → Y) (x, y) :=
      continuous_snd.continuousAt
    have hxk : ContinuousAt (coord E x ∘ (Prod.fst : X × Y → X)) (x, y) :=
      (coordAt (E := E) x).comp h₁
    have hyk : ContinuousAt (coord V y ∘ (Prod.snd : X × Y → Y)) (x, y) :=
      (coordAt (E := V) y).comp h₂
    have hprod := hxk.prodMk hyk
    have hk : ContinuousAt k (x, y) := hprod
    have h0 : k (x, y) = (0, 0) := Prod.ext (sub_self _) (sub_self _)
    have hf : ContinuousAt f (k (x, y)) := by
      rw [h0]
      exact (near x y).self_of_nhds.1
    apply (hf.comp hk).congr
    have hx : ∀ᶠ t in 𝓝 (x, y), t.1 ∈ (chartAt E x).source :=
      h₁ ((chartAt E x).open_source.mem_nhds (mem_chart_source E x))
    have hy : ∀ᶠ t in 𝓝 (x, y), t.2 ∈ (chartAt V y).source :=
      h₂ ((chartAt V y).open_source.mem_nhds (mem_chart_source V y))
    filter_upwards [hx, hy] with t ht hu
    simp only [Function.comp_apply, f, k,
      uncoord_coord E x ht, uncoord_coord V y hu]
  · intro x y
    let f : E × V → Z := fun t => m (uncoord E x t.1) (uncoord V y t.2)
    have hf : ContinuousAt f (0, 0) := (near x y).self_of_nhds.1
    have hm : f (0, 0) ∈ (chartAt F (m x y)).source := by
      simp only [f, uncoord_zero]
      exact mem_chart_source F _
    have hn : ∀ᶠ t in 𝓝 ((0 : E), (0 : V)),
        f t ∈ (chartAt F (m x y)).source :=
      hf ((chartAt F (m x y)).open_source.mem_nhds hm)
    have he : ∀ᶠ t in 𝓝 ((0 : E), (0 : V)),
        DifferentiableAt ℂ (jointCoords E V F m x y) t := by
      filter_upwards [near x y, hn] with t ht hu
      exact (readPlot ht (chart_mem_atlas F (m x y)) hu).sub_const
        (chartAt F (m x y) (m x y))
    obtain ⟨U, hU, ho, h0⟩ := mem_nhds_iff.mp he
    refine ⟨U, ho, h0, ?_⟩
    intro t ht
    have hd : DifferentiableAt ℂ (jointCoords E V F m x y) t := hU ht
    exact hd.differentiableWithinAt

end Maps

section Algebra

private theorem eqInv {H : Type*} [Group H] (a b : H) :
    a = b ↔ a⁻¹ * b = 1 := by
  constructor
  · rintro rfl
    exact inv_mul_cancel _
  · intro h
    calc
      a = a * 1 := (mul_one a).symm
      _ = a * (a⁻¹ * b) := congrArg (fun z => a * z) h.symm
      _ = b := mul_inv_cancel_left _ _

private theorem cosets {G Q : Type*} [Group G] [Group Q]
    (q : G →* Q) {N : Subgroup G} (hk : q.ker = N) (a b : G) :
    q a = q b ↔ leftCoset N a = leftCoset N b := by
  have mem (g z : G) : z ∈ leftCoset N g ↔ q g = q z := by
    change g⁻¹ * z ∈ N ↔ _
    rw [← hk]
    change q (g⁻¹ * z) = 1 ↔ _
    rw [map_mul, map_inv]
    exact (eqInv _ _).symm
  constructor
  · intro h
    apply Set.ext
    intro z
    rw [mem, mem, h]
  · intro h
    have hb : b ∈ leftCoset N b := (mem b b).mpr rfl
    rw [← h] at hb
    exact (mem a b).mp hb

/-- Openness follows by saturating open sets by right translations.
Closedness of the kernel gives a closed diagonal in the quotient. -/
private theorem quotientFacts {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (N : Subgroup G) [N.Normal]
    (hN : IsClosed (N : Set G)) :
    let q := QuotientGroup.mk' N
    q.ker = N ∧ Continuous q ∧ IsOpenMap q ∧ Function.Surjective q ∧
      T2Space (G ⧸ N) ∧
      (SecondCountableTopology G → SecondCountableTopology (G ⧸ N)) := by
  let q := QuotientGroup.mk' N
  have hk : q.ker = N := by
    change (QuotientGroup.mk' N).ker = N
    rw [QuotientGroup.ker_mk']
  have hs : Function.Surjective q := QuotientGroup.mk'_surjective N
  have hc : Continuous q := by
    rw [continuous_def]
    intro U hU
    exact hU
  have ho : IsOpenMap q := by
    intro U hU
    change IsOpen (q ⁻¹' (q '' U))
    apply isOpen_iff_mem_nhds.mpr
    intro a ha
    obtain ⟨b, hb, he⟩ := ha
    let n := a⁻¹ * b
    have hn : q n = 1 := by
      change q (a⁻¹ * b) = 1
      rw [map_mul, map_inv, he, inv_mul_cancel]
    have hbn : a * n ∈ U := by
      change a * (a⁻¹ * b) ∈ U
      rwa [mul_inv_cancel_left]
    have ht : Continuous (fun t : G => t * n) := continuous_id.mul continuous_const
    have hm : ∀ᶠ t in 𝓝 a, t * n ∈ U := ht.continuousAt (hU.mem_nhds hbn)
    filter_upwards [hm] with t h
    exact ⟨t * n, h, by rw [map_mul, hn, mul_one]⟩
  have h1 : IsClosed ({1} : Set (G ⧸ N)) := by
    rw [← isOpen_compl_iff]
    change IsOpen (q ⁻¹' (({1} : Set (G ⧸ N))ᶜ))
    have he : q ⁻¹' ({1} : Set (G ⧸ N)) = (N : Set G) := by
      change (q.ker : Set G) = _
      rw [hk]
    rw [Set.preimage_compl, he]
    exact hN.isOpen_compl
  have h2 : T2Space (G ⧸ N) := by
    apply t2_iff_isClosed_diagonal.mpr
    have he : Set.diagonal (G ⧸ N) =
        (fun p : (G ⧸ N) × (G ⧸ N) => p.1⁻¹ * p.2) ⁻¹' {1} := by
      apply Set.ext
      intro p
      exact eqInv p.1 p.2
    rw [he]
    exact h1.preimage (continuous_fst.inv.mul continuous_snd)
  refine ⟨hk, hc, ho, hs, h2, ?_⟩
  intro hcount
  let _ : SecondCountableTopology G := hcount
  infer_instance

private theorem actionOfKernel {G Q Y : Type*} [Group G] [Group Q]
    [MulAction G Y] (q : G →* Q) (hs : Function.Surjective q)
    (hk : q.ker = ineffective G Y) :
    ∃ a : MulAction Q Y,
      letI : MulAction Q Y := a
      ∀ (g : G) (y : Y), q g • y = g • y := by
  classical
  let r : Q → G := fun z => (hs z).choose
  have hr (z : Q) : q (r z) = z := (hs z).choose_spec
  have rel (a b : G) (e : q a = q b) (y : Y) : a • y = b • y := by
    have hm : b⁻¹ * a ∈ ineffective G Y := by
      rw [← hk]
      change q (b⁻¹ * a) = 1
      rw [map_mul, map_inv, e, inv_mul_cancel]
    change ∀ z : Y, (b⁻¹ * a) • z = z at hm
    have h := hm y
    rw [mul_smul] at h
    exact (smul_inv_smul b (a • y)).symm.trans
      (congrArg (fun z : Y => b • z) h)
  let a : MulAction Q Y := {
    smul := fun z y => r z • y
    one_smul := by
      intro y
      change r 1 • y = y
      exact (rel (r 1) 1 ((hr 1).trans (map_one q).symm) y).trans (one_smul G y)
    mul_smul := by
      intro z w y
      change r (z * w) • y = r z • (r w • y)
      exact (rel (r (z * w)) (r z * r w)
        (by simp only [map_mul, hr]) y).trans (mul_smul _ _ _)
  }
  exact ⟨a, fun g y => rel (r (q g)) g (hr _) y⟩

end Algebra

/-- Holomorphic local sections through every point of the total space.
The functions are total representatives of their restrictions to U. -/
def LocalSections (E A : Type*)
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup A] [NormedSpace ℂ A]
    {G Q : Type*} [Group G] [TopologicalSpace G] [ChartedSpace E G]
    [Group Q] [TopologicalSpace Q] [ChartedSpace A Q] (q : G →* Q) : Prop :=
  ∀ g : G, ∃ (U : Set Q) (s : Q → G), IsOpen U ∧ q g ∈ U ∧ s (q g) = g ∧
    ∀ z ∈ U, q (s z) = z ∧ ContinuousAt s z ∧
      DifferentiableAt ℂ (localMap A E s z) 0

/-- The transverse coordinate and its zero-section extracted from the
product chart. All fields are constructed below from `ActionKernelCosetCoordinates`. -/
structure Slice (E A : Type*)
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup A] [NormedSpace ℂ A]
    {G Q : Type*} [Group G] [TopologicalSpace G] [ChartedSpace E G]
    [Group Q] (q : G →* Q) where
  W : Set G
  U : Set A
  u : G → A
  s : A → G
  openW : IsOpen W
  openU : IsOpen U
  one : 1 ∈ W
  u_one : u 1 = 0
  s_zero : s 0 = 1
  mapsU : ∀ w ∈ W, u w ∈ U
  mapsS : ∀ x ∈ U, s x ∈ W
  us : ∀ x ∈ U, u (s x) = x
  sep : ∀ w ∈ W, ∀ v ∈ W, q w = q v ↔ u w = u v
  ct : ∀ w ∈ W, ContinuousAt u w
  diff : ∀ w ∈ W, DifferentiableAt ℂ (u ∘ uncoord E w) 0
  sd : ∀ x ∈ U, InChart E s x

section Charting

variable {E A B G Q : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup A] [NormedSpace ℂ A]
  [NormedAddCommGroup B] [NormedSpace ℂ B]
  [Group G] [TopologicalSpace G] [ChartedSpace E G]
  [Group Q] {q : G →* Q}

private theorem makeSlice {W : Set G} {D : Set (A × B)}
    {c : G → A × B} {j : A × B → G}
    (h1 : (1 : G) ∈ W) (h0 : c 1 = 0) (h : BiChart E W D c j)
    (hsep : ∀ g ∈ W, ∀ k ∈ W, q g = q k ↔ (c g).1 = (c k).1) :
    Nonempty (Slice E A q) := by
  let U : Set A := {x | (x, (0 : B)) ∈ D}
  let u : G → A := fun g => (c g).1
  let s : A → G := fun x => j (x, 0)
  let T := W ∩ u ⁻¹' U
  have hU : IsOpen U := h.openD.preimage (continuous_id.prodMk continuous_const)
  have hct (g : G) (hg : g ∈ W) : ContinuousAt u g := (h.ct g hg).fst
  have hT : IsOpen T := by
    apply isOpen_iff_mem_nhds.mpr
    intro w hw
    exact inter_mem (h.openW.mem_nhds hw.1)
      ((hct w hw.1) (hU.mem_nhds hw.2))
  have hu1 : u 1 = 0 := congrArg Prod.fst h0
  have hU0 : (0 : A) ∈ U := by
    have ht := h.maps 1 h1
    rw [h0] at ht
    exact ht
  have hs0 : s 0 = 1 := by
    have ht := h.left 1 h1
    rw [h0] at ht
    exact ht
  have hus (x : A) (hx : x ∈ U) : u (s x) = x :=
    congrArg Prod.fst (h.right (x, 0) hx)
  have hs (x : A) (hx : x ∈ U) : s x ∈ T := by
    refine ⟨h.mapsInv (x, 0) hx, ?_⟩
    change u (s x) ∈ U
    rwa [hus x hx]
  have hsd (x : A) (hx : x ∈ U) : InChart E s x := by
    have dk : DifferentiableAt ℂ (fun z : A => (z, (0 : B))) x :=
      differentiableAt_id.prodMk (differentiableAt_const _)
    exact pullPlot (g := fun z : A => (z, (0 : B))) (f := j) (p := x)
      (h.back (x, 0) hx) dk
  have hbase : (1 : G) ∈ T := by
    refine ⟨h1, ?_⟩
    change u 1 ∈ U
    rwa [hu1]
  exact ⟨{
    W := T
    U := U
    u := u
    s := s
    openW := hT
    openU := hU
    one := hbase
    u_one := hu1
    s_zero := hs0
    mapsU := fun _ hw => hw.2
    mapsS := hs
    us := hus
    sep := fun g hg k hk => hsep g hg.1 k hk.1
    ct := fun g hg => hct g hg.1
    diff := fun g hg => (h.forward g hg.1).fst
    sd := hsd
  }⟩

namespace Slice

variable (S : Slice E A q)

/-- The open set q(aW). -/
def piece (a : G) : Set Q := (fun w => q (a * w)) '' S.W

/-- The coordinate is independent of the representative by `sep`. -/
def value (a : G) (z : Q) : A := by
  classical
  exact if h : ∃ w ∈ S.W, q (a * w) = z then S.u h.choose else 0

def lift (a : G) (x : A) : G := a * S.s x

theorem valueOn (a : G) {w : G} (hw : w ∈ S.W) :
    S.value a (q (a * w)) = S.u w := by
  classical
  have h : ∃ v ∈ S.W, q (a * v) = q (a * w) := ⟨w, hw, rfl⟩
  rw [value, dite_eq_left h]
  apply (S.sep h.choose h.choose_spec.1 w hw).mp
  have e : q a * q h.choose = q a * q w :=
    (map_mul q a h.choose).symm.trans
      (h.choose_spec.2.trans (map_mul q a w))
  exact mul_left_cancel e

theorem center (a : G) : q a ∈ S.piece a := by
  refine ⟨1, S.one, ?_⟩
  change q (a * 1) = q a
  rw [mul_one]

theorem valueCenter (a : G) : S.value a (q a) = 0 := by
  simpa only [mul_one, S.u_one] using S.valueOn a S.one

theorem valueMem (a : G) {z : Q} (hz : z ∈ S.piece a) :
    S.value a z ∈ S.U := by
  obtain ⟨w, hw, rfl⟩ := hz
  change S.value a (q (a * w)) ∈ S.U
  rw [S.valueOn a hw]
  exact S.mapsU w hw

theorem sectionEq (a : G) {z : Q} (hz : z ∈ S.piece a) :
    q (S.lift a (S.value a z)) = z := by
  obtain ⟨w, hw, rfl⟩ := hz
  have he : q (S.s (S.u w)) = q w :=
    (S.sep _ (S.mapsS _ (S.mapsU w hw)) w hw).mpr (S.us _ (S.mapsU w hw))
  change q (a * S.s (S.value a (q (a * w)))) = q (a * w)
  rw [S.valueOn a hw, map_mul, map_mul, he]

theorem liftPlot (hm : HolomorphicPair E E E (fun (a b : G) => a * b))
    (a : G) {x : A} (hx : x ∈ S.U) : InChart E (S.lift a) x := by
  have h := pairPlot (E := E) (V := E) (F := E) (p := x)
    (r := fun _ : A => a) (s := S.s) (m := fun (g k : G) => g * k)
    hm (fixedPlot (E := E) a x) (S.sd x hx)
  exact h

/-- Fix the correcting kernel element at p. Openness of W allows the
same element throughout a neighborhood of p. -/
theorem valueDiff {P : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P]
    (hm : HolomorphicPair E E E (fun (a b : G) => a * b))
    (a : G) {f : P → G} {p : P} (hf : InChart E f p)
    (hz : q (f p) ∈ S.piece a) :
    DifferentiableAt ℂ (fun t => S.value a (q (f t))) p := by
  obtain ⟨w, hw, he⟩ := hz
  change q (a * w) = q (f p) at he
  let n := (f p)⁻¹ * (a * w)
  have hn : q n = 1 := by
    change q ((f p)⁻¹ * (a * w)) = 1
    rw [map_mul, map_inv, he, inv_mul_cancel]
  let b : P → G := fun t => a⁻¹ * f t * n
  have eb : b p = w := by
    change (a⁻¹ * f p) * ((f p)⁻¹ * (a * w)) = w
    rw [mul_assoc, mul_inv_cancel_left, inv_mul_cancel_left]
  have hb : InChart E b p :=
    pairPlot hm (pairPlot hm (fixedPlot (E := E) (a⁻¹) p) hf)
      (fixedPlot (E := E) n p)
  have hmem : b p ∈ S.W := eb.symm ▸ hw
  have hnear : ∀ᶠ t in 𝓝 p, b t ∈ S.W := hb.1 (S.openW.mem_nhds hmem)
  have eq (t : P) : q (a * b t) = q (f t) := by
    change q (a * ((a⁻¹ * f t) * n)) = q (f t)
    rw [← mul_assoc, mul_inv_cancel_left, map_mul, hn, mul_one]
  apply (plotOut (u := S.u) hb (S.diff _ hmem)).congr_of_eventuallyEq
  filter_upwards [hnear] with t ht
  have e : S.value a (q (f t)) = S.u (b t) := by
    rw [← eq t, S.valueOn a ht]
  simp only [Function.comp_apply, e]

variable [TopologicalSpace Q] [IsTopologicalGroup G]

private theorem translateOpen (ho : IsOpenMap q) (a : G) :
    IsOpenMap (fun w : G => q (a * w)) :=
  ho.comp (Homeomorph.mulLeft a).isOpenMap

theorem valueContinuous (ho : IsOpenMap q) (a : G) {z : Q}
    (hz : z ∈ S.piece a) : ContinuousAt (S.value a) z := by
  obtain ⟨w, hw, rfl⟩ := hz
  change Tendsto (S.value a) (𝓝 (q (a * w))) (𝓝 (S.value a (q (a * w))))
  rw [S.valueOn a hw]
  intro V hV
  change S.value a ⁻¹' V ∈ 𝓝 (q (a * w))
  have hu : S.u ⁻¹' V ∈ 𝓝 w := S.ct w hw hV
  obtain ⟨B, hB, hBo, hwB⟩ := mem_nhds_iff.mp
    (inter_mem (S.openW.mem_nhds hw) hu)
  have hO : IsOpen ((fun t => q (a * t)) '' B) := translateOpen ho a B hBo
  refine mem_of_superset (hO.mem_nhds ⟨w, hwB, rfl⟩) ?_
  rintro _ ⟨t, ht, rfl⟩
  change S.value a (q (a * t)) ∈ V
  rw [S.valueOn a (hB ht).1]
  exact (hB ht).2

/-- The translated quotient chart with inverse x ↦ q(a s(x)). -/
def chart (hc : Continuous q) (ho : IsOpenMap q) (a : G) :
    OpenPartialHomeomorph Q A where
  toFun := S.value a
  invFun := fun x => q (S.lift a x)
  source := S.piece a
  target := S.U
  map_source' := by
    intro z hz
    exact S.valueMem a hz
  map_target' := by
    intro x hx
    exact ⟨S.s x, S.mapsS x hx, rfl⟩
  left_inv' := by
    intro z hz
    exact S.sectionEq a hz
  right_inv' := by
    intro x hx
    exact (S.valueOn a (S.mapsS x hx)).trans (S.us x hx)
  open_source := translateOpen ho a S.W S.openW
  open_target := S.openU
  continuousOn_toFun := by
    intro z hz
    exact (S.valueContinuous ho a hz).continuousWithinAt
  continuousOn_invFun := by
    intro x hx
    have ht : ContinuousAt (S.lift a) x :=
      continuousAt_const.mul (S.sd x hx).1
    exact (hc.continuousAt.comp ht).continuousWithinAt

end Slice

/-- Install all translated charts on the actual quotient topology. -/
private theorem buildAtlas [TopologicalSpace Q] [IsTopologicalGroup G]
    [CompleteSpace A] (S : Slice E A q)
    (hc : Continuous q) (ho : IsOpenMap q) (hs : Function.Surjective q)
    (hm : HolomorphicPair E E E (fun (a b : G) => a * b)) :
    ∃ C : ChartedSpace A Q,
      letI := C
      IsManifold 𝓘(ℂ, A) 1 Q ∧ ChartDiff E A q ∧ LocalSections E A q := by
  classical
  let r : Q → G := fun z => (hs z).choose
  have hr (z : Q) : q (r z) = z := (hs z).choose_spec
  let C : ChartedSpace A Q := {
    atlas := Set.range (S.chart hc ho)
    chartAt := fun z => S.chart hc ho (r z)
    mem_chart_source := by
      intro z
      have h := S.center (r z)
      rw [hr z] at h
      exact h
    chart_mem_atlas := fun z => ⟨r z, rfl⟩
  }
  let _ : ChartedSpace A Q := C
  have ha (a : G) : S.chart hc ho a ∈ atlas A Q := ⟨a, rfl⟩
  have hM : IsManifold 𝓘(ℂ, A) 1 Q := by
    apply isManifold_of_contDiffOn
    intro e e' he he'
    change e ∈ Set.range (S.chart hc ho) at he
    change e' ∈ Set.range (S.chart hc ho) at he'
    obtain ⟨a, rfl⟩ := he
    obtain ⟨b, rfl⟩ := he'
    let d := (S.chart hc ho a).symm.trans (S.chart hc ho b)
    change ContDiffOn ℂ 1 d (d.source ∩ Set.range (id : A → A))
    rw [Set.range_id, Set.inter_univ]
    apply complexC1 d.open_source
    intro x hx
    change x ∈ S.U ∧ q (S.lift a x) ∈ S.piece b at hx
    exact S.valueDiff hm b (S.liftPlot hm a hx.1) hx.2
  let _ : IsManifold 𝓘(ℂ, A) 1 Q := hM
  refine ⟨C, hM, ?_, ?_⟩
  · refine ⟨hc, ?_⟩
    intro g
    let a := r (q g)
    have h0 : q (uncoord E g 0) ∈ S.piece a := by
      rw [uncoord_zero]
      exact mem_chart_source A (q g)
    have hd := S.valueDiff hm a (zeroPlot (E := E) g) h0
    exact hd.sub_const (S.value a (q g))
  · intro g
    let s : Q → G := fun z => S.lift g (S.value g z)
    refine ⟨S.piece g, s, (S.chart hc ho g).open_source, S.center g, ?_, ?_⟩
    · change g * S.s (S.value g (q g)) = g
      rw [S.valueCenter, S.s_zero, mul_one]
    · intro z hz
      have hu := S.valueMem g hz
      have hv := S.valueContinuous ho g hz
      refine ⟨S.sectionEq g hz, (S.liftPlot hm g hu).1.comp hv, ?_⟩
      have he : uncoord A z 0 ∈ (S.chart hc ho g).source := by
        rw [uncoord_zero]
        exact hz
      have hd : DifferentiableAt ℂ (S.value g ∘ uncoord A z) 0 :=
        readPlot (zeroPlot (E := A) z) (ha g) he
      have hu' : (S.value g ∘ uncoord A z) 0 ∈ S.U := by
        simpa only [Function.comp_apply, uncoord_zero] using hu
      have hp := pullPlot (g := S.value g ∘ uncoord A z) (f := S.lift g)
        (p := 0) (S.liftPlot hm g hu') hd
      have h := hp.2
      change DifferentiableAt ℂ (fun t => coord E (s (uncoord A z 0))
        (s (uncoord A z t))) 0 at h
      rw [uncoord_zero] at h
      exact h

end Charting

section Descent

variable {E A V G Q Y P : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup A] [NormedSpace ℂ A]
  [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup P] [NormedSpace ℂ P]
  [Group G] [TopologicalSpace G] [ChartedSpace E G]
  [Group Q] [TopologicalSpace Q] [ChartedSpace A Q]
  [TopologicalSpace Y] [ChartedSpace V Y]
  {q : G →* Q}

private theorem localLift (hs : Function.Surjective q) (hl : LocalSections E A q)
    {f : P → Q} {p : P} (hf : InChart A f p) :
    ∃ r : P → G, InChart E r p ∧ (fun t => q (r t)) =ᶠ[𝓝 p] f := by
  obtain ⟨g, hg⟩ := hs (f p)
  obtain ⟨U, s, ho, hm, _, hd⟩ := hl g
  rw [hg] at hm
  have h := hd (f p) hm
  refine ⟨fun t => s (f t), pushPlot hf h.2.1 h.2.2, ?_⟩
  have he : ∀ᶠ t in 𝓝 p, f t ∈ U := hf.1 (ho.mem_nhds hm)
  filter_upwards [he] with t ht
  exact (hd _ ht).1

/-- A section through g gives a right inverse to the differential at g. -/
private theorem surjectiveD (hq : ChartDiff E A q) (hl : LocalSections E A q)
    (g : G) : Function.Surjective (chartD E A q g) := by
  obtain ⟨U, s, ho, hm, hs, hd⟩ := hl g
  have he : q ∘ s =ᶠ[𝓝 (q g)] id := by
    filter_upwards [ho.mem_nhds hm] with z hz
    exact (hd z hz).1
  have e := derivativeCongr (E := A) (V := A) he
  have h := hd (q g) hm
  have ch := composeD (f := s) (g := (q : G → Q))
    h.2.1 h.2.2 (hq.2 (s (q g)))
  rw [ch, hs, chartD_id] at e
  intro v
  exact ⟨chartD A E s (q g) v, DFunLike.congr_fun e v⟩

variable [MulAction G Y] [MulAction Q Y]

/-- Local holomorphic lifts reduce each descended operation to the
corresponding operation on the original group and its action. -/
private theorem descendOperations [IsTopologicalGroup Q]
    [IsManifold 𝓘(ℂ, A) 1 Q] [IsManifold 𝓘(ℂ, V) 1 Y]
    (hs : Function.Surjective q) (hq : ChartDiff E A q)
    (hl : LocalSections E A q) (ha : ∀ (g : G) (y : Y), q g • y = g • y)
    (hG : HolomorphicPair E E E (fun (a b : G) => a * b) ∧
      ChartDiff E E (fun a : G => a⁻¹))
    (hY : HolomorphicPair E V V (fun (g : G) (y : Y) => g • y)) :
    (HolomorphicPair A A A (fun (a b : Q) => a * b) ∧
      ChartDiff A A (fun a : Q => a⁻¹)) ∧
    HolomorphicPair A V V (fun (a : Q) (y : Y) => a • y) := by
  constructor
  · constructor
    · apply pairFromPlots
      intro r s p hr ht
      obtain ⟨R, hR, eR⟩ := localLift hs hl hr
      obtain ⟨T, hT, eT⟩ := localLift hs hl ht
      refine plotCongr (mapPlot hq (pairPlot hG.1 hR hT)) ?_
      filter_upwards [eR, eT] with z hz hu
      change q (R z) = r z at hz
      change q (T z) = s z at hu
      simp only [map_mul, hz, hu]
    · refine ⟨continuous_inv, ?_⟩
      intro z
      obtain ⟨r, hr, er⟩ := localLift hs hl (zeroPlot (E := A) z)
      have hin : InChart A (fun t => (uncoord A z t)⁻¹) 0 := by
        refine plotCongr (mapPlot hq (mapPlot hG.2 hr)) ?_
        filter_upwards [er] with t ht
        change q (r t) = uncoord A z t at ht
        simp only [map_inv, ht]
      have hd := hin.2
      change DifferentiableAt ℂ (fun t => coord A ((uncoord A z 0)⁻¹)
        ((uncoord A z t)⁻¹)) 0 at hd
      rw [uncoord_zero] at hd
      exact hd
  · apply pairFromPlots
    intro r s p hr ht
    obtain ⟨R, hR, eR⟩ := localLift hs hl hr
    refine plotCongr (pairPlot hY hR ht) ?_
    filter_upwards [eR] with t h
    change q (R t) = r t at h
    exact (congrArg (fun a : Q => a • s t) h.symm).trans (ha (R t) (s t))

/-- `FiniteOrbitDifferentialTest` identifies both infinitesimal actions with the differentials of
the respective orbit maps by differentiating the exponential curves.
The transverse dimension computed in `ActionKernelCosetCoordinates` identifies the kernel by
rank-nullity. -/
private theorem descentDifferential
    [FiniteDimensional ℂ E] [FiniteDimensional ℂ A] [FiniteDimensional ℂ V]
    [IsManifold 𝓘(ℂ, E) 1 G] [IsManifold 𝓘(ℂ, A) 1 Q]
    [IsManifold 𝓘(ℂ, V) 1 Y]
    (hq : ChartDiff E A q) (hs : Function.Surjective (chartD E A q 1))
    (hr : Module.finrank ℂ A = Module.finrank ℂ E -
      Module.finrank ℂ ↥(commonKernel E V G Y 1))
    (ha : ∀ (g : G) (y : Y), q g • y = g • y)
    (hG : HolomorphicPair E E E (fun (a b : G) => a * b) ∧
      ChartDiff E E (fun a : G => a⁻¹))
    (hY : HolomorphicPair E V V (fun (g : G) (y : Y) => g • y))
    (hQ : HolomorphicPair A A A (fun (a b : Q) => a * b) ∧
      ChartDiff A A (fun a : Q => a⁻¹))
    (hact : HolomorphicPair A V V (fun (a : Q) (y : Y) => a • y)) :
    (chartD E A q 1).ker = commonKernel E V G Y 1 ∧
    (rho A V Q Y).comp (chartD E A q 1) = rho E V G Y ∧
    (rho A V Q Y).ker = ⊥ := by
  let d := chartD E A q 1
  have tg := finiteOrbitDifferentialTest hG hY
  have tq := finiteOrbitDifferentialTest hQ hact
  have comm : (rho A V Q Y).comp d = rho E V G Y := by
    apply LinearMap.ext
    intro v
    change rho A V Q Y (d v) = rho E V G Y v
    funext y
    rw [((tq.1 (d v)).2 y).2, ((tg.1 v).2 y).2]
    have fac : (fun z : Q => z • y) ∘ (q : G → Q) =
        (fun g : G => g • y) := funext (fun g => ha g y)
    have ch := composeD (E := E) (V := A) (F := V)
      (x := (1 : G)) (f := (q : G → Q)) (g := fun z : Q => z • y)
      hq.1.continuousAt (hq.2 1) (orbitAt hact (q 1) y)
    rw [fac, map_one] at ch
    exact (DFunLike.congr_fun ch v).symm
  have sub : d.ker ≤ commonKernel E V G Y 1 := by
    rw [tg.2.1, ← comm]
    intro v hv
    change d v = 0 at hv
    change rho A V Q Y (d v) = 0
    rw [hv, map_zero]
  have top : d.range = ⊤ := LinearMap.range_eq_top.mpr hs
  have dim := d.finrank_range_add_finrank_ker
  have ft : Module.finrank ℂ ↥(⊤ : Submodule ℂ A) = Module.finrank ℂ A := by simp
  rw [top, ft, hr] at dim
  have dimker : Module.finrank ℂ ↥(d.ker) =
      Module.finrank ℂ ↥(commonKernel E V G Y 1) := by
    have bound := (commonKernel E V G Y 1).finrank_le
    omega
  have eqker := Submodule.eq_of_le_of_finrank_eq sub dimker
  refine ⟨eqker, comm, ?_⟩
  apply le_bot_iff.mp
  intro w hw
  obtain ⟨v, hv⟩ := hs w
  change d v = w at hv
  subst w
  have hv' : v ∈ d.ker := by
    rw [eqker, tg.2.1, ← comm]
    exact hw
  change d v = 0
  exact hv'

end Descent

end QuotientCharts

open QuotientCharts

/-- The effective quotient has a complex manifold atlas, holomorphic group
operations and a jointly holomorphic descended action. Its projection is a
holomorphic submersion with local holomorphic sections through every g.
The differential at the identity has kernel T₁N and intertwines the two
infinitesimal actions. The quotient infinitesimal action has zero kernel. -/
theorem holomorphicActionQuotientAtlas
    {E V G Y : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    [Group G] [TopologicalSpace G] [ChartedSpace E G]
    [IsManifold 𝓘(ℂ, E) 1 G]
    [TopologicalSpace Y] [ChartedSpace V Y] [IsManifold 𝓘(ℂ, V) 1 Y]
    [MulAction G Y]
    (hG : HolomorphicPair E E E (fun (a b : G) => a * b) ∧
      ChartDiff E E (fun a : G => a⁻¹))
    (hY : HolomorphicPair E V V (fun (g : G) (y : Y) => g • y)) :
    let N := ineffective G Y
    let r := Module.finrank ℂ E - Module.finrank ℂ ↥(commonKernel E V G Y 1)
    let A := Fin r → ℂ
    ∃ hn : N.Normal,
      letI : N.Normal := hn
      let Q := G ⧸ N
      let q : G →* Q := QuotientGroup.mk' N
      IsClosed (N : Set G) ∧ Continuous q ∧ IsOpenMap q ∧ Function.Surjective q ∧
      IsTopologicalGroup Q ∧ T2Space Q ∧
      (SecondCountableTopology G → SecondCountableTopology Q) ∧
      ∃ (C : ChartedSpace A Q) (act : MulAction Q Y),
        letI : ChartedSpace A Q := C
        letI : MulAction Q Y := act
        ∃ hM : IsManifold 𝓘(ℂ, A) 1 Q,
          letI : IsManifold 𝓘(ℂ, A) 1 Q := hM
          (HolomorphicPair A A A (fun (a b : Q) => a * b) ∧
            ChartDiff A A (fun a : Q => a⁻¹)) ∧
          ChartDiff E A q ∧ LocalSections E A q ∧
          (∀ g : G, Function.Surjective (chartD E A q g)) ∧
          (∀ (g : G) (y : Y), q g • y = g • y) ∧
          HolomorphicPair A V V (fun (a : Q) (y : Y) => a • y) ∧
          ((chartD E A q 1).ker : Set E) = tangentVectors E N ∧
          (rho A V Q Y).comp (chartD E A q 1) = rho E V G Y ∧
          (rho A V Q Y).ker = ⊥ := by
  classical
  let N := ineffective G Y
  let r := Module.finrank ℂ E - Module.finrank ℂ ↥(commonKernel E V G Y 1)
  let A := Fin r → ℂ
  let B := Fin (Module.finrank ℂ E - r) → ℂ
  obtain ⟨hn, hcl, htan, t, _, W, c, j, h1, h0, hbi, hsep, _, _⟩ :=
    actionKernelCosetCoordinates hG hY
  let _ : N.Normal := hn
  let _ : IsTopologicalGroup G := {
    continuous_mul := hG.1.1
    continuous_inv := hG.2.1
  }
  let Q := G ⧸ N
  let q : G →* Q := QuotientGroup.mk' N
  obtain ⟨hk, hc, ho, hs, h2, hcount⟩ := quotientFacts N hcl
  have hsep' : ∀ g ∈ W, ∀ k ∈ W, q g = q k ↔ (c g).1 = (c k).1 := by
    intro g hg k hkw
    exact (cosets q hk g k).trans (hsep g hg k hkw)
  obtain ⟨S⟩ := makeSlice (E := E) (A := A) (B := B) (q := q)
    h1 h0 hbi hsep'
  obtain ⟨C, hM, hq, hl⟩ := buildAtlas S hc ho hs hG.1
  let _ : ChartedSpace A Q := C
  let _ : IsManifold 𝓘(ℂ, A) 1 Q := hM
  obtain ⟨act, ha⟩ := actionOfKernel (Y := Y) q hs hk
  let _ : MulAction Q Y := act
  obtain ⟨hQ, hact⟩ := descendOperations (q := q) hs hq hl ha hG hY
  have hsur : ∀ g : G, Function.Surjective (chartD E A q g) :=
    surjectiveD hq hl
  have hdim : Module.finrank ℂ A = r := by simp [A]
  obtain ⟨hker, comm, inj⟩ := descentDifferential (q := q)
    hq (hsur 1) hdim ha hG hY hQ hact
  have he : ((chartD E A q 1).ker : Set E) = tangentVectors E N := by
    rw [hker]
    exact htan.symm
  exact ⟨hn, hcl, hc, ho, hs, inferInstance, h2, hcount,
    C, act, hM, hQ, hq, hl, hsur, ha, hact, he, comm, inj⟩

end NzLean.HolomorphicConnections

end