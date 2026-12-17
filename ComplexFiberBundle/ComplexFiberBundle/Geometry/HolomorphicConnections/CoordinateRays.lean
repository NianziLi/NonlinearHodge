import ComplexFiberBundle.Geometry.HolomorphicConnections.ParametricHorizontalLifts
import ComplexFiberBundle.Topology.Coverings.SmoothHomotopyPrimitive

/-!
Li–Sheng, arXiv:2602.13838v3, Proposition 2.24.
Holomorphic coordinate balls are described by their analytic coordinate
changes. Straight segments in charts give local smooth reachability.
Connectedness and smooth concatenation give a route from any fixed base
point. The radial path and its reversal are smooth parameter families.
-/

open Set Filter TopologicalSpace
open scoped Topology ContDiff Manifold
open NzLean.HolomorphicConnections.RealBundleTransport
open NzLean.HolomorphicConnections.Definition310 (timeInterval)
open ComplexFiberBundle.Geometry.ParallelTransport

namespace ComplexFiberBundle.Geometry.HolomorphicConnections.Radial
noncomputable section
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000
universe u

variable {n : ℕ} {S : Type u} [TopologicalSpace S] [ChartedSpace (Coord n) S]

/-- Holomorphic coordinates with a target star-shaped about `chart center`.
The segment condition includes ordinary Euclidean coordinate balls and is
independent of the choice of norm on the finite-dimensional coordinate model.
Analyticity in both directions is tested on all overlaps with the base atlas. -/
structure CoordinateBall (n : ℕ) (S : Type u) [TopologicalSpace S]
    [ChartedSpace (Coord n) S] where
  chart : OpenPartialHomeomorph S (Coord n)
  center : S
  center_mem : center ∈ chart.source
  target_star : ∀ w ∈ chart.target, ∀ t ∈ timeInterval,
    (1-t) • chart center + t • w ∈ chart.target
  toAtlas : ∀ (a : S) (w : Coord n), w ∈ chart.target →
    chart.symm w ∈ (chartAt (Coord n) a).source →
    AnalyticAt ℂ (fun p => chartAt (Coord n) a (chart.symm p)) w
  fromAtlas : ∀ (a : S) (w : Coord n), w ∈ (chartAt (Coord n) a).target →
    (chartAt (Coord n) a).symm w ∈ chart.source →
    AnalyticAt ℂ (fun p => chart ((chartAt (Coord n) a).symm p)) w

private lemma analyticReal {g : Coord n → Coord n} {w : Coord n}
    (h : AnalyticAt ℂ g w) : ContDiffAt ℝ ∞ g w := by
  have hc : ContDiffAt ℂ ∞ g w := by
    first | exact h.contDiffAt | exact h.contDiffAt _
  exact hc.restrict_scalars ℝ

def SmoothInverseChart (e : OpenPartialHomeomorph S (Coord n)) : Prop :=
  ∀ (a : S) (w : Coord n), w ∈ e.target →
    e.symm w ∈ (chartAt (Coord n) a).source →
    ContDiffAt ℝ ∞ (fun p => chartAt (Coord n) a (e.symm p)) w

lemma CoordinateBall.inverseSmooth (B : CoordinateBall n S) :
    SmoothInverseChart B.chart :=
  fun a w hw ha => analyticReal (B.toAtlas a w hw ha)

lemma CoordinateBall.directSmooth (B : CoordinateBall n S) (a : S) (w : Coord n)
    (hw : w ∈ (chartAt (Coord n) a).target)
    (ha : (chartAt (Coord n) a).symm w ∈ B.chart.source) :
    ContDiffAt ℝ ∞ (fun p => B.chart ((chartAt (Coord n) a).symm p)) w :=
  analyticReal (B.fromAtlas a w hw ha)

private def segment (x y : Coord n) (t : ℝ) := (1-t) • x + t • y

private lemma segmentSmooth (x y : Coord n) : ContDiff ℝ ∞ (segment x y) :=
  ((contDiff_const.sub contDiff_id).smul contDiff_const).add
    (contDiff_id.smul contDiff_const)

private def straight (e : OpenPartialHomeomorph S (Coord n))
    (he : SmoothInverseChart e) (a b : S) (ha : a ∈ e.source) (hb : b ∈ e.source)
    (hm : ∀ t ∈ timeInterval, segment (e a) (e b) t ∈ e.target) : Route n a b where
  path t := e.symm (segment (e a) (e b) t)
  smooth := by
    let σ := segment (e a) (e b)
    have hσ : ContDiff ℝ ∞ σ := segmentSmooth _ _
    refine ⟨e.symm.continuousOn.comp hσ.continuous.continuousOn
      (fun t ht => hm t ht),?_⟩
    intro x t ht hx
    let d := e.symm.trans (chartAt (Coord n) x)
    let D := σ ⁻¹' d.source
    have hD : IsOpen D := d.open_source.preimage hσ.continuous
    have htD : t ∈ D := ⟨hm t ht,hx⟩
    refine ⟨D,fun r => chartAt (Coord n) x (e.symm (σ r)),hD,htD,?_,
      fun _ _ => rfl⟩
    intro r hr
    have hr' : σ r ∈ d.source := hr
    exact ((he x (σ r) hr'.1 hr'.2).comp r hσ.contDiffAt).contDiffWithinAt
  initial := by simp [segment,e.left_inv ha]
  terminal := by simp [segment,e.left_inv hb]

lemma CoordinateBall.segmentMem (B : CoordinateBall n S) (s : B.chart.source)
    (t : ℝ) (ht : t ∈ timeInterval) :
    segment (B.chart B.center) (B.chart s.val) t ∈ B.chart.target := by
  exact B.target_star (B.chart s.val) (B.chart.map_source s.property) t ht

/-- The radial path has its actual affine coordinate formula at every time. -/
def CoordinateBall.ray (B : CoordinateBall n S) (s : B.chart.source) :
    Route n B.center s.val :=
  straight B.chart B.inverseSmooth B.center s.val B.center_mem s.property
    (B.segmentMem s)

lemma CoordinateBall.ray_formula (B : CoordinateBall n S) (s : B.chart.source)
    (t : ℝ) : (B.ray s).path t =
      B.chart.symm ((1-t) • B.chart B.center + t • B.chart s.val) := rfl

/-- Both orientations are obtained by choosing `k` to be the identity or
`reverseTime`. The parameter ranges in the coordinate model of the base. -/
lemma CoordinateBall.family (B : CoordinateBall n S) {Z : Type*}
    (s : Z → B.chart.source) (z : Z) (k : ℝ → ℝ) (hk : ContDiff ℝ ∞ k)
    (hm : MapsTo k timeInterval timeInterval) :
    PathFamilyAt n (fun y => B.chart (s y).val)
      (fun y t => (B.ray (s y)).path (k t)) z := by
  intro a r hr ha
  let L (p : ℝ × Coord n) := (1-k p.1) • B.chart B.center + k p.1 • p.2
  have hl : ContDiff ℝ ∞ L :=
    ((contDiff_const.sub (hk.comp contDiff_fst)).smul contDiff_const).add
      ((hk.comp contDiff_fst).smul contDiff_snd)
  let e := B.chart.symm.trans (chartAt (Coord n) a)
  let w := B.chart (s z).val
  have hsrc : (r,w) ∈ L ⁻¹' e.source :=
    ⟨B.segmentMem (s z) (k r) (hm hr),ha⟩
  obtain ⟨ε,hε,hsub⟩ := Metric.mem_nhds_iff.mp
    ((e.open_source.preimage hl.continuous).mem_nhds hsrc)
  refine ⟨Metric.ball r ε,Metric.ball w ε,
    fun p => chartAt (Coord n) a (B.chart.symm (L p)),
    Metric.isOpen_ball,Metric.mem_ball_self hε,Metric.isOpen_ball,
    Metric.mem_ball_self hε,?_,?_⟩
  · intro p hp
    have hball : p ∈ Metric.ball (r,w) ε := by
      change max (dist p.1 r) (dist p.2 w) < ε
      exact max_lt_iff.mpr ⟨hp.1,hp.2⟩
    have h : L p ∈ e.source := hsub hball
    exact ((B.inverseSmooth a _ h.1 h.2).comp p hl.contDiffAt).contDiffWithinAt
  · intro y _ t _
    rfl

variable [T2Space S] [IsManifold 𝓘(ℂ,Coord n) 1 S]

private lemma standardInverse (a : S) : SmoothInverseChart (chartAt (Coord n) a) := by
  letI : IsManifold 𝓘(ℝ,Coord n) ∞ S :=
    NonlinearHodge.PaperGeometry.Submersion.underlyingRealManifold (E := Coord n) (X := S)
  intro b w hw hb
  have hi : ContMDiffOn 𝓘(ℝ,Coord n) 𝓘(ℝ,Coord n) ∞
      (chartAt (Coord n) a).symm (chartAt (Coord n) a).target :=
    contMDiffOn_chart_symm
  have ho : ContMDiffOn 𝓘(ℝ,Coord n) 𝓘(ℝ,Coord n) ∞
      (chartAt (Coord n) b) (chartAt (Coord n) b).source :=
    contMDiffOn_chart
  have h := (ho.contMDiffAt ((chartAt (Coord n) b).open_source.mem_nhds hb)).comp w
    (hi.contMDiffAt ((chartAt (Coord n) a).open_target.mem_nhds hw))
  exact contMDiffAt_iff_contDiffAt.mp h

private lemma shortRoutes (a : S) : ∀ᶠ b in 𝓝 a, Nonempty (Route n a b) := by
  let e := chartAt (Coord n) a
  have ha : a ∈ e.source := mem_chart_source _ _
  obtain ⟨ε,hε,hsub⟩ := Metric.mem_nhds_iff.mp (e.open_target.mem_nhds (e.map_source ha))
  filter_upwards [e.open_source.mem_nhds ha,
    (e.continuousAt ha).preimage_mem_nhds (Metric.ball_mem_nhds _ hε)] with b hb hb'
  refine ⟨straight e (standardInverse a) a b ha hb ?_⟩
  intro t ht
  exact hsub ((convex_ball (e a) ε) (Metric.mem_ball_self hε) hb'
    (sub_nonneg.mpr ht.2) ht.1 (by ring))

/-- The set reached by finite smooth concatenations is open and closed.
The same short segments, traversed backwards, give openness of its complement. -/
theorem routeExists [ConnectedSpace S] (a b : S) : Nonempty (Route n a b) := by
  let R := {x : S | Nonempty (Route n a x)}
  have ho : IsOpen R := by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    obtain ⟨g⟩ := hx
    filter_upwards [shortRoutes (n := n) x] with y hy
    obtain ⟨h⟩ := hy
    exact ⟨g.chain h⟩
  have hno : IsOpen Rᶜ := by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    filter_upwards [shortRoutes (n := n) x] with y hy
    obtain ⟨h⟩ := hy
    rintro ⟨g⟩
    exact hx ⟨g.chain h.reverse⟩
  have ha : a ∈ R := (shortRoutes (n := n) a).self_of_nhds
  by_contra hb
  have cover : (univ : Set S) ⊆ R ∪ Rᶜ := fun x _ => Classical.em (x ∈ R)
  obtain ⟨x,_,hx,hx'⟩ := isPreconnected_univ R Rᶜ ho hno cover
    ⟨a,mem_univ _,ha⟩ ⟨b,mem_univ _,hb⟩
  exact hx' hx

end
end ComplexFiberBundle.Geometry.HolomorphicConnections.Radial
