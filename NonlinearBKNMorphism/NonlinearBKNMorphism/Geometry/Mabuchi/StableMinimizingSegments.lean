import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Geometry.Manifold.ContMDiff.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.UnitInterval
import NonlinearBKNMorphism.Geometry.Mabuchi.KahlerMetricRealization

open Set Filter MeasureTheory
open scoped ContDiff Manifold Topology
open NzLean.NonlinearHarmonicMetrics.KahlerMetricRealization (RiemannianMetrics)

namespace NzLean.NonlinearHarmonicMetrics.StableMinimizingSegments

/- Li–Sheng, arXiv:2602.13838v3, proof of Proposition 5.28, near line 2219.
   This is the joint continuity step for the contraction along minimizing
   segments. We implement the compactness and uniqueness argument intrinsically
   on the curves, starting at their common terminal endpoint. -/

section Distance

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]

/-- The speed for the imported smooth positive definite symmetric tensor.
Its coefficients are evaluated in the preferred chart at the current point. -/
noncomputable def curveSpeed (h : RiemannianMetrics E M)
    (γ : ℝ → M) (s : ℝ) : ℝ :=
  let v : E :=
    fderivWithin ℝ (fun r : ℝ => chartAt E (γ s) (γ r))
      (Set.Icc (0 : ℝ) 1) s (1 : ℝ)
  Real.sqrt (h.val (γ s) v v)

/-- Intrinsic Riemannian distance, the infimum of the lengths of C¹ paths.
The paths are represented by their restrictions to the closed unit interval. -/
noncomputable def lengthDistance (h : RiemannianMetrics E M) (a b : M) : ℝ :=
  sInf {L : ℝ | ∃ γ : ℝ → M, γ 0 = a ∧ γ 1 = b ∧
    ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1 γ (Set.Icc (0 : ℝ) 1) ∧
    L = (∫ s in Set.Icc (0 : ℝ) 1, curveSpeed E h γ s)}

end Distance

/-- Intrinsic characterization of a constant-speed minimizing geodesic.
Every subsegment realizes its prescribed fraction of the endpoint distance.
The characterization includes the constant segment when the endpoints agree. -/
def IsMinimizingSegment {M : Type*} (d : M → M → ℝ)
    (a b : M) (c : unitInterval → M) : Prop :=
  c 0 = a ∧ c 1 = b ∧
    ∀ r s : unitInterval, d (c r) (c s) = dist r s * d a b

private theorem eventually_near_of_distance_limit
    {M : Type*} [MetricSpace M] {F : Filter ℕ}
    {p q : ℕ → M} {y : M} {a R : ℝ}
    (hd : Tendsto (fun j => dist (p j) (q j)) F (𝓝 a))
    (hq : Tendsto q F (𝓝 y)) (ha : a < R) :
    ∀ᶠ j in F, dist (p j) y < R := by
  have hy : Tendsto (fun j => dist (q j) y) F (𝓝 (dist y y)) :=
    hq.dist tendsto_const_nhds
  have hsum : Tendsto (fun j => dist (p j) (q j) + dist (q j) y) F (𝓝 a) := by
    simpa only [dist_self, add_zero] using hd.add hy
  have hlt : ∀ᶠ z in 𝓝 a, z < R := Iio_mem_nhds ha
  exact (hsum.eventually hlt).mono fun j hj =>
    lt_of_le_of_lt (dist_triangle (p j) (q j) y) hj

private theorem dist_lt_of_common_ball
    {M : Type*} [MetricSpace M] (y : M) {v w : M} {ε : ℝ}
    (hv : v ∈ Metric.ball y (ε / 2)) (hw : w ∈ Metric.ball y (ε / 2)) :
    dist v w < ε := by
  have hw' : dist y w < ε / 2 := by
    rw [dist_comm y w]
    exact Metric.mem_ball.mp hw
  calc
    dist v w ≤ dist v y + dist y w := dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add (Metric.mem_ball.mp hv) hw'
    _ = ε := add_halves ε

/-- Along one ultrafilter, convergence at the fixed endpoint propagates
throughout the interval. Local compactness makes the set of good times open.
Completeness makes it closed. -/
private theorem limits_from_endpoint
    {M : Type*} [MetricSpace M] [CompleteSpace M] [LocallyCompactSpace M]
    (U : Ultrafilter ℕ) (f : ℕ → unitInterval → M) (L : ℝ)
    (hd : ∀ r s : unitInterval,
      Tendsto (fun j => dist (f j r) (f j s)) (U : Filter ℕ)
        (𝓝 (dist r s * L)))
    (hend : ∃ y : M, Tendsto (fun j => f j 1) (U : Filter ℕ) (𝓝 y)) :
    ∀ s : unitInterval, ∃ y : M,
      Tendsto (fun j => f j s) (U : Filter ℕ) (𝓝 y) := by
  let S : Set unitInterval :=
    {s | ∃ y : M, Tendsto (fun j => f j s) (U : Filter ℕ) (𝓝 y)}
  have small (s : unitInterval) (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ r in 𝓝 s, dist r s * L < ε := by
    have hcont : Continuous (fun r : unitInterval => dist r s * L) :=
      (continuous_id.dist continuous_const).mul continuous_const
    have hs : dist s s * L < ε := by
      simpa only [dist_self, zero_mul] using hε
    have hlt : ∀ᶠ z in 𝓝 (dist s s * L), z < ε := Iio_mem_nhds hs
    exact (hcont.tendsto s).eventually hlt
  have hopen : IsOpen S := by
    apply isOpen_iff_mem_nhds.mpr
    intro s hs
    obtain ⟨y, hy⟩ := hs
    obtain ⟨K, hKy, _, hK⟩ :=
      LocallyCompactSpace.local_compact_nhds y Set.univ Filter.univ_mem
    obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp hKy
    change ∀ᶠ r in 𝓝 s, r ∈ S
    refine (small s ε hε).mono ?_
    intro r hr
    have hball : ∀ᶠ j in (U : Filter ℕ), dist (f j r) y < ε :=
      eventually_near_of_distance_limit (hd r s) hy hr
    let V : Ultrafilter M := U.map (fun j => f j r)
    have hmem : K ∈ (V : Filter M) := by
      change ∀ᶠ j in (U : Filter ℕ), f j r ∈ K
      exact hball.mono fun _ hj => hsub (Metric.mem_ball.mpr hj)
    rw [isCompact_iff_ultrafilter_le_nhds] at hK
    obtain ⟨z, _, hz⟩ := hK V (by
      simpa only [Filter.le_principal_iff] using hmem)
    exact ⟨z, hz⟩
  have hclosed : IsClosed S := by
    apply isClosed_of_closure_subset
    intro s hs
    have hfreq : ∃ᶠ r in 𝓝 s, r ∈ S :=
      mem_closure_iff_frequently.mp hs
    have hC : Cauchy (Filter.map (fun j => f j s) (U : Filter ℕ)) := by
      refine Metric.cauchy_iff.mpr ⟨inferInstance, ?_⟩
      intro ε hε
      obtain ⟨r, hr, hrs⟩ :=
        (hfreq.and_eventually (small s (ε / 2) (half_pos hε))).exists
      obtain ⟨y, hy⟩ := hr
      have hsr : dist s r * L < ε / 2 := by
        rw [dist_comm s r]
        exact hrs
      have hev : ∀ᶠ j in (U : Filter ℕ), dist (f j s) y < ε / 2 :=
        eventually_near_of_distance_limit (hd s r) hy hsr
      refine ⟨Metric.ball y (ε / 2), ?_, ?_⟩
      · change ∀ᶠ j in (U : Filter ℕ), f j s ∈ Metric.ball y (ε / 2)
        exact hev.mono fun _ hj => Metric.mem_ball.mpr hj
      · intro v hv w hw
        apply dist_lt_of_common_ball y <;> assumption
    obtain ⟨y, hy⟩ := CompleteSpace.complete hC
    exact ⟨y, hy⟩
  have hclopen : IsClopen S := by
    constructor <;> assumption
  have hS : S = Set.univ := hclopen.eq_univ ⟨1, hend⟩
  intro s
  change s ∈ S
  simpa only [hS] using (Set.mem_univ s)

/-- Every ultrafilter refining the endpoint and parameter limits gives the
same evaluation limit. The distance identities pass to the limiting curve. -/
private theorem evaluation_along_ultrafilter
    {M : Type*} [MetricSpace M] [CompleteSpace M] [LocallyCompactSpace M]
    (U : Ultrafilter ℕ) (o : M) {x : M} {xs : ℕ → M}
    {t : unitInterval} {ts : ℕ → unitInterval}
    (hx : Tendsto xs (U : Filter ℕ) (𝓝 x))
    (ht : Tendsto ts (U : Filter ℕ) (𝓝 t))
    (cs : ℕ → unitInterval → M)
    (hcs : ∀ j, IsMinimizingSegment dist (xs j) o (cs j))
    (c : unitInterval → M) (hc : IsMinimizingSegment dist x o c)
    (huniq : ∀ d : unitInterval → M, IsMinimizingSegment dist x o d → d = c) :
    Tendsto (fun j => cs j (ts j)) (U : Filter ℕ) (𝓝 (c t)) := by
  have hlength : Tendsto (fun j => dist (xs j) o) (U : Filter ℕ)
      (𝓝 (dist x o)) := hx.dist tendsto_const_nhds
  have hd (p : ℕ → unitInterval) (s r : unitInterval)
      (hp : Tendsto p (U : Filter ℕ) (𝓝 s)) :
      Tendsto (fun j => dist (cs j (p j)) (cs j r)) (U : Filter ℕ)
        (𝓝 (dist s r * dist x o)) := by
    have heq : (fun j => dist (cs j (p j)) (cs j r)) =
        (fun j => dist (p j) r * dist (xs j) o) :=
      funext fun j => (hcs j).2.2 (p j) r
    rw [heq]
    have hr : Tendsto (fun _ : ℕ => r) (U : Filter ℕ) (𝓝 r) :=
      tendsto_const_nhds
    exact (hp.dist hr).mul hlength
  have hfixed (s r : unitInterval) :
      Tendsto (fun j => dist (cs j s) (cs j r)) (U : Filter ℕ)
        (𝓝 (dist s r * dist x o)) :=
    hd (fun _ => s) s r tendsto_const_nhds
  have hzero : Tendsto (fun j => cs j 0) (U : Filter ℕ) (𝓝 (c 0)) := by
    have heq : (fun j => cs j 0) = xs := funext fun j => (hcs j).1
    rw [heq, hc.1]
    exact hx
  have hone : Tendsto (fun j => cs j 1) (U : Filter ℕ) (𝓝 (c 1)) := by
    have heq : (fun j => cs j 1) = (fun _ : ℕ => o) :=
      funext fun j => (hcs j).2.1
    rw [heq, hc.2.1]
    exact tendsto_const_nhds
  have hall := limits_from_endpoint U cs (dist x o) hfixed ⟨c 1, hone⟩
  let d : unitInterval → M := fun s => Classical.choose (hall s)
  have hlim (s : unitInterval) :
      Tendsto (fun j => cs j s) (U : Filter ℕ) (𝓝 (d s)) :=
    Classical.choose_spec (hall s)
  have hdseg : IsMinimizingSegment dist x o d := by
    refine ⟨(tendsto_nhds_unique (hlim 0) hzero).trans hc.1,
      (tendsto_nhds_unique (hlim 1) hone).trans hc.2.1, ?_⟩
    intro s r
    exact tendsto_nhds_unique ((hlim s).dist (hlim r)) (hfixed s r)
  have hct := hlim t
  rw [huniq d hdseg] at hct
  -- Constant speed controls the change from the fixed time to the moving time.
  have hmove := hd ts t t ht
  rw [dist_self, zero_mul] at hmove
  exact Metric.tendsto_nhds.mpr fun ε hε =>
    eventually_near_of_distance_limit hmove hct hε

/-- Joint convergence at a uniquely joined endpoint pair in a connected,
complete, finite-dimensional Riemannian manifold. The equality hmetric
identifies the ambient metric with the length distance of h, so completeness
and convergence are those of the stated Riemannian metric. -/
theorem tendsto_eval_of_unique
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {M : Type*} [MetricSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ, E) ∞ M]
    [ConnectedSpace M] [CompleteSpace M]
    (h : RiemannianMetrics E M)
    (hmetric : lengthDistance E h = (dist : M → M → ℝ))
    (o : M) {x : M} {xs : ℕ → M}
    {t : unitInterval} {ts : ℕ → unitInterval}
    (hx : Tendsto xs atTop (𝓝 x))
    (ht : Tendsto ts atTop (𝓝 t))
    (cs : ℕ → unitInterval → M)
    (hcs : ∀ j, IsMinimizingSegment (lengthDistance E h) (xs j) o (cs j))
    (c : unitInterval → M)
    (hc : IsMinimizingSegment (lengthDistance E h) x o c)
    (huniq : ∀ d : unitInterval → M,
      IsMinimizingSegment (lengthDistance E h) x o d → d = c) :
    Tendsto (fun j => cs j (ts j)) atTop (𝓝 (c t)) := by
  rw [hmetric] at hcs hc huniq
  letI : ProperSpace E := FiniteDimensional.proper ℝ E
  letI : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace E M
  rw [tendsto_iff_ultrafilter]
  intro U hU
  exact evaluation_along_ultrafilter U o (hx.mono_left hU) (ht.mono_left hU)
    cs hcs c hc huniq

end NzLean.NonlinearHarmonicMetrics.StableMinimizingSegments
