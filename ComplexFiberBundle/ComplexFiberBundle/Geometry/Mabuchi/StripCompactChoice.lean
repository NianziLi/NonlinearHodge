import ComplexFiberBundle.Geometry.Mabuchi.StripMax
import ComplexFiberBundle.Geometry.Mabuchi.EnvelopeBounds

noncomputable section
open Filter Set
open scoped Manifold ContDiff Topology
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
namespace ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ}
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
    [MeasurableSpace Y] {Ω : Forms n Y} {u : Y → ℝ}

open Metric
variable [CompactSpace Y]

/-- Use one admissible strip path to dominate a continuous function
strictly below the envelope on a compact subset of a coordinate patch. -/
theorem subgeodesic_above_compact (hu : Endpoint Ω u) (hv : Endpoint Ω v)
    (c : Patch n Y) {K : Set (ℝ × Coord n)} (hK : IsCompact K)
    (hsub : K ⊆ Ioo (0:ℝ) 1 ×ˢ c.dom) {Q : ℝ × Coord n → ℝ} (hQ : Continuous Q)
    (h : ∀ y ∈ K, Q y < localPath c (envelope Ω u v) y) :
    ∃ a, Subgeodesic Ω u v a ∧ ∀ y ∈ K, Q y < localPath c a y := by
  classical
  have hex (y : K) : ∃ a, Subgeodesic Ω u v a ∧ Q y.val < localPath c a y.val := by
    obtain ⟨_,⟨a,ha,rfl⟩,hb⟩ := exists_lt_of_lt_csSup
      (values_nonempty hu hv y.val.1 (c.param y.val.2)) (h y.val y.property)
    exact ⟨a,ha,hb⟩
  choose F hF hgt using hex
  let δ := fun y : K => (localPath c (F y) y.val - Q y.val) / 2
  have hd (y : K) : 0 < δ y := half_pos (sub_pos.mpr (hgt y))
  let U := fun i : K => interior {y | Q y < localPath c (F i) y - δ i}
  have hU (i : K) : IsOpen (U i) := isOpen_interior
  have hc : K ⊆ ⋃ i, U i := by
    intro y hy
    let i : K := ⟨y,hy⟩
    refine mem_iUnion.mpr ⟨i,mem_interior_iff_mem_nhds.mpr ?_⟩
    have hs : ContinuousAt (fun w => localPath c (F i) w - δ i) y :=
      (((hF i).smooth c).contDiffAt ((isOpen_Ioo.prod c.openDom).mem_nhds
        (hsub hy))).continuousAt.sub continuousAt_const
    have hi : Q y < localPath c (F i) y - δ i := by
      change Q i.val < localPath c (F i) i.val - (localPath c (F i) i.val - Q i.val)/2
      linarith only [hgt i]
    exact hQ.continuousAt.eventually_lt hs hi
  obtain ⟨s,hs⟩ := hK.elim_finite_subcover U hU hc
  have combine (t : Finset K) :
      ∃ a, Subgeodesic Ω u v a ∧ ∀ i ∈ t, ∀ y ∈ U i, Q y < localPath c a y := by
    induction t using Finset.induction_on with
    | empty =>
      obtain ⟨_,a,ha,_⟩ := values_nonempty hu hv 0 (c.param 0)
      exact ⟨a,ha,by simp⟩
    | @insert i t _ ih =>
      obtain ⟨a,ha,ha'⟩ := ih
      refine ⟨_,subgeodesic_max (hF i) ha (hd i),?_⟩
      intro j hj y hy
      have hb := (smoothMax_bound (hd i) (localPath c (F i) y - δ i) (localPath c a y)).1
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact lt_of_lt_of_le (interior_subset hy) ((le_max_left _ _).trans hb)
      · exact (ha' j hj y hy).trans_le ((le_max_right _ _).trans hb)
  obtain ⟨a,ha,ha'⟩ := combine s
  refine ⟨a,ha,?_⟩
  intro y hy
  obtain ⟨i,hi⟩ := mem_iUnion.mp (hs hy)
  obtain ⟨hi',hy'⟩ := mem_iUnion.mp hi
  exact ha' i hi' y hy'

/-- A uniform positive margin permits both raising the test and smoothing
the maximum without changing the path in a boundary neighborhood. -/
theorem subgeodesic_sphere_gap (hu : Endpoint Ω u) (hv : Endpoint Ω v)
    (c : Patch n Y) {p : ℝ × Coord n} {r : ℝ} (hr : 0 < r)
    (hsub : closedBall p r ⊆ Ioo (0:ℝ) 1 ×ˢ c.dom)
    {Q : ℝ × Coord n → ℝ} (hQ : Continuous Q)
    (h : ∀ y ∈ sphere p r, Q y < localPath c (envelope Ω u v) y) :
    ∃ (a : ℝ → Y → ℝ) (δ : ℝ), Subgeodesic Ω u v a ∧ 0 < δ ∧
      ∀ y ∈ sphere p r, Q y + δ + δ < localPath c a y := by
  have hs := sphere_subset_closedBall.trans hsub
  obtain ⟨a,ha,hgt⟩ := subgeodesic_above_compact hu hv c (isCompact_sphere p r) hs hQ h
  have hc : ContinuousOn (fun y => localPath c a y - Q y) (sphere p r) :=
    ((ha.smooth c).continuousOn.mono hs).sub hQ.continuousOn
  obtain ⟨b,hb,hmin⟩ := (isCompact_sphere p r).exists_isMinOn
    (NormedSpace.sphere_nonempty.mpr hr.le) hc
  refine ⟨a,(localPath c a b - Q b)/3,ha,div_pos (sub_pos.mpr (hgt b hb)) (by norm_num),?_⟩
  intro y hy
  have hle : localPath c a b - Q b ≤ localPath c a y - Q y := hmin hy
  linarith only [hle,hgt b hb]

end ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic
end
