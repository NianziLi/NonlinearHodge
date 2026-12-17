import ComplexFiberBundle.Geometry.Mabuchi.StripBarrier
import ComplexFiberBundle.Geometry.Mabuchi.StripConvex
import ComplexFiberBundle.Geometry.Mabuchi.EnvelopeMeasure

noncomputable section
open Filter Set Topology
open scoped Manifold ContDiff
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
namespace ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
    [MeasurableSpace Y] {Ω : Forms n Y} {u v : Y → ℝ}

variable {a b : ℝ → Y → ℝ} {M : ℝ}
namespace Controlled

theorem start (ha : Controlled Ω u v M a) (y : Y) : a 0 y = u y :=
  le_antisymm (ha.subgeodesic.start y) (by simpa using ha.left 0 y)

theorem finish (ha : Controlled Ω u v M a) (y : Y) : a 1 y = v y :=
  le_antisymm (ha.subgeodesic.finish y) (by simpa using ha.right 1 y)

private lemma lower (ha : Controlled Ω u v M a) (y : Y) {t : ℝ} (ht : 0 < t) :
    -M ≤ (a t y - a 0 y) / (t - 0) := by
  rw [ha.start y,sub_zero,le_div_iff₀ ht]
  linarith [ha.left t y]

private lemma upper (ha : Controlled Ω u v M a) (y : Y) {t : ℝ} (ht : t < 1) :
    (a 1 y - a t y) / (1 - t) ≤ M := by
  rw [ha.finish y,div_le_iff₀ (sub_pos.mpr ht)]
  linarith [ha.right t y]

theorem slope_bound (ha : Controlled Ω u v M a) {s t : ℝ}
    (hs : s ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) (hst : s < t) (y : Y) :
    |slope (fun r => a r y) s t| ≤ M := by
  rw [slope_def_field,abs_le]
  constructor
  · rcases eq_or_lt_of_le hs.1 with h|h
    · subst s
      exact ha.lower y hst
    exact (ha.lower y h).trans ((ha.subgeodesic.convex y).slope_mono_adjacent
      (left_mem_Icc.mpr zero_le_one) ht h hst)
  · rcases eq_or_lt_of_le ht.2 with h|h
    · subst t
      exact ha.upper y hst
    exact ((ha.subgeodesic.convex y).slope_mono_adjacent hs
      (right_mem_Icc.mpr zero_le_one) hst h).trans (ha.upper y h)

theorem lipschitz (ha : Controlled Ω u v M a) {s t : ℝ}
    (hs : s ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) (y : Y) :
    |a s y - a t y| ≤ M * |s-t| := by
  have h {x z : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hz : z ∈ Icc (0:ℝ) 1)
      (hxz : x < z) : |a z y - a x y| ≤ M * |z-x| := by
    have hk := ha.slope_bound hx hz hxz y
    rw [slope_def_field,abs_div,div_le_iff₀ (abs_pos.mpr (sub_pos.mpr hxz).ne')] at hk
    exact hk
  rcases lt_trichotomy s t with hst|hst|hst
  · rw [abs_sub_comm,abs_sub_comm s t]
    exact h hs ht hst
  · simp [hst]
  exact h ht hs hst

variable [BorelSpace Y] [IsManifold 𝓘(ℂ,Coord n) ∞ Y]

open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative

theorem time_smooth (ha : Controlled Ω u v M a) {t : ℝ}
    (ht : t ∈ Ioo (0:ℝ) 1) (y : Y) : ContDiffAt ℝ ∞ (fun r => a r y) t := by
  obtain ⟨c,z,hz,rfl⟩ := patchCover (n := n) y
  have hs := (ha.subgeodesic.smooth c).contDiffAt
    ((isOpen_Ioo.prod c.openDom).mem_nhds (show (t,z) ∈ _ from ⟨ht,hz⟩))
  exact hs.comp t (contDiffAt_id.prodMk contDiffAt_const)

theorem deriv_bound (ha : Controlled Ω u v M a) {t : ℝ}
    (ht : t ∈ Ioo (0:ℝ) 1) (y : Y) : |deriv (fun r => a r y) t| ≤ M := by
  have hd := (ha.time_smooth ht y).differentiableAt (by simp)
  have hc := ha.subgeodesic.convex y
  have ht' : t ∈ Icc (0:ℝ) 1 := Ioo_subset_Icc_self ht
  apply abs_le.mpr
  constructor
  · apply le_trans _ (hc.slope_le_deriv (left_mem_Icc.mpr zero_le_one) ht' ht.1 hd)
    rw [slope_def_field]
    exact ha.lower y ht.1
  apply le_trans (hc.deriv_le_slope ht' (right_mem_Icc.mpr zero_le_one) ht.2 hd)
  rw [slope_def_field]
  exact ha.upper y ht.2

theorem continuousOn (ha : Controlled Ω u v M a) (hu : Endpoint Ω u) (hv : Endpoint Ω v) :
    ContinuousOn (fun p : ℝ × Y => a p.1 p.2) (Icc (0:ℝ) 1 ×ˢ univ) := by
  apply Metric.continuousOn_iff'.mpr
  intro p hp ε he
  have h : Continuous (a p.1) := by
    rcases eq_or_lt_of_le hp.1.1 with ht|ht
    · rw [← ht,funext ha.start]
      exact hu.smooth.1
    rcases eq_or_lt_of_le hp.1.2 with hs|hs
    · rw [hs,funext ha.finish]
      exact hv.smooth.1
    exact ha.subgeodesic.continuous ⟨ht,hs⟩
  let F := fun q : ℝ × Y => M * |q.1 - p.1| + |a p.1 q.2 - a p.1 p.2|
  have hc : Continuous F := by unfold F; fun_prop
  have hε : F p < ε := by simpa [F] using he
  filter_upwards [eventually_mem_nhdsWithin,
    ((hc.tendsto p).eventually (gt_mem_nhds hε)).filter_mono nhdsWithin_le_nhds] with q hq hq'
  rw [Real.dist_eq]
  exact lt_of_le_of_lt ((abs_sub_le _ (a p.1 q.2) _).trans
    (add_le_add (ha.lipschitz hq.1 hp.1 q.2) le_rfl)) hq'

theorem local_raise (ha : Controlled Ω u v M a)
    (hs : ∀ c : Patch n Y, ContDiffOn ℝ ∞ (localPath c b) (Ioo (0:ℝ) 1 ×ˢ c.dom))
    (hm : ∀ (c : Patch n Y) p, p ∈ Ioo (0:ℝ) 1 ×ˢ c.dom → Mixed Ω c (localPath c b) p)
    (h₀ : ∀ᶠ t in 𝓝 (0:ℝ), b t = a t) (h₁ : ∀ᶠ t in 𝓝 (1:ℝ), b t = a t)
    (h : ∀ t y, a t y ≤ b t y) : Controlled Ω u v M b :=
  ⟨subgeodesic_of_local ha.subgeodesic b hs hm h₀ h₁,
    fun t y => (ha.left t y).trans (h t y),fun t y => (ha.right t y).trans (h t y)⟩

end Controlled

def barrierSlope (u v : Y → ℝ) : ℝ := sSup (range fun y => |u y - v y|) + 2

theorem barrierSlope_bound [CompactSpace Y] (hu : Endpoint Ω u) (hv : Endpoint Ω v)
    (y : Y) : |u y - v y| + 2 ≤ barrierSlope u v := by
  obtain ⟨B,_,hB⟩ := endpoint_bound hu hv
  have hb : BddAbove (range fun z => |u z - v z|) := by
    refine ⟨B,?_⟩
    rintro _ ⟨z,rfl⟩
    exact hB z
  exact add_le_add (le_csSup hb ⟨y,rfl⟩) le_rfl

theorem envelope_approximation [CompactSpace Y] [BorelSpace Y] [IsManifold 𝓘(ℂ,Coord n) ∞ Y]
    (hu : Endpoint Ω u) (hv : Endpoint Ω v) (hM : ∀ y, |u y - v y| + 2 ≤ M)
    {ε : ℝ} (he : 0 < ε) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (y : Y) :
    ∃ a, Controlled Ω u v M a ∧
      ContinuousOn (fun p : ℝ × Y => a p.1 p.2) (Icc (0:ℝ) 1 ×ˢ univ) ∧
      (∀ r ∈ Ioo (0:ℝ) 1, ∀ z, |deriv (fun s => a s z) r| ≤ M) ∧
      |envelope Ω u v t y - a t y| < ε := by
  obtain ⟨a,ha,h⟩ := controlled_approximation hu hv hM he t y
  refine ⟨a,ha,ha.continuousOn hu hv,fun _ hr => ha.deriv_bound hr,?_⟩
  rw [abs_of_nonneg (sub_nonneg.mpr (ha.subgeodesic.le_envelope ht y))]
  linarith only [h]

end ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic
end
