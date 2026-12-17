import ComplexFiberBundle.Geometry.Mabuchi.StripStrict
import ComplexFiberBundle.Geometry.Mabuchi.EnvelopeBounds
import Mathlib.Topology.Semicontinuity.Basic

noncomputable section
open Filter Set Metric
open scoped Manifold ContDiff Topology
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
namespace ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic.StripShift

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y] {Ω A : Forms n Y} {u v : Y → ℝ} {a : ℝ → Y → ℝ}
  {c : Patch n Y} {z h x : Coord n} {r K L M : ℝ}


variable [CompactSpace Y]

omit [CompactSpace Y] in
theorem time_gap (hu : Endpoint Ω u) (hv : Endpoint Ω v)
    (hb : ∀ y, |u y - v y| ≤ M) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (y : Y) :
    chord u v t y - envelope Ω u v t y ≤ 2 * M * (t * (1 - t)) * 2 := by
  have h₁ := (left_barrier hu hb).le_envelope ht y
  have h₂ := (right_barrier hv hb).le_envelope ht y
  have hm := (abs_nonneg _).trans (hb y)
  obtain ⟨h₃,h₄⟩ := abs_le.mp (hb y)
  unfold chord
  rcases le_total t (1-t) with he|he
  · have h := mul_nonneg (mul_nonneg hm ht.1) (sub_nonneg.mpr he)
    linarith [mul_le_mul_of_nonneg_left h₃ ht.1]
  · have h := mul_nonneg (mul_nonneg hm (sub_nonneg.mpr ht.2)) (sub_nonneg.mpr he)
    linarith [mul_le_mul_of_nonneg_left h₄ (sub_nonneg.mpr ht.2)]

/-- Comparison on a closed cylinder. Competitors need no boundary
continuity, only the affine chord bound at both ends. -/
theorem compare_strip (hu : Endpoint Ω u) (hv : Endpoint Ω v)
    {F : ℝ × Coord n → ℝ} (hc : closedBall z r ⊆ c.dom)
    (hf : ∀ p ∈ Ioo (0:ℝ) 1 ×ˢ closedBall z r, ContDiffAt ℝ ∞ F p)
    (htop : ∀ p ∈ Icc (0:ℝ) 1 ×ˢ closedBall z r, F p ≤ chord u v p.1 (c.param p.2))
    (hside : ∀ p ∈ Ioo (0:ℝ) 1 ×ˢ sphere z r, F p ≤ localPath c (envelope Ω u v) p)
    (hn : ∀ p ∈ Ioo (0:ℝ) 1 ×ˢ ball z r, ¬ IsLocalMax (F - localPath c (envelope Ω u v)) p)
    (p : ℝ × Coord n) (hp : p ∈ Icc (0:ℝ) 1 ×ˢ closedBall z r) :
    F p ≤ localPath c (envelope Ω u v) p := by
  classical
  obtain ⟨N,_,hN⟩ := endpoint_bound hu hv
  let B : ℝ × Coord n → ℝ := fun q => 2 * N * (q.1 * (1 - q.1)) * 2
  have hB : Continuous B := by unfold B; fun_prop
  let D := Icc (0:ℝ) 1 ×ˢ closedBall z r
  let G := F - localPath c (envelope Ω u v)
  let g := fun q : ℝ × Coord n => if q.1 ∈ Ioo (0:ℝ) 1 then G q else 0
  have hmajor (q : ℝ × Coord n) (hq : q ∈ D) : G q ≤ B q :=
    (sub_le_sub_right (htop q hq) _).trans (time_gap hu hv hN hq.1 _)
  have hzero (q : ℝ × Coord n) (hq : q ∈ D) (h : q.1 ∉ Ioo (0:ℝ) 1) : B q = 0 := by
    have h' : q.1 = 0 ∨ q.1 = 1 := by
      have : q.1 ∈ Icc (0:ℝ) 1 := hq.1
      simp only [mem_Ioo, mem_Icc] at h this
      grind
    rcases h' with e|e <;> simp [B,e]
  have hg : UpperSemicontinuousOn g D := by
    intro q hq b hb
    by_cases h : q.1 ∈ Ioo (0:ℝ) 1
    · change (if q.1 ∈ Ioo (0:ℝ) 1 then G q else 0) < b at hb
      rw [ite_eq_left h] at hb
      have hs : F q - b < envelope Ω u v q.1 (c.param q.2) := sub_lt_comm.mp hb
      obtain ⟨_,⟨a,ha,rfl⟩,ht⟩ := exists_lt_of_lt_csSup
        (values_nonempty hu hv q.1 (c.param q.2)) hs
      have hq' : q ∈ Ioo (0:ℝ) 1 ×ˢ c.dom := ⟨h,hc hq.2⟩
      have hne := (isOpen_Ioo.prod c.openDom).mem_nhds hq'
      have hcont := (hf q ⟨h,hq.2⟩).continuousAt.sub
        ((ha.smooth c).contDiffAt hne).continuousAt
      have hl : (F - localPath c a) q < b := sub_lt_comm.mp ht
      filter_upwards [mem_nhdsWithin_of_mem_nhds hne,
        mem_nhdsWithin_of_mem_nhds (hcont.eventually (Iio_mem_nhds hl))] with w hw hw'
      simp only [g,ite_eq_left hw.1]
      exact lt_of_le_of_lt (sub_le_sub_left (ha.le_envelope (Ioo_subset_Icc_self hw.1) _) _) hw'
    · simp only [g,ite_eq_right h] at hb
      have hlt : B q < b := by rw [hzero q hq h]; exact hb
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
        (hB.continuousAt.eventually (Iio_mem_nhds hlt))] with w hw hw'
      by_cases hi : w.1 ∈ Ioo (0:ℝ) 1
      · exact (ite_eq_left hi : g w = G w).le.trans_lt ((hmajor w hw).trans_lt hw')
      · simpa only [g,ite_eq_right hi] using hb
  rw [← sub_nonpos]
  change G p ≤ 0
  by_contra! hpos
  have hi : p.1 ∈ Ioo (0:ℝ) 1 := by
    by_contra he
    exact hpos.not_ge ((hmajor p hp).trans (hzero p hp he).le)
  obtain ⟨q,hq,hmax⟩ := hg.exists_isMaxOn ⟨p,hp⟩ (isCompact_Icc.prod (isCompact_closedBall z r))
  have hqpos : 0 < g q := lt_of_lt_of_le (by simpa only [g,ite_eq_left hi] using hpos) (hmax hp)
  have hqt : q.1 ∈ Ioo (0:ℝ) 1 := by
    by_contra he
    exact lt_irrefl (0:ℝ) (by simpa only [g,ite_eq_right he] using hqpos)
  have heq : g q = G q := ite_eq_left hqt
  have hqx : q.2 ∈ ball z r := by
    rcases (mem_closedBall.mp hq.2).eq_or_lt with h|h
    · exact False.elim ((hqpos.trans_eq heq).not_ge (sub_nonpos.mpr (hside q ⟨hqt,h⟩)))
    exact mem_ball.mpr h
  have hd : Ioo (0:ℝ) 1 ×ˢ ball z r ∈ 𝓝 q :=
    (isOpen_Ioo.prod isOpen_ball).mem_nhds ⟨hqt,hqx⟩
  apply hn q ⟨hqt,hqx⟩
  filter_upwards [hd] with w hw
  have hm : g w ≤ g q := hmax (show w ∈ D from ⟨Ioo_subset_Icc_self hw.1,ball_subset_closedBall hw.2⟩)
  rwa [heq,show g w = G w from ite_eq_left hw.1] at hm

end ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic.StripShift
end
