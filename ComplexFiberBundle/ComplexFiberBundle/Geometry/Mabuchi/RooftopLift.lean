import ComplexFiberBundle.Geometry.Mabuchi.RooftopPatch
import ComplexFiberBundle.Geometry.Mabuchi.RegularizedHessian

noncomputable section
open Set Metric Filter Topology
open scoped Manifold ContDiff
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open ComplexFiberBundle.Geometry.Mabuchi.Orbit

namespace ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
    [MeasurableSpace Y] {Ω : Forms n Y} {u v w : Y → ℝ}


variable [T2Space Y]

/-- Lift strict local approximations to global strict potentials under
two obstacles. On the inner ball only a constant is subtracted, so all
derivatives of positive order are preserved there. -/
theorem rooftop_lift (_hu : Endpoint Ω u) (_hv : Endpoint Ω v) (hw : Endpoint Ω w)
    (hgap : ∀ y, w y < min (u y) (v y)) (c : Patch n Y) (x : Coord n)
    {r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ) (hdom : ball x (4*r) ⊆ c.dom)
    (U : Coord n → ℝ)
    (hU : ∀ z ∈ ball x ((5/2)*r), U z ≤ min (u (c.param z)) (v (c.param z)))
    (houter : ∀ z ∈ ball x ((5/2)*r), 2*r ≤ dist z x → U z = w (c.param z))
    (hinner : ∀ z ∈ ball x r, w (c.param z) + δ ≤ U z)
    (p : ℕ → Coord n → ℝ)
    (hp : ∀ j, ContDiffOn ℝ ∞ (p j) (ball x ((5/2)*r)))
    (hpos : ∀ j, ∀ z ∈ ball x ((5/2)*r), ∀ a : Coord n, a ≠ 0 →
      0 < 2 * Ω c z a (Complex.I • a) + fderiv ℝ (fderiv ℝ (p j)) z a a +
        fderiv ℝ (fderiv ℝ (p j)) z (Complex.I • a) (Complex.I • a))
    (ht : TendstoUniformlyOn p U atTop (ball x ((5/2)*r))) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∃ (F : Y → ℝ) (b : ℝ), |b| < ε ∧ Endpoint Ω F ∧
      (∀ y, w y ≤ F y ∧ F y < min (u y) (v y)) ∧ ∀ z ∈ ball x r, F (c.param z) = p j z - b := by
  intro ε hε
  let t := min ε δ / 8
  have ht₀ : 0 < t := by unfold t; positivity
  have ht₁ : 3*t < ε := by unfold t; linarith [min_le_left ε δ]
  have ht₂ : 5*t < δ := by unfold t; linarith [min_le_right ε δ]
  let S := (5/2)*r
  have hRS : 2*r < S := by unfold S; linarith
  have hs : ball x S ⊆ c.dom :=
    (ball_subset_ball (show S ≤ 4*r by unfold S; linarith)).trans hdom
  have hi : ball x r ⊆ ball x S := ball_subset_ball (by linarith)
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp ht t ht₀] with j hj
  have hclose (z : Coord n) (hz : z ∈ ball x S) :
      -t < U z - p j z ∧ U z - p j z < t :=
    abs_lt.mp (by rw [← Real.dist_eq]; exact hj z hz)
  let P := fun z => p j z - 3*t
  let W := w ∘ c.param
  let q := fun z => smoothMax t (P z) (W z)
  have hP (z : Coord n) (hz : z ∈ ball x S) : ContDiffAt ℝ ∞ P z :=
    ((hp j).contDiffAt (isOpen_ball.mem_nhds hz)).sub contDiffAt_const
  have hW (z : Coord n) (hz : z ∈ ball x S) : ContDiffAt ℝ ∞ W z :=
    (hw.smooth.2 c).contDiffAt (c.openDom.mem_nhds (hs hz))
  have hq : ContDiffOn ℝ ∞ q (ball x S) :=
    fun z hz => (smoothMax_contDiffAt t (hP z hz) (hW z hz)).contDiffWithinAt
  have hd : fderiv ℝ P = fderiv ℝ (p j) := funext fun _ => fderiv_sub_const _
  have hstrict (z : Coord n) (hz : z ∈ ball x S) (a : Coord n) (ha : a ≠ 0) :
      0 < 2 * Ω c z a (Complex.I • a) + fderiv ℝ (fderiv ℝ q) z a a +
        fderiv ℝ (fderiv ℝ q) z (Complex.I • a) (Complex.I • a) := by
    apply smoothMax_strict ht₀ (hP z hz) (hW z hz) a (Complex.I • a)
    · rw [hd]
      exact hpos j z hz a ha
    · exact (ddc_strict_iff Ω w c z a).mp (hw.strict_at c z (hs hz) a ha)
  have he (z : Coord n) (hz : z ∈ ball x S) (hrz : 2*r ≤ dist z x) :
      q z = w (c.param z) := by
    apply smoothMax_right ht₀ (x := P z)
    change p j z - 3*t + t ≤ w (c.param z)
    linarith only [ht₀,(hclose z hz).1,houter z hz hrz]
  obtain ⟨F,hF,heq,hout⟩ := endpoint_patch hw c x hRS hs q hq hstrict he
  refine ⟨F,3*t,by rw [abs_of_pos (by positivity)]; exact ht₁,hF,?_,?_⟩
  · intro y
    by_cases h : y ∈ c.param '' ball x S
    · obtain ⟨z,hz,rfl⟩ := h
      rw [heq z hz]
      refine ⟨(le_max_right _ _).trans (smoothMax_bound ht₀ (P z) (W z)).1,?_⟩
      apply lt_of_le_of_lt (smoothMax_le ht₀ (P z) (W z))
      refine max_lt ?_ (hgap _)
      unfold P
      linarith only [ht₀,(hclose z hz).1,hU z hz]
    · rw [hout y h]
      exact ⟨le_rfl,hgap y⟩
  · intro z hz
    rw [heq z (hi hz)]
    apply smoothMax_left ht₀ (y := W z)
    change w (c.param z) + t ≤ p j z - 3*t
    linarith only [ht₂,(hclose z (hi hz)).2,hinner z hz]

end ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic
end
