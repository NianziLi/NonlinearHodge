import ComplexFiberBundle.Geometry.Mabuchi.RoofContact
import ComplexFiberBundle.Geometry.Mabuchi.LocalRoofUpper
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

noncomputable section
open Filter Set Topology
open scoped Manifold ContDiff
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
namespace ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y] {Ω : Forms n Y} {u v : Y → ℝ}


open Metric LocalRoof

variable {w : Y → ℝ}

/-- Express strict positivity in the strip Hessian normalization. -/
theorem Endpoint.strict_local (hu : Endpoint Ω u) (c : Patch n Y) (z : Coord n)
    (hz : z ∈ c.dom) : Strict (Ω c) (u ∘ c.param) z := by
  intro a ha
  obtain ⟨A,hA,he⟩ := hu.positive
  have hp := ((hA.1 c).2.2 z hz).2.2.1 a ha
  rw [he c z hz] at hp
  unfold ddc at hp
  dsimp only at hp
  rw [smul_smul,Complex.I_mul_I,neg_one_smul,map_neg,sub_neg_eq_add] at hp
  linarith

/-- On a single chart put a third obstacle above the two given ones in
the inner ball and equal to the current trial potential in the outer
collar. The inner lift and the outer collar allow simultaneous smoothing
and global gluing without any a priori global regularity of the rooftop. -/
theorem local_obstacle (hu : Endpoint Ω u) (hv : Endpoint Ω v) (hw : Endpoint Ω w)
    (hgap : ∀ y, w y < min (u y) (v y))
    (c : Patch n Y) (x : Coord n) {r : ℝ} (hr : 0 < r)
    (hdom : closedBall x (4*r) ⊆ c.dom) :
    ∃ (H b : Coord n → ℝ) (δ : ℝ), 0 < δ ∧
      ContDiffOn ℝ ∞ b (ball x (4*r)) ∧
      Candidate (Ω c) H x r (w ∘ c.param) ∧
      (∀ z ∈ ball x (4*r), H z = min (min (u (c.param z)) (v (c.param z))) (b z)) ∧
      (∀ z ∈ ball x (4*r), 2*r ≤ dist z x → H z = w (c.param z)) ∧
      (∀ z ∈ ball x r, H z = min (u (c.param z)) (v (c.param z))) ∧
      ∀ z ∈ ball x r, w (c.param z) + δ ≤ LocalRoof.envelope (Ω c) H x r z := by
  have hpert (φ : Coord n → ℝ) (hφ : ContDiff ℝ ∞ φ) :
      ∀ᶠ t : ℝ in 𝓝 0, ∀ z ∈ closedBall x (4*r),
        Strict (Ω c) (fun z => w (c.param z) + t * φ z) z :=
    positive_perturbation c.openDom (hu.base.1 c).1 (hw.smooth.2 c) (hw.strict_local c)
      hφ.contDiffOn (isCompact_closedBall x (4*r)) hdom
  let φ : ContDiffBump x := ⟨r,2*r,hr,by linarith⟩
  let d := fun z => min (u (c.param z)) (v (c.param z)) - w (c.param z)
  let K := closedBall x (4*r)
  have hc : IsCompact K := isCompact_closedBall _ _
  have hn : K.Nonempty := nonempty_closedBall.mpr (by positivity)
  have hd : ContinuousOn d K :=
    ((((hu.smooth.2 c).continuousOn).inf ((hv.smooth.2 c).continuousOn)).sub
      ((hw.smooth.2 c).continuousOn)).mono hdom
  obtain ⟨z₀,h₀,hlo⟩ := hc.exists_isMinOn hn hd
  obtain ⟨z₁,h₁,hhi⟩ := hc.exists_isMaxOn hn hd
  have hpos : 0 < d z₀ := sub_pos.mpr (hgap _)
  have hm : d z₀ ≤ d z₁ := hhi h₀
  have hpos' : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Ioo 0 (d z₀) := Ioo_mem_nhdsGT hpos
  obtain ⟨δ,hδ,hst⟩ := (hpos'.and
    ((hpert φ φ.contDiff).filter_mono nhdsWithin_le_nhds)).exists
  let b := fun z => w (c.param z) + d z₁ * φ z
  let H := fun z => min (min (u (c.param z)) (v (c.param z))) (b z)
  have hi : ball x (4*r) ⊆ c.dom := ball_subset_closedBall.trans hdom
  have hs : ContDiffOn ℝ ∞ (w ∘ c.param) (ball x (4*r)) := (hw.smooth.2 c).mono hi
  have hb : ContDiffOn ℝ ∞ b (ball x (4*r)) :=
    hs.add (contDiffOn_const.mul φ.contDiff.contDiffOn)
  have hw' (z) : w (c.param z) ≤ b z :=
    le_add_of_nonneg_right (mul_nonneg (hpos.le.trans hm) φ.nonneg)
  have hwc : Candidate (Ω c) H x r (w ∘ c.param) :=
    ⟨hs,fun z hz => hw.strict_local c z (hi hz),fun z _ => le_min (hgap _).le (hw' z)⟩
  have hc' : Candidate (Ω c) H x r (fun z => w (c.param z) + δ * φ z) := by
    refine ⟨hs.add (contDiffOn_const.mul φ.contDiff.contDiffOn),
      fun z hz => hst z (ball_subset_closedBall hz),?_⟩
    intro z hz
    apply le_min
    · have ht : δ * φ z ≤ d z :=
        (mul_le_of_le_one_right hδ.1.le φ.le_one).trans
          (hδ.2.le.trans (hlo (ball_subset_closedBall hz)))
      exact le_sub_iff_add_le'.mp ht
    · exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (hδ.2.le.trans hm) φ.nonneg)
  have inside : ball x r ⊆ ball x (4*r) := ball_subset_ball (by linarith)
  refine ⟨H,b,δ,hδ.1,hb,hwc,fun _ _ => rfl,?_,?_,?_⟩
  · intro z _ h
    unfold H b
    rw [φ.zero_of_le_dist h,mul_zero,add_zero,min_eq_right (hgap _).le]
  · intro z hz
    apply min_eq_left
    unfold b
    rw [φ.one_of_mem_closedBall (ball_subset_closedBall hz),mul_one]
    exact sub_le_iff_le_add'.mp (hhi (ball_subset_closedBall (inside hz)))
  · intro z hz
    have h := hc'.le_envelope (inside hz)
    simpa only [φ.one_of_mem_closedBall (ball_subset_closedBall hz),mul_one] using h

/-- All local input data for the differentiability and comparison steps.
The second-difference constant may depend on the current potential. -/
theorem roof_local_data (hu : Endpoint Ω u) (hv : Endpoint Ω v) (hw : Endpoint Ω w)
    (hgap : ∀ y, w y < min (u y) (v y))
    (c : Patch n Y) (x : Coord n) {r : ℝ} (hr : 0 < r)
    (hdom : closedBall x (4*r) ⊆ c.dom) :
    ∃ (H : Coord n → ℝ) (δ : ℝ), 0 < δ ∧
      Candidate (Ω c) H x r (w ∘ c.param) ∧
      (∀ z ∈ ball x r, H z = min (u (c.param z)) (v (c.param z))) ∧
      let U := LocalRoof.envelope (Ω c) H x r
      (∀ z ∈ ball x ((5/2)*r), U z ≤ min (u (c.param z)) (v (c.param z))) ∧
      (∀ z ∈ ball x ((5/2)*r), 2*r ≤ dist z x → U z = w (c.param z)) ∧
      (∀ z ∈ ball x r, w (c.param z) + δ ≤ U z) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ ball x (3*r), ∀ h : Coord n, ‖h‖ < r/4 →
        U (z+h) + U (z-h) - 2 * U z ≤ C * ‖h‖^2 := by
  obtain ⟨H,b,δ,hd,hb,hc,hH,ho,hi,hin⟩ := local_obstacle hu hv hw hgap c x hr hdom
  have sub : ball x ((5/2)*r) ⊆ ball x (4*r) := ball_subset_ball (by linarith)
  have dom : ball x (4*r) ⊆ c.dom := ball_subset_closedBall.trans hdom
  refine ⟨H,δ,hd,hc,hi,?_,?_,hin,?_⟩
  · intro z hz
    exact (LocalRoof.envelope_le hc (sub hz)).trans ((hH z (sub hz)).le.trans
      (min_le_left _ _))
  · intro z hz h
    exact le_antisymm ((LocalRoof.envelope_le hc (sub hz)).trans (ho z (sub hz) h).le)
      (hc.le_envelope (sub hz))
  · exact envelope_three hr ((hu.base.1 c).1.mono dom) hc ho
      ((hu.smooth.2 c).mono dom) ((hv.smooth.2 c).mono dom) hb hH

end ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic
end
