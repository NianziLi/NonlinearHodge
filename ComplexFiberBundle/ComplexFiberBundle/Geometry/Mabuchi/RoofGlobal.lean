import ComplexFiberBundle.Geometry.Mabuchi.RoofTransfer
import ComplexFiberBundle.Geometry.Mabuchi.RooftopLift
import ComplexFiberBundle.Geometry.Mabuchi.RoofForm
import ComplexFiberBundle.Geometry.Mabuchi.LocalObstacle

noncomputable section
open Filter Set Topology
open scoped Manifold ContDiff
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
namespace ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y] {Ω : Forms n Y} {u v : Y → ℝ}


open Metric

variable {w : Y → ℝ} {A : Forms n Y}

theorem roof_lift_local_form (c : Patch n Y)
    {D : Set (Coord n)} (hD : IsOpen D) (hd : D ⊆ c.dom)
    {p : Coord n → ℝ} (hp : ContDiffOn ℝ ∞ p D) {b : ℝ}
    (he : ∀ z ∈ D, w (c.param z) = p z - b)
    (hA : ∀ (c : Patch n Y) z, z ∈ c.dom → ∀ a b,
      A c z a b = Ω c z a b + ddc w c z a b)
    (z : Coord n) (hz : z ∈ D) :
    A c z = roofForm (Ω c z) (fderiv ℝ (fderiv ℝ p) z) := by
  have h : fderiv ℝ (w ∘ c.param) =ᶠ[𝓝 z] fderiv ℝ p := by
    filter_upwards [hD.mem_nhds hz] with y hy
    have he' : w ∘ c.param =ᶠ[𝓝 y] fun z => p z - b := by
      filter_upwards [hD.mem_nhds hy] with a ha using he a ha
    exact he'.fderiv_eq.trans
      ((((hp.contDiffAt (hD.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt.sub_const b).fderiv)
  apply ContinuousLinearMap.ext
  intro a
  apply ContinuousLinearMap.ext
  intro d
  rw [hA c z (hd hz),← roofForm_smooth,h.fderiv_eq]

variable [T2Space Y]

/-- Smooth local approximations give true global improvements of the
initial trial. They retain the prescribed local volume matrix because
the gluing changes the potential only by a constant on the inner ball. -/
theorem global_realizations (hu : Endpoint Ω u) (hv : Endpoint Ω v) (hw : Endpoint Ω w)
    (hgap : ∀ y, w y < min (u y) (v y))
    (c : Patch n Y) (x : Coord n) {r δ : ℝ} (hr : 0 < r)
    (hδ : 0 < δ) (hdom : ball x (4*r) ⊆ c.dom) (U : Coord n → ℝ)
    (hU : ∀ z ∈ ball x ((5/2)*r), U z ≤ min (u (c.param z)) (v (c.param z)))
    (houter : ∀ z ∈ ball x ((5/2)*r), 2*r ≤ dist z x → U z = w (c.param z))
    (hinner : ∀ z ∈ ball x r, w (c.param z) + δ ≤ U z)
    (p : ℕ → Coord n → ℝ)
    (hp : ∀ j, ContDiffOn ℝ ∞ (p j) (ball x ((5/2)*r)))
    (hpos : ∀ j, ∀ z ∈ ball x ((5/2)*r), LocalRoof.Strict (Ω c) (p j) z)
    (ht : TendstoUniformlyOn p U atTop (ball x ((5/2)*r))) :
    (∀ z ∈ ball x r, U z ≤ rooftop Ω u v (c.param z)) ∧
    ∀ᶠ j in atTop, ∃ (F : Y → ℝ) (A : Forms n Y), Endpoint Ω F ∧
      (∀ y, w y ≤ F y ∧ F y < min (u y) (v y)) ∧ Kahler A ∧
      (∀ (d : Patch n Y) z, z ∈ d.dom → ∀ a b,
        A d z a b = Ω d z a b + ddc F d z a b) ∧
      ∀ z ∈ ball x r, A c z = roofForm (Ω c z) (fderiv ℝ (fderiv ℝ (p j)) z) := by
  have hl := rooftop_lift hu hv hw hgap c x hr hδ hdom U hU houter hinner p hp hpos ht
  have hi : ball x r ⊆ ball x ((5/2)*r) := ball_subset_ball (by linarith)
  refine ⟨local_le_rooftop c (ht.mono hi) hl,?_⟩
  filter_upwards [hl 1 zero_lt_one] with j hj
  obtain ⟨F,b,_,hF,hg,he⟩ := hj
  obtain ⟨A,hA,ha⟩ := hF.positive
  exact ⟨F,A,hF,hg,hA,ha,roof_lift_local_form c isOpen_ball
    ((ball_subset_ball (by linarith : r ≤ 4*r)).trans hdom) ((hp j).mono hi) he ha⟩

end ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic
end
