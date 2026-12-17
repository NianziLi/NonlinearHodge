import ComplexFiberBundle.Geometry.Mabuchi.RoofContact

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

variable {w : Y → ℝ}

/-- A sequence glued into global strict competitors keeps the local
limit below the global rooftop wherever the gluing loss can be made
arbitrarily small. -/
theorem local_le_rooftop
    (c : Patch n Y) {D : Set (Coord n)} {p : ℕ → Coord n → ℝ} {U : Coord n → ℝ}
    (ht : TendstoUniformlyOn p U atTop D)
    (hg : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∃ (F : Y → ℝ) (b : ℝ),
      |b| < ε ∧ Endpoint Ω F ∧
      (∀ y, w y ≤ F y ∧ F y < min (u y) (v y)) ∧
      ∀ z ∈ D, F (c.param z) = p j z - b)
    (z : Coord n) (hz : z ∈ D) :
    U z ≤ rooftop Ω u v (c.param z) := by
  by_contra! h
  let δ := (U z - rooftop Ω u v (c.param z))/2
  have hd : 0 < δ := by unfold δ; linarith
  have he : ∀ᶠ j in atTop, U z - δ < p j z :=
    (ht.tendsto_at hz).eventually (Ioi_mem_nhds (sub_lt_self _ hd))
  obtain ⟨j,⟨F,b,hb,hF,hle,hp⟩,hj⟩ := ((hg δ hd).and he).exists
  have hf : Below Ω u v F := ⟨hF,fun y => le_min_iff.mp (hle y).2.le⟩
  have hh := hf.le_rooftop (c.param z)
  rw [hp z hz] at hh
  have hb' := (abs_lt.mp hb).2
  unfold δ at hj hb'
  linarith

variable [CompactSpace Y]

/-- Contact with either local obstacle is also global contact. -/
theorem rooftop_transfer (hu : Endpoint Ω u) (hv : Endpoint Ω v)
    (c : Patch n Y) {D : Set (Coord n)} {U : Coord n → ℝ}
    (hle : ∀ z ∈ D, U z ≤ rooftop Ω u v (c.param z)) :
    (∀ z ∈ D, U z = u (c.param z) → rooftop Ω u v (c.param z) = u (c.param z)) ∧
    (∀ z ∈ D, U z = v (c.param z) → rooftop Ω u v (c.param z) = v (c.param z)) := by
  constructor
  · intro z hz he
    exact le_antisymm ((rooftop_le hu hv _).trans (min_le_left _ _)) (he ▸ hle z hz)
  · intro z hz he
    exact le_antisymm ((rooftop_le hu hv _).trans (min_le_right _ _)) (he ▸ hle z hz)

variable [BorelSpace Y]

theorem rooftop_contact_measurable (hu : Endpoint Ω u) (hv : Endpoint Ω v) :
    MeasurableSet {y | rooftop Ω u v y = u y} ∧
      MeasurableSet {y | rooftop Ω u v y = v y} :=
  ⟨measurableSet_eq_fun (rooftop_lowerSemicontinuous hu hv).measurable hu.smooth.1.measurable,
   measurableSet_eq_fun (rooftop_lowerSemicontinuous hu hv).measurable hv.smooth.1.measurable⟩

end ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic
end
