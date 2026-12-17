import ComplexFiberBundle.Geometry.Mabuchi.RoofAubinSegment
import ComplexFiberBundle.Geometry.Mabuchi.RoofContact

noncomputable section
open Filter Set Topology MeasureTheory
open scoped Manifold ContDiff
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
namespace ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  [IsManifold 𝓘(ℂ,Coord n) ∞ Y]

open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.Mabuchi
open Orbit IntegralTransport PotentialConnection GeodesicTrace VolumeComparison
open Aubin MongeAmpere

variable {Ω A B : Forms n Y} {u v : Y → ℝ}


/-- Strict smooth lower obstacles in the original class. -/
def StrictBelow (Ω : Forms n Y) (u v w : Y → ℝ) : Prop :=
  Endpoint Ω w ∧ ∀ y, w y < u y ∧ w y < v y

omit [BorelSpace Y] [CompactSpace Y] [T2Space Y] [IsManifold 𝓘(ℂ,Coord n) ∞ Y] in
theorem sum_kahler (hΩ : Kahler Ω) (hA : Kahler A) : Kahler (Ω + A) := by
  have hs (c : Patch n Y) (z a b : Coord n) :
      (Ω + A) c z a b = Ω c z a b + A c z a b := rfl
  constructor
  · intro c
    obtain ⟨hΩc,hΩz,hΩp⟩ := hΩ.1 c
    obtain ⟨hAc,hAz,hAp⟩ := hA.1 c
    refine ⟨hΩc.add hAc,?_,?_⟩
    · intro z hz
      change Ω c z + A c z = 0
      rw [hΩz z hz,hAz z hz]
      ext a b
      exact add_zero (0:ℝ)
    intro z hz
    obtain ⟨h₁,h₂,h₃,h₄⟩ := hΩp z hz
    obtain ⟨k₁,k₂,k₃,k₄⟩ := hAp z hz
    refine ⟨fun a => by rw [hs,h₁,k₁,add_zero],
      fun a b => by rw [hs,hs,h₂,k₂],fun a ha => add_pos (h₃ a ha) (k₃ a ha),?_⟩
    intro a b d
    have dp := ((hΩc.contDiffAt (c.openDom.mem_nhds hz)).differentiableAt
      (by simp)).hasFDerivAt
    have dq := ((hAc.contDiffAt (c.openDom.mem_nhds hz)).differentiableAt
      (by simp)).hasFDerivAt
    have dh : fderiv ℝ ((Ω + A) c) z = fderiv ℝ (Ω c) z + fderiv ℝ (A c) z :=
      (dp.add dq).fderiv
    rw [dh]
    simp only [add_apply]
    linear_combination h₄ a b d + k₄ a b d
  · intro c d z g hz hw hdiff he a b
    rw [hs,hs,hΩ.2 c d z g hz hw hdiff he,hA.2 c d z g hz hw hdiff he]

omit [BorelSpace Y] [CompactSpace Y] [T2Space Y] [IsManifold 𝓘(ℂ,Coord n) ∞ Y] in
theorem Endpoint.double (hu : Endpoint Ω u) : Endpoint ((2:ℝ) • Ω) u := by
  obtain ⟨A,hA,he⟩ := hu.positive
  have hsum : (2:ℝ) • Ω = Ω + Ω := by
    funext c z
    ext a b
    exact two_mul (Ω c z a b)
  refine ⟨by rw [hsum]; exact sum_kahler hu.base hu.base,
    hu.smooth,Ω + A,sum_kahler hu.base hA,?_⟩
  intro c z hz a b
  change Ω c z a b + A c z a b = 2 * Ω c z a b + ddc u c z a b
  rw [he c z hz]
  ring

theorem Endpoint.AM_mono (hu : Endpoint Ω u) (hv : Endpoint Ω v)
    (h : ∀ y, u y ≤ v y) : AM Ω u ≤ AM Ω v := by
  obtain ⟨A,hA,ha⟩ := hu.positive
  obtain ⟨B,hB,hb⟩ := hv.positive
  exact WeakGeodesic.AM_mono hu.base hu.smooth hv.smooth hA hB ha hb h

/-- A single sequence of smooth strict competitors in the original class
maximizes energy for the doubled class to any prescribed accuracy. -/
theorem roof_near_sup (hu : Endpoint Ω u) (hv : Endpoint Ω v) :
    ∃ (w : ℕ → Y → ℝ) (A : ℕ → Forms n Y),
      (∀ j, StrictBelow Ω u v (w j)) ∧ (∀ j, Kahler (A j)) ∧
      (∀ j (c : Patch n Y) z, z ∈ c.dom → ∀ a b,
        A j c z a b = Ω c z a b + ddc (w j) c z a b) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ w', StrictBelow Ω u v w' →
        AM ((2:ℝ) • Ω) w' ≤ AM ((2:ℝ) • Ω) (w j) + ε := by
  let S := {r : ℝ | ∃ w, StrictBelow Ω u v w ∧ AM ((2:ℝ) • Ω) w = r}
  have ne : S.Nonempty := by
    obtain ⟨w,hw⟩ := below_nonempty hu hv
    refine ⟨_,_,⟨hw.1.shift (-1),fun y => ?_⟩,rfl⟩
    exact ⟨lt_of_lt_of_le (by linarith) (hw.2 y).1,lt_of_lt_of_le (by linarith) (hw.2 y).2⟩
  have bdd : BddAbove S := by
    refine ⟨AM ((2:ℝ) • Ω) u,?_⟩
    rintro _ ⟨w,hw,rfl⟩
    exact hw.1.double.AM_mono hu.double (fun y => (hw.2 y).1.le)
  have h : ∀ j : ℕ, ∃ w, StrictBelow Ω u v w ∧
      sSup S - 1 / ((j:ℝ) + 1) < AM ((2:ℝ) • Ω) w := by
    intro j
    obtain ⟨_,⟨w,hw,rfl⟩,h⟩ := exists_lt_of_lt_csSup ne
      (sub_lt_self (sSup S) (show (0:ℝ) < 1 / ((j:ℝ) + 1) by positivity))
    exact ⟨w,hw,h⟩
  choose w hw ha using h
  choose A hA he using fun j => (hw j).1.positive
  refine ⟨w,A,hw,hA,he,?_⟩
  intro ε hε
  filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually
    (Iio_mem_nhds hε)] with j hj
  intro w' hw'
  have hle : AM ((2:ℝ) • Ω) w' ≤ sSup S := le_csSup bdd ⟨w',hw',rfl⟩
  change 1 / ((j:ℝ) + 1) < ε at hj
  linarith [ha j]

end ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic
end
