import ComplexFiberBundle.Geometry.Mabuchi.RoofContact
import ComplexFiberBundle.Geometry.Mabuchi.AubinMabuchi
import ComplexFiberBundle.Geometry.Mabuchi.RoofPartition

noncomputable section
open Filter Set Topology
open scoped Manifold ContDiff
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
namespace ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y] {Ω : Forms n Y} {u v : Y → ℝ}


open MeasureTheory Metric Orbit IntegralTransport
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative

variable [BorelSpace Y] [CompactSpace Y] [T2Space Y] [IsManifold 𝓘(ℂ,Coord n) ∞ Y]
  {w : Y → ℝ} {A B : Forms n Y}


omit [CompactSpace Y] [T2Space Y] in
/-- Each center has a chart with room for the collar of the local obstacle. -/
theorem roof_patch (y : Y) :
    ∃ (c : Patch n Y) (x : Coord n) (r : ℝ),
      0 < r ∧ closedBall x (4*r) ⊆ c.dom ∧ c.param x = y := by
  obtain ⟨c,_,x,hx,he⟩ := smoothPatchCover (n := n) y
  obtain ⟨R,hR,h⟩ := nhds_basis_closedBall.mem_iff.mp (c.openDom.mem_nhds hx)
  exact ⟨c,x,R/4,by positivity,by rwa [show 4*(R/4)=R by ring],he⟩

/-- Aggregate estimates proved for one fixed cutoff at a time. -/
theorem aggregate_roof (hu : Endpoint Ω u) (v : Y → ℝ)
    (hA : Kahler A) (hB : Kahler B)
    (ha : ∀ (c : Patch n Y) z, z ∈ c.dom → ∀ a b,
      A c z a b = Ω c z a b + ddc u c z a b)
    (w : ℕ → Y → ℝ) (C : ℕ → Forms n Y)
    (hw : ∀ j, Endpoint Ω (w j)) (hC : ∀ j, Kahler (C j))
    (hc : ∀ j (c : Patch n Y) z, z ∈ c.dom → ∀ a b,
      C j c z a b = Ω c z a b + ddc (w j) c z a b)
    (h : ∀ (c : Patch n Y) (x : Coord n) (r : ℝ), 0 < r →
      closedBall x (4*r) ⊆ c.dom → ∀ χ : Y → ℝ, SmoothPotential (n := n) χ →
      (∀ y, 0 ≤ χ y) → tsupport χ ⊆ c.param '' ball x r → ∀ δ : ℝ, 0 < δ →
        ∀ᶠ j in atTop, (∫ y, χ y ∂volumeOf (C j)) ≤
          (∫ y in {y | rooftop Ω u v y = u y}, χ y ∂volumeOf A) +
          (∫ y in {y | rooftop Ω u v y = v y}, χ y ∂volumeOf B) + δ) :
    (volumeOf A).real univ ≤
      (volumeOf A).real {y | rooftop Ω u v y = u y} +
      (volumeOf B).real {y | rooftop Ω u v y = v y} := by
  choose c x r hr hd he using roof_patch (n := n) (Y := Y)
  let := volume_finite hA
  let := volume_finite hB
  let : ∀ m, IsFiniteMeasure (volumeOf (C m)) := fun m => volume_finite (hC m)
  have hm (j : ℕ) : (volumeOf (C j)).real univ = (volumeOf A).real univ :=
    (Aubin.volume_eq hu.base (hw j).smooth (hC j) (hc j)).trans
      (Aubin.volume_eq hu.base hu.smooth hA ha).symm
  exact roof_partition (fun j => volumeOf (C j)) (volumeOf A) (volumeOf B)
    _ _ _ hm c (fun y => ball (x y) (r y)) (fun _ => isOpen_ball)
    (fun y => (ball_subset_ball (by linarith [hr y] : r y ≤ 4*r y)).trans
      (ball_subset_closedBall.trans (hd y)))
    (fun y => ⟨x y,mem_ball_self (hr y),he y⟩)
    (fun y => h (c y) (x y) (r y) (hr y) (hd y))

/-- Shift the second endpoint by arbitrary constants while retaining its form. -/
theorem shifted_roof_speed (hu : Endpoint Ω u) (hv : Endpoint Ω v)
    (hA : Kahler A) (hB : Kahler B)
    (ha : ∀ (c : Patch n Y) z, z ∈ c.dom → ∀ a b,
      A c z a b = Ω c z a b + ddc u c z a b)
    (hb : ∀ (c : Patch n Y) z, z ∈ c.dom → ∀ a b,
      B c z a b = Ω c z a b + ddc v c z a b)
    (h : ∀ (b : ℝ) (v' : Y → ℝ), (∀ y, v' y = v y + b) →
      Endpoint Ω v' → (∀ (c : Patch n Y) z, z ∈ c.dom → ∀ a d,
        B c z a d = Ω c z a d + ddc v' c z a d) →
      (volumeOf A).real univ ≤ (volumeOf A).real {y | rooftop Ω u v' y = u y} +
        (volumeOf B).real {y | rooftop Ω u v' y = v' y}) :
    (∫ y, finishSpeed Ω u v y ∂volumeOf B) ≤ ∫ y, startSpeed Ω u v y ∂volumeOf A := by
  let := volume_finite hA
  let := volume_finite hB
  have he := (Aubin.volume_eq hu.base hu.smooth hA ha).trans
    (Aubin.volume_eq hu.base hv.smooth hB hb).symm
  apply speeds_of_rooftop hu hv _ _ he
  filter_upwards with r
  simp only [sub_eq_add_neg]
  apply h (-r) _ (fun _ => rfl) (hv.shift (-r))
  intro c z hz a d
  rw [Aubin.ddc_plus]
  exact hb c z hz a d

end ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic
end