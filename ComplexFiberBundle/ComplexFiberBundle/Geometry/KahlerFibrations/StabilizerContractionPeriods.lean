import ComplexFiberBundle.Geometry.KahlerFibrations.StabilizerMomentPrimitive
import ComplexFiberBundle.Geometry.KahlerFibrations.HolFlowClosed
noncomputable section
open Filter Set MeasureTheory
open ComplexFiberBundle.Geometry.Mabuchi
open ComplexFiberBundle.Geometry.Mabuchi.HolomorphicVariation
open scoped ContDiff Topology Manifold
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.Mabuchi.IntegralTransport
namespace ComplexFiberBundle.Geometry.KahlerFibrations.ChernCircle


set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y] {ι : Type*} {om : Forms n Y} {H : LineAtlas n Y ι}
  {F : HolFlow n Y} {f : ι → Y → ℝ}

/-- The integral of the contraction on a piecewise smooth path. A path
is given by an arbitrary finite subdivision into smooth arcs in local
coordinates and bundle frames. Adjacent arcs may use different charts.
The index a records the actual sum of the coordinate integrals. -/
inductive PathIntegral (H : LineAtlas n Y ι) (om : Forms n Y) (F : HolFlow n Y) :
    Y → Y → ℝ → Prop
  | stationary (y : Y) : PathIntegral H om F y y 0
  | arc (p : Arc H) : PathIntegral H om F (p.point 0) (p.point 1) (p.period om F)
  | append {x y z : Y} {a b : ℝ} : PathIntegral H om F x y a →
      PathIntegral H om F y z b → PathIntegral H om F x z (a+b)

variable [IsManifold 𝓘(ℂ, Coord n) ∞ Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]

/-- The contraction of the Kähler form with an infinitesimal polarized
isometry is closed and has zero period around every piecewise smooth
closed path. There is no assumed continuous choice of bundle lifts. -/
theorem stabilizerContractionPeriods (ho : Kahler om) (hH : InChernClass H om)
    (hs : ∀ t, Stabilizes H om (F.φ t)) :
    (∀ c : Patch n Y, ∀ x ∈ c.dom, ∀ v w,
      exteriorOne (fun z => om c z (F.W c z)) x v w = 0) ∧
    (∀ y : Y, ∀ a : ℝ, PathIntegral H om F y y a → a = 0) := by
  refine ⟨contraction_closed ho (fun t => (hs t).1),?_⟩
  obtain ⟨f,hf,hω⟩ := chern_metric ho hH
  choose L hL using fun t => isometric_lift ho hf hω (hs t)
  let R := corrected H F f L
  have h (y z : Y) (a : ℝ) (p : PathIntegral H om F y z a) :
      Shift (R y) (R z) (-a) := by
    induction p with
    | stationary y => simpa only [neg_zero] using Shift.refl (R y)
    | arc p => exact p.phase_velocity hf hω hL
    | append _ _ hp hq => rw [neg_add]; exact hp.trans hq
  intro y a p
  exact neg_eq_zero.mp ((h y y a p).vanish (corrected_ne hL y))

end ComplexFiberBundle.Geometry.KahlerFibrations.ChernCircle
end
