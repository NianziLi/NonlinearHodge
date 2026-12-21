import NonlinearBKNMorphism.Geometry.Mabuchi.WeakPoissonForDivergence
import NonlinearBKNMorphism.Geometry.Mabuchi.KahlerVolumeCharts
noncomputable section
open Filter Set
open scoped ContDiff Topology Manifold
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.Mabuchi.IntegralTransport
open ComplexFiberBundle.Geometry.Mabuchi
namespace ComplexFiberBundle.Geometry.KahlerFibrations.ChernCircle
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A smooth time-dependent field with holomorphic spatial coefficients
on the closed time interval. The smooth extension outside the interval
is used only for local real ordinary differential equations. -/
structure SmoothHolomorphicField (U : Set E) (D : Set (E × ℝ))
    (V : E → ℝ → Patch n Y → Coord n → Coord n) : Prop where
  openU : IsOpen U
  openD : IsOpen D
  sub : U ×ˢ Icc 0 1 ⊆ D
  law : ∀ b ∈ U, ∀ t ∈ Icc 0 1, PoissonFieldLaw (V b t)
  smooth : ∀ c : Patch n Y, ContDiffOn ℝ ∞
    (fun p : (E × ℝ) × Coord n => V p.1.1 p.1.2 c p.2) (D ×ˢ c.dom)
  hol : ∀ b ∈ U, ∀ t ∈ Icc 0 1, ∀ c : Patch n Y, ContDiffOn ℂ ∞ (V b t c) c.dom

/-- The parametrized flow starting at the identity. -/
structure SmoothIsotopy (U : Set E)
    (V : E → ℝ → Patch n Y → Coord n → Coord n) (a : E → ℝ → Bihol n Y) : Prop where
  zero : ∀ b ∈ U, ∀ y, (a b 0).e y = y
  continuous : ContinuousOn (fun p : (E × ℝ) × Y => (a p.1.1 p.1.2).e p.2)
    ((U ×ˢ Icc 0 1) ×ˢ univ)
  smooth : ∀ c d : Patch n Y, ContDiffOn ℝ ∞
    (fun p : (E × ℝ) × Coord n => reader d ((a p.1.1 p.1.2).e (c.param p.2)))
    {p | p.1.1 ∈ U ∧ p.1.2 ∈ Icc 0 1 ∧ p.2 ∈ c.dom ∧
      (a p.1.1 p.1.2).e (c.param p.2) ∈ chartSet d}
  velocity : ∀ b ∈ U, ∀ t ∈ Icc 0 1, ∀ (d : Patch n Y) y,
    (a b t).e y ∈ chartSet d →
    HasDerivWithinAt (fun s => reader d ((a b s).e y))
      (V b t d (reader d ((a b t).e y))) (Icc 0 1) t

theorem SmoothIsotopy.curve {U : Set E}
    {V : E → ℝ → Patch n Y → Coord n → Coord n} {a : E → ℝ → Bihol n Y}
    (ha : SmoothIsotopy U V a) {b : E} (hb : b ∈ U) (y : Y) :
    ContinuousOn (fun t => (a b t).e y) (Icc 0 1) :=
  ha.continuous.comp (f := fun t => ((b,t),y))
    ((continuous_const.prodMk continuous_id).prodMk continuous_const).continuousOn
    (fun _ ht => ⟨⟨hb,ht⟩,mem_univ _⟩)

end ComplexFiberBundle.Geometry.KahlerFibrations.ChernCircle
end
