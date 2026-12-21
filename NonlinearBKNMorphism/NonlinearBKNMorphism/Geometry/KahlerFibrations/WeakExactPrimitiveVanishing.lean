import Mathlib
import NonlinearBKNMorphism.Geometry.KahlerFibrations.WeakPrimitiveGlobalStokes

noncomputable section
open MeasureTheory
open scoped ContDiff Manifold
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.Mabuchi.IntegralTransport
open ComplexFiberBundle.Geometry.KahlerFibrations.ComponentPrimitives
namespace ComplexFiberBundle.Geometry.KahlerFibrations.WeakPrimitive.Distributional

/-- A distributionally primitive, type-(1,1) exterior derivative of a real
L² one-form vanishes on a compact Kähler manifold of any dimension. The
one-form is represented by compatible local covectors and the derivative is
tested in every holomorphic coordinate patch. -/
theorem weakExactPrimitiveClosed {n : ℕ} {Y : Type*}
    [TopologicalSpace Y] [ChartedSpace (Coord n) Y] [MeasurableSpace Y] [T2Space Y]
    [IsManifold 𝓘(ℂ, Coord n) ∞ Y] [BorelSpace Y] [CompactSpace Y]
    {om : Forms n Y} {u : OneForm n Y}
    (ho : Kahler om) (hu : Compatible u)
    (hl : ∀ c : Patch n Y, SmoothPatch c → ∀ K, IsCompact K → K ⊆ c.dom →
      MemLp (u c) 2 ((chartLebesgue n).restrict K))
    (ht : Primitive om u) (ha : TypeOneOne u) :
    Closed u :=
  closed_of_energy_balance ho hu hl ht ha (fun _ hb => smooth_energy_balance ho hb)

end ComplexFiberBundle.Geometry.KahlerFibrations.WeakPrimitive.Distributional
end
