import ComplexFiberBundle.Geometry.HodgeVariation.CurveHeatManifold
import ComplexFiberBundle.Geometry.HodgeVariation.CurveHeatForm

noncomputable section

open scoped Manifold
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open NzLean.NonlinearHarmonicMetrics.SmoothHomotopyPrimitive (Bil)
open NzLean.NonlinearHarmonicMetrics.ConnectedActionPreservesKahlerClass (IsKahler)

namespace ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.Common

variable {X : Type} {S : Type*} [TopologicalSpace X] [TopologicalSpace S]
    {f : X → S} (A : SmoothProjectiveCurves f)
    (genus : ∀ t, ∃ g : ℕ, 2 ≤ g ∧ HasGenus (CurveFiber f t) g) (s : S)

/-- Kähler form for Donaldson–Corlette on the actual fiber, expressed in
the same centered coordinates used for differential moduli. -/
def curveKahler :
    let _ := DifferentialModuli.curveCharts A genus s
    {w : CurveFiber f s → Bil ℂ // IsKahler w} := by
  let _ := DifferentialModuli.curveCharts A genus s
  let _ : CompactSpace (CurveFiber f s) := curveCompact A genus s
  let _ : T2Space (CurveFiber f s) := (curveManifold A genus s).hausdorff
  let j := atlas (curveCoordinates A) (fiber_nonempty genus) s
  have h := CurveArea.existsKahler j (fun x => x.val) (fun _ => rfl)
  exact ⟨h.choose,h.choose_spec⟩

end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.Common
end
