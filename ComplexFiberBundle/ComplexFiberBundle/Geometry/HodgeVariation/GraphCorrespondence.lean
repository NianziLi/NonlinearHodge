import ComplexFiberBundle.Geometry.HodgeVariation.GraphVelocity
import ComplexFiberBundle.Geometry.HodgeVariation.GraphCentralPoint
import ComplexFiberBundle.Geometry.HodgeVariation.GraphKernelFrame
/-!
One chart, the actual flat and Dolbeault points, and their two
reconstruction laws. The same logarithm is used to evaluate the map,
the residue, and the horizontal correction.
-/
noncomputable section
open Set Filter Topology TopologicalSpace
open scoped ContDiff Manifold TensorProduct
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open NzLean.VariationNonabelianHodgeStructure.PeriodCharts
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.HolomorphicConnections.TangentExtensionEvaluation
open NzLean.HolomorphicConnections.TangentExtensionEvaluation.GeometricLeray
open NonlinearHodge.PaperGeometry.MultiComplexRegularity
namespace ComplexFiberBundle.Geometry.PeriodMaps.DirectImage.RealPeriod.Cohomology.Curve
open LocalSheaf Flat Picard RelativeDifferential
open ComplexFiberBundle.Geometry.PeriodMaps.CurveRank
open NonlinearHodge.PaperGeometry.PeriodCoordinates
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {S X D E I : Type} [TopologicalSpace S] [TopologicalSpace X] {f : X → S}
    [NormedAddCommGroup D] [NormedSpace ℂ D] [ChartedSpace D X]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E S]
    {hf : ContMDiff 𝓘(ℂ,D) 𝓘(ℂ,E) ⊤ f} {family : SmoothProjectiveCurves f}
    {k : ℕ}

namespace LocalGraph
variable (m : LocalGraph hf family k) (r : S) (hr : r ∈ m.dom)
    {W : Opens S} (s : W) (hs : s.val ∈ m.dom)


open ComplexFiberBundle.Geometry.PeriodMaps
open ComplexFiberBundle.Geometry.PeriodMaps.FlatPeriods
open NonlinearHodge.PaperGeometry.PeriodCoordinates.Polarized
open ScalarHiggs
variable [T2Space X] [FiniteDimensional ℂ D] [FiniteDimensional ℂ E]
    [IsManifold 𝓘(ℂ,D) 1 X] [IsManifold 𝓘(ℂ,E) 1 S]
    (surj : ∀ x, Function.Surjective (mfderiv 𝓘(ℂ,D) 𝓘(ℂ,E) f x))
    (dim : 1 = Module.finrank ℂ D - Module.finrank ℂ E)

variable [RegularSpace X]

variable [ConnectedSpace (CurveFiber f r)] (A : HolomorphicComparison.{0,0,0} f)
    (Q : RealForm k)

def OnLog (v : Two k) : Prop :=
  let z := logToDol (m.π r) v
  let s : m.dom := ⟨r,hr⟩
  m.flatDol r hr A (m.flatPoint r hr A v) = Quotient.mk (dolSetoid (m.π r)) z ∧
  m.CentralAt s hr surj dim z ∧
  m.ResidualAt s hr surj dim z ∧
  TwistedPoint (m.chartPeriod r) (center E r) Q (m.imPart r) (complexCotangentEquiv.symm v) ∧
  m.FromResidual r Q v

theorem on_log (hQ : ∀ x y, Q x y = -Q y x)
    (hn : polarizedNear (m.chartPeriod r) (center E r) Q) (v : Two k) :
    m.OnLog r hr surj dim A Q v := by
  let z := logToDol (m.π r) v
  let t : m.dom := ⟨r,hr⟩
  exact ⟨m.flatDol_apply r hr A v,m.central_at t hr surj dim z,m.residual_at t hr surj dim z,
    m.twisted r hr Q hQ hn v,m.from_residual r hr Q hQ hn v⟩

/-- The analytic quotient on arbitrary germs and its evaluation on
points, together with the equivalence on the de Rham side. The formulas
are required for all representatives of every flat point. -/
def FiberLaw : Prop :=
  polarizedNear (m.chartPeriod r) (center E r) Q ∧
  (∀ p : S → PeriodCharts.D k,
    (∀ᶠ y in 𝓝 r, MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,PeriodCharts.D k) p y) →
    ∃! u, m.field r hr u =ᶠ[𝓝 r] p) ∧
  (∃ e : HiggsGerm hf family r ≃ m.DolOrbit r,
    (∀ b u, e (u,Exp hf family surj dim r b) = m.dolClass r hr b u) ∧
    ∀ z : m.DolOrbit r, ∃ (U : Opens S) (h : r ∈ U) (a : HiggsSections hf family surj dim U),
      e (higgsValue hf family surj dim a ⟨r,h⟩) = z) ∧
  (∀ b u, m.higgsPoint r hr surj dim (u,Exp hf family surj dim r b) =
    Quotient.mk (dolSetoid (m.π r)) (m.abel r hr b r,m.field r hr u r)) ∧
  (∀ x : Quotient (dolSetoid (m.π r)),
    ∃ (U : Opens S) (h : r ∈ U) (a : HiggsSections hf family surj dim U),
      m.higgsPoint r hr surj dim (higgsValue hf family surj dim a ⟨r,h⟩) = x) ∧
  Function.Surjective (m.flatPoint r hr A) ∧
  (∀ v w, m.flatPoint r hr A v = m.flatPoint r hr A w ↔
    ∃ n : IntPair k, logToDol (m.π r) v - logToDol (m.π r) w =
      (proj (m.π r) (intCoords n),0)) ∧
  ∀ v, m.OnLog r hr surj dim A Q v

theorem fiber_law (hQ : ∀ x y, Q x y = -Q y x)
    (hn : polarizedNear (m.chartPeriod r) (center E r) Q) :
    m.FiberLaw r hr surj dim A Q :=
  ⟨hn,m.field_unique r hr,m.graphDolbeault r hr surj dim,
    (m.graphHiggsEvaluation r hr surj dim).1,(m.graphHiggsEvaluation r hr surj dim).2,
    m.flatPoint_surjective r hr A,m.atlas_dol_iff r hr A,m.on_log r hr surj dim A Q hQ hn⟩
end LocalGraph

end ComplexFiberBundle.Geometry.PeriodMaps.DirectImage.RealPeriod.Cohomology.Curve
end
