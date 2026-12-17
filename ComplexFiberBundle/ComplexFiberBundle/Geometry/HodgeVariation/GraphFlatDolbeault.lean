import ComplexFiberBundle.Geometry.HodgeVariation.GraphDolbeaultCoordinates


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

open ComplexFiberBundle.Geometry.PeriodMaps
open ComplexFiberBundle.Geometry.PeriodMaps.Rees
open ComplexFiberBundle.Geometry.PeriodMaps.FlatPeriods
open ComplexFiberBundle.Geometry.PeriodMaps.FlatPeriods.CechPeriod
open TConnection ZeroHiggs

open ComplexFiberBundle.Geometry.PeriodMaps.SingularPath

namespace LocalGraph
variable (m : LocalGraph hf family k) (r : S) (hr : r ∈ m.dom)
    {W : Opens S} (s : W) (hs : s.val ∈ m.dom)


variable [ConnectedSpace (CurveFiber f r)]

theorem singular_dol_iff (v w : Two k) :
    FlatPeriods.reduce (m.singular r hr v) = FlatPeriods.reduce (m.singular r hr w) ↔
      ∃ n : (Fin k → ℤ) × (Fin k → ℤ), logToDol (m.π r) v - logToDol (m.π r) w =
        (proj (m.π r) ((fun i => (n.1 i : ℂ)), (fun i => (n.2 i : ℂ))),0) := by
  rw [m.singular_translate r hr,← logToDol_sub]
  apply exists_congr
  intro n
  change v - w = intCoords n ↔ logToDol (m.π r) (v - w) = dolTranslation (m.π r) n
  rw [← logToDol_lattice]
  exact (logToDol_bijective (m.π r) (m.unit r hr)).1.eq_iff.symm

variable (B : HolomorphicComparison f)

theorem atlas_dol_iff (v w : Two k) :
    B.C.atlas B.localContractions r (FlatPeriods.reduce (m.singular r hr v)) =
      B.C.atlas B.localContractions r (FlatPeriods.reduce (m.singular r hr w)) ↔
      ∃ n : (Fin k → ℤ) × (Fin k → ℤ), logToDol (m.π r) v - logToDol (m.π r) w =
        (proj (m.π r) ((fun i => (n.1 i : ℂ)), (fun i => (n.2 i : ℂ))),0) := by
  rw [(B.C.atlas B.localContractions r).injective.eq_iff]
  exact m.singular_dol_iff r hr v w

def flatPoint (v : Two k) : FlatFiber f r :=
  B.C.atlas B.localContractions r (FlatPeriods.reduce (m.singular r hr v))

def dolPoint (v : Two k) : Quotient (dolSetoid (m.π r)) :=
  Quotient.mk _ (logToDol (m.π r) v)

theorem same_fibres (v w : Two k) :
    m.flatPoint r hr B v = m.flatPoint r hr B w ↔ m.dolPoint r v = m.dolPoint r w := by
  rw [flatPoint,flatPoint,m.atlas_dol_iff]
  exact ⟨fun h => Quotient.sound h,fun h => Quotient.exact h⟩

theorem flatPoint_surjective : Function.Surjective (m.flatPoint r hr B) := by
  intro z
  obtain ⟨u,rfl⟩ := (B.C.atlas B.localContractions r).surjective z
  induction u using Quotient.inductionOn with
  | h u =>
    obtain ⟨v,rfl⟩ := (m.singular_bijective r hr).2 u
    exact ⟨v,rfl⟩

omit [ConnectedSpace (CurveFiber f r)] in
include hr in
theorem dolPoint_surjective : Function.Surjective (m.dolPoint r) := by
  intro z
  induction z using Quotient.inductionOn with
  | h z =>
    obtain ⟨v,rfl⟩ := (logToDol_bijective (m.π r) (m.unit r hr)).2 z
    exact ⟨v,rfl⟩

/-- The underlying sets are the classes of genuine flat lines and
the quotient by actual translations in the Picard coordinate. -/
def flatDol : FlatFiber f r ≃ Quotient (dolSetoid (m.π r)) where
  toFun x := m.dolPoint r ((m.flatPoint_surjective r hr B x).choose)
  invFun y := m.flatPoint r hr B ((m.dolPoint_surjective r hr y).choose)
  left_inv x := by
    exact ((m.same_fibres r hr B _ _).mpr (m.dolPoint_surjective r hr _).choose_spec).trans
      (m.flatPoint_surjective r hr B _).choose_spec
  right_inv y := by
    exact ((m.same_fibres r hr B _ _).mp (m.flatPoint_surjective r hr B _).choose_spec).trans
      (m.dolPoint_surjective r hr _).choose_spec

theorem flatDol_apply (v : Two k) :
    m.flatDol r hr B (B.C.atlas B.localContractions r (FlatPeriods.reduce (m.singular r hr v))) =
      Quotient.mk (dolSetoid (m.π r)) (logToDol (m.π r) v) :=
  (m.same_fibres r hr B _ _).mp (m.flatPoint_surjective r hr B _).choose_spec

/-- A flat line obtained by restricting the chosen horizontal charts
goes to the cotangent point represented by the scaled graph logarithm. -/
theorem flatDol_class [ConnectedSpace (CurveFiber f s.val)] (t : S → ℂ)
    (c : BasicCocycle hf W) :
    ∃ L : FlatPeriods.AbsoluteLine (CurveFiber f s.val),
      FiberTransitions hf t c s L ∧
      m.flatDol s.val hs B (FlatPeriods.flatClass L) =
        Quotient.mk (dolSetoid (m.π s.val)) (logToDol (m.π s.val)
          ((t s.val)⁻¹ • m.flatCoord s hs (TConnection.flatClass hf family c) s.val)) := by
  obtain ⟨L,hL,he⟩ := m.flat_class s hs t c B
  exact ⟨L,hL,by rw [he,m.flatDol_apply]⟩

end LocalGraph
end ComplexFiberBundle.Geometry.PeriodMaps.DirectImage.RealPeriod.Cohomology.Curve
end
