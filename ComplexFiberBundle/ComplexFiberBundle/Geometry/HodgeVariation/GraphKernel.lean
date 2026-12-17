import ComplexFiberBundle.Geometry.HodgeVariation.GraphRealization
import ComplexFiberBundle.Geometry.HodgeVariation.GraphSingularPeriods
import ComplexFiberBundle.Geometry.HodgeVariation.RealProjection

/-! Specializing a kernel germ along the actual fiber. -/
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
open NonlinearHodge.PaperGeometry.PeriodCoordinates.Polarized

namespace LocalGraph
variable (m : LocalGraph hf family k) (r : S) (hr : r ∈ m.dom)
    {W : Opens S} (s : W) (hs : s.val ∈ m.dom)


variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) 1 S]

theorem specialize_kernel [ChartedSpace (Coord 1) (CurveFiber f r)]
    (hin : ContMDiff 𝓘(ℂ,Coord 1) 𝓘(ℂ,D) ⊤ (fun x : CurveFiber f r => x.val))
    (v : Two k) (hv : proj (m.π r) v = 0) :
    ∃ u : holomorphic E (productsOfCurve family) r,
      m.vector r hr u r = v ∧
      Cohomology.projection 1 (CurveFiber f r) (specialization E (productsOfCurve family) r u) = 0 := by
  obtain ⟨u,he⟩ := m.kernel_value r hr v hv
  refine ⟨u.val,he,?_⟩
  have hh : analyticToOxLinear E D hf (productsOfCurve family) r u.val = 0 := u.property
  rw [← specialization_commutes (productsOfCurve family) hf hin,hh,map_zero]

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) 1 S] in
theorem vector_zero [ConnectedSpace (CurveFiber f r)]
    (v : holomorphic E (productsOfCurve family) r)
    (h : specialization E (productsOfCurve family) r v = 0) :
    m.vector r hr v r = 0 := by
  apply (m.singular_bijective r hr).injective
  rw [m.singular_value,h,map_zero,map_zero]

end LocalGraph
local notation "R" => (Fin k → ℝ)
local notation "A" => (R × R)

def complexOfReal (x : A) : Two k := ((fun i => (x.1 i : ℂ)),(fun i => (x.2 i : ℂ)))

theorem graph_kernel (M : MarkedPeriodMatrix k) (X : FamilyEnd k) (Y : (FamilyEnd k)ˣ)
    (hX : X = (periodMatrixParts M).1) (hY : Y.val = (periodMatrixParts M).2) (x : A) :
    proj M (complexOfReal x + Complex.I • complexOfReal (Polarized.J X Y x)) = 0 := by
  have h : proj M (complexOfReal (Polarized.J X Y x)) = Complex.I • proj M (complexOfReal x) :=
    realProj_J M X Y hX hY x
  have h₁ (u v : Two k) : proj M (u + Complex.I • v) = proj M u + Complex.I • proj M v := by
    simp only [proj,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,map_add,map_smul,smul_add]
    abel
  rw [h₁,h,smul_smul,Complex.I_mul_I,neg_one_smul,add_neg_cancel]

theorem real_injective (x y : A) (h : complexOfReal x + Complex.I • complexOfReal y = 0) :
    x = 0 := by
  apply Prod.ext
  · funext i
    have hi := congrArg (fun z : Two k => (z.1 i).re) h
    simpa [complexOfReal] using hi
  · funext i
    have hi := congrArg (fun z : Two k => (z.2 i).re) h
    simpa [complexOfReal] using hi

end ComplexFiberBundle.Geometry.PeriodMaps.DirectImage.RealPeriod.Cohomology.Curve
end
