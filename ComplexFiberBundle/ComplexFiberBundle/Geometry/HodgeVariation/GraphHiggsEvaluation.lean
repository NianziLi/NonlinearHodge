import ComplexFiberBundle.Geometry.HodgeVariation.GraphDolbeault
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
open LocalSheaf Flat Picard
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 250000


open RelativeDifferential
open ComplexFiberBundle.Geometry.PeriodMaps.CurveRank
open NonlinearHodge.PaperGeometry.PeriodCoordinates
open TConnection ZeroHiggs
open ComplexFiberBundle.Geometry.PeriodMaps.RelativeCurve

variable {S X D E : Type} [TopologicalSpace S] [TopologicalSpace X] {f : X → S}
  [NormedAddCommGroup D] [NormedSpace ℂ D] [ChartedSpace D X]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E S]
  {hf : ContMDiff 𝓘(ℂ,D) 𝓘(ℂ,E) ⊤ f} {family : SmoothProjectiveCurves f}
  {k : ℕ}

namespace LocalGraph
variable (m : LocalGraph hf family k) (r : S) (hr : r ∈ m.dom)

def dolEval : m.DolOrbit r → Quotient (dolSetoid (m.π r)) :=
  Quotient.lift (fun z : analyticPairs E r k => Quotient.mk (dolSetoid (m.π r)) (z.val r)) (by
    intro z w h
    obtain ⟨e,n,hn⟩ := h
    symm
    apply Quotient.sound
    refine ⟨n,Prod.ext ?_ ?_⟩
    · change (w.val r).1 - (z.val r).1 = proj (m.π r) (intCoords n)
      rw [hn.self_of_nhds,add_sub_cancel_left]
    · exact sub_eq_zero.mpr e.self_of_nhds.symm)

variable [RegularSpace X] [T2Space X] [FiniteDimensional ℂ D] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,D) 1 X] [IsManifold 𝓘(ℂ,E) 1 S]
  (surj : ∀ x, Function.Surjective (mfderiv 𝓘(ℂ,D) 𝓘(ℂ,E) f x))
  (dim : 1 = Module.finrank ℂ D - Module.finrank ℂ E)

def higgsPoint : HiggsGerm hf family r → Quotient (dolSetoid (m.π r)) :=
  fun a => m.dolEval r ((Classical.choose (m.graphDolbeault r hr surj dim)) a)

theorem higgsPoint_exp (b : fiberQuotient hf family r)
    (u : ↥(hodgeKernel E D hf (productsOfCurve family) r)) :
    m.higgsPoint r hr surj dim (u,Exp hf family surj dim r b) =
      Quotient.mk (dolSetoid (m.π r)) (m.abel r hr b r,m.field r hr u r) := by
  rw [higgsPoint,
    (Classical.choose_spec (m.graphDolbeault r hr surj dim)).1 b u]
  rfl

theorem higgsPoint_surjective : Function.Surjective (m.higgsPoint r hr surj dim) := by
  intro x
  refine Quotient.inductionOn x ?_
  rintro ⟨q,p⟩
  obtain ⟨b,hb⟩ := m.abel_full r hr q
  obtain ⟨u,hu⟩ := m.field_full r hr p
  refine ⟨(u,Exp hf family surj dim r b),?_⟩
  rw [m.higgsPoint_exp r hr surj dim,hb.self_of_nhds,hu.self_of_nhds]

/-- Point coordinates of any actual relative Higgs section, with
surjectivity already on sections over variable neighborhoods. -/
theorem graphHiggsEvaluation :
    (∀ b u, m.higgsPoint r hr surj dim (u,Exp hf family surj dim r b) =
      Quotient.mk (dolSetoid (m.π r)) (m.abel r hr b r,m.field r hr u r)) ∧
    ∀ x : Quotient (dolSetoid (m.π r)),
      ∃ (W : Opens S) (h : r ∈ W) (a : ScalarHiggs.HiggsSections hf family surj dim W),
        m.higgsPoint r hr surj dim (higgsValue hf family surj dim a ⟨r,h⟩) = x := by
  refine ⟨m.higgsPoint_exp r hr surj dim,?_⟩
  intro x
  obtain ⟨u,rfl⟩ := m.higgsPoint_surjective r hr surj dim x
  obtain ⟨W,h,a,ha⟩ := higgsValue_full hf family surj dim r u
  exact ⟨W,h,a,congrArg _ ha⟩

end LocalGraph

end ComplexFiberBundle.Geometry.PeriodMaps.DirectImage.RealPeriod.Cohomology.Curve
end
