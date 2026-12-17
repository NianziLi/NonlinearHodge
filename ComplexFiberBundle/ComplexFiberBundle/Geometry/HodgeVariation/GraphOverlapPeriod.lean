import ComplexFiberBundle.Geometry.HodgeVariation.GraphOverlap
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
open ComplexFiberBundle.Geometry.PeriodMaps.FlatPeriods
open ComplexFiberBundle.Geometry.PeriodMaps.FlatPeriods.CechPeriod
open ComplexFiberBundle.Geometry.PeriodMaps.SingularPath
open NonlinearHodge.PaperGeometry.PeriodCoordinates.Polarized
namespace LocalGraph
variable (m n : LocalGraph hf family k) (s : S) (hs : s ∈ m.dom) (ht : s ∈ n.dom)
local notation "R" => RealBlock k
local notation "C" => Coordinates (Fin k → ℝ)

open NzLean.HolomorphicConnections.PolygonEdgePresentation
open Automorphic

variable [ConnectedSpace (CurveFiber f s)] (L : HolomorphicComparison.{0,0,0} f)

def realClass (x : R) : TopOne (CurveFiber f s) :=
  CechPeriod.complexEquiv (L.localContractions s) (m.singular s hs (ofReal x))

theorem realClass_trans (x : R) :
    n.realClass s ht L (m.overlap n s hs ht x) = m.realClass s hs L x := by
  unfold realClass
  exact congrArg _ (m.singular_real_trans n s hs ht x)

variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) 1 S]
    {U Γ : Type} [TopologicalSpace U] [Group Γ] [MulAction Γ U] [SimplyConnectedSpace U]
    (M : (FreeGroup (Letter k) ⧸ normalRelator k) ≃* Γ)
    (u : Fin (k+k) → Γ → ℝ)

theorem periods_realClass (hp : m.SurfacePeriods s hs U Γ u) :
    letI := localPath family s
    ∃ (P : DeckCover (CurveFiber f s) U Γ) (_ : Function.Surjective P.p),
      ∀ x y : R, CupPairing.S M (P.period (m.realClass s hs L x))
        (P.period (m.realClass s hs L y)) =
        ((realPair (CupPairing.edgeGen M) (realSum m.e u) x y : ℝ) : ℂ) := by
  let _ := localPath family s
  obtain ⟨P,ho,hP⟩ := hp
  have he (x : R) :
      P.period (m.realClass s hs L x) = fun a => ((realSum m.e u x a : ℝ) : ℂ) := by
    obtain ⟨v,hv⟩ := m.vector_full s hs (fun _ => ofReal x)
      (Eventually.of_forall fun _ => mdifferentiableAt_const)
    have eq : m.vector s hs v s = ofReal x := hv.self_of_nhds
    have eh : m.realClass s hs L x = specialization E (productsOfCurve family) s v := by
      rw [realClass,← eq,m.singular_value]
      exact (CechPeriod.complexEquiv (L.localContractions s)).apply_symm_apply _
    rw [eh,hP]
    have hcol : entries (m.m.v s (m.sub hs) v) s = mergePair m.e (ofReal x) := by
      rw [← eq,vector,merge_group]
    have hm (j : Fin (k+k)) : mergePair m.e (ofReal x) j = (mergePair (A := ℝ) m.e x j : ℂ) := by
      unfold mergePair
      cases m.e j <;> rfl
    rw [hcol]
    funext a
    simp only [realSum,hm,LinearMap.coe_mk,AddHom.coe_mk,Finset.sum_apply,
      Pi.smul_apply,smul_eq_mul,Complex.ofReal_sum,Complex.ofReal_mul]
  refine ⟨P,ho,fun x y => ?_⟩
  rw [he,he,realPair_apply]
  simp only [Complex.ofReal_sum,Complex.ofReal_sub,Complex.ofReal_mul]
  rfl
end LocalGraph

end ComplexFiberBundle.Geometry.PeriodMaps.DirectImage.RealPeriod.Cohomology.Curve
end
