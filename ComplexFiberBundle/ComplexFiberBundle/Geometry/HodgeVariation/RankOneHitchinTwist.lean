import ComplexFiberBundle.Geometry.HodgeVariation.RankOneSmoothTwist
import ComplexFiberBundle.Geometry.HodgeVariation.FixedHitchinMetric

/-! The rank-one twisted reconstruction with the fiberwise Hitchin
metric in a single system of normalized period columns. -/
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
open NonlinearHodge.PaperGeometry.PeriodCoordinates.Polarized
open ScalarHiggs
variable [T2Space X] [FiniteDimensional ℂ D] [FiniteDimensional ℂ E]
    [IsManifold 𝓘(ℂ,D) 1 X] [IsManifold 𝓘(ℂ,E) 1 S]
    (surj : ∀ x, Function.Surjective (mfderiv 𝓘(ℂ,D) 𝓘(ℂ,E) f x))
    (dim : 1 = Module.finrank ℂ D - Module.finrank ℂ E)

variable [RegularSpace X]

open NzLean.HolomorphicConnections.PolygonEdgePresentation

def RankOneHitchinTwist : Prop :=
  ∃ A₀ : HolomorphicComparison.{0,0,0} f, ∀ s : S,
    ∃ (k : ℕ) (m : LocalGraph hf family k)
      (C Γ : Type) (_ : TopologicalSpace C) (_ : Group Γ) (_ : MulAction Γ C)
      (_ : SimplyConnectedSpace C) (M : (FreeGroup (Letter k) ⧸ normalRelator k) ≃* Γ)
      (u : Fin (k+k) → Γ → ℝ) (Q : RealForm k)
      (b : Bool) (T : RealBlock k ≃ₗ[ℝ] RealBlock k),
      s ∈ m.dom ∧ 2 ≤ k ∧
      IsFrame (kerReg E D hf (productsOfCurve family)) m.dom (fun t h => m.fieldFrame t h) ∧
      m.IsCupForm M u Q ∧ (∀ x y, Q x y = -Q y x) ∧
      (∀ v, T v = edgeColumns (CupPairing.edgeGen M) (realSum m.e u) b v) ∧
      (∀ v w, Q v w = standardPair (T v) (T w)) ∧
      ∀ᶠ r in 𝓝 s, ∃ (hr : r ∈ m.dom) (hc : ConnectedSpace (CurveFiber f r)),
        letI := hc
        HasGenus (CurveFiber f r) k ∧
        m.SurfacePeriods r hr C Γ u ∧
        Polarized.Compatible Q (m.rePart r) (m.imPart r) ∧
        HitchinInBasis (m.rePart r) (m.imPart r) Q T ∧
        m.SmoothMetricTwist r Q ∧ m.NormLaw r Q ∧
        m.FiberLaw r hr surj dim A₀ Q ∧ m.QuotientLaw r hr A₀ Q

theorem rankOneHitchinTwist
    (genus : ∀ s : S, ∃ g : ℕ, 2 ≤ g ∧ HasGenus (CurveFiber f s) g) :
    RankOneHitchinTwist (hf := hf) (family := family) surj dim := by
  obtain ⟨A₀,H⟩ := rankOneSmoothTwist (hf := hf) (family := family) surj dim genus
  refine ⟨A₀,fun s => ?_⟩
  obtain ⟨k,m,C,Γ,tc,a,d,sc,M,u,Q,hs,hk,hf',hm,hQ,hn⟩ := H s
  obtain ⟨_,_,_,_,hc,_⟩ := hn.self_of_nhds
  obtain ⟨b,T,_,_,hb,he,_⟩ := normalized_hitchin (CupPairing.edgeGen M)
    (realSum m.e u) (m.rePart s) (m.imPart s) Q hm hc
  refine ⟨k,m,C,Γ,tc,a,d,sc,M,u,Q,b,T,hs,hk,hf',hm,hQ,hb,he,?_⟩
  filter_upwards [hn] with r hr
  obtain ⟨hr,hc,hg,hp,hs',ht⟩ := hr
  exact ⟨hr,hc,hg,hp,hs',hitchin_in_basis _ _ Q T he hs',ht⟩

end ComplexFiberBundle.Geometry.PeriodMaps.DirectImage.RealPeriod.Cohomology.Curve
end
