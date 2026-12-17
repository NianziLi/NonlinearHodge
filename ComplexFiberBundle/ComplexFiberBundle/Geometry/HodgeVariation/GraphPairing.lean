import ComplexFiberBundle.Geometry.HodgeVariation.GraphUnit
import ComplexFiberBundle.Geometry.HodgeVariation.KernelPeriodPairing

/-!
In an arbitrary flat integral basis, the bilinear relations on the
graph kernel follow from the relations on the actual compact fiber.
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

open NonlinearHodge.PaperGeometry.PeriodCoordinates.Polarized
open NzLean.HolomorphicConnections.PolygonEdgePresentation
open ComplexFiberBundle.Geometry.PeriodMaps
open ComplexFiberBundle.Geometry.PeriodMaps.Automorphic
open scoped ComplexConjugate

namespace LocalGraph
variable (m : LocalGraph hf family k) (r : S) (hr : r ∈ m.dom)
    {W : Opens S} (s : W) (hs : s.val ∈ m.dom)


variable {C Γ : Type} [TopologicalSpace C] [Group Γ] [MulAction Γ C]
    [SimplyConnectedSpace C] [LocallyPathConnectedSpace (CurveFiber f r)]
    (P : DeckCover (CurveFiber f r) C Γ)
    (u : Fin (k+k) → Γ → ℝ)
    (hcol : ∀ v : holomorphic E (productsOfCurve family) r,
      P.period (specialization E (productsOfCurve family) r v) =
        ∑ j, entries (m.m.v r (m.sub hr) v) r j • (fun a => (u j a : ℂ)))
    [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) 1 S]
    [ChartedSpace (Coord 1) (CurveFiber f r)]
    (hin : ContMDiff 𝓘(ℂ,Coord 1) 𝓘(ℂ,D) ⊤ (fun x : CurveFiber f r => x.val))

def mixedVector (x : (Fin k → ℝ) × (Fin k → ℝ)) : Two k :=
  Polarized.ofReal x + Complex.I • Polarized.ofReal (Polarized.J (m.rePart r) (m.imPart r) x)

def periodSum (u : Fin (k+k) → Γ → ℝ) (x : (Fin k → ℝ) × (Fin k → ℝ)) : Γ → ℂ :=
  ∑ j, mergePair m.e (m.mixedVector r x) j • (fun a => (u j a : ℂ))

include hcol hin in
theorem realization_of_sum (x : (Fin k → ℝ) × (Fin k → ℝ)) :
    ∃ v : holomorphic E (productsOfCurve family) r,
      m.vector r hr v r = m.mixedVector r x ∧
      Cohomology.projection 1 (CurveFiber f r)
        (specialization E (productsOfCurve family) r v) = 0 ∧
      P.period (specialization E (productsOfCurve family) r v) = m.periodSum r u x := by
  have hv : proj (m.π r) (m.mixedVector r x) = 0 :=
    graph_kernel _ _ _ rfl (m.im_val r hr) x
  obtain ⟨v,he,hv⟩ := m.specialize_kernel r hr hin _ hv
  refine ⟨v,he,hv,?_⟩
  rw [hcol,periodSum,← he,vector,merge_group]

variable [ConnectedSpace (CurveFiber f r)]
    [IsManifold 𝓘(ℂ,Coord 1) ∞ (CurveFiber f r)] [CompactSpace (CurveFiber f r)]
    [T2Space (CurveFiber f r)] {g : ℕ}
    (M : (FreeGroup (Letter g) ⧸ normalRelator g) ≃* Γ) (onto : Function.Surjective P.p)

include hcol hin onto in
theorem bilinear_relations :
    (∀ x y, symplecticSum (CupPairing.edgeGen M) (m.periodSum r u x) (m.periodSum r u y) = 0) ∧
    (∀ x, symplecticSum (CupPairing.edgeGen M)
      (fun a => conj (m.periodSum r u x a)) (m.periodSum r u x) = 0 → x = 0) := by
  constructor
  · intro x y
    obtain ⟨v,_,hv,ev⟩ := m.realization_of_sum r hr P u hcol hin x
    obtain ⟨w,_,hw,ew⟩ := m.realization_of_sum r hr P u hcol hin y
    rw [← ev,← ew]
    exact CupPairing.isotropic_kernel P M onto _ _ hv hw
  · intro x h
    obtain ⟨v,he,hv,ev⟩ := m.realization_of_sum r hr P u hcol hin x
    rw [← ev] at h
    have h₀ := CupPairing.mixed_kernel P M onto _ hv h
    exact real_injective x (Polarized.J (m.rePart r) (m.imPart r) x)
      (he.symm.trans (m.vector_zero r hr v h₀))
end LocalGraph

end ComplexFiberBundle.Geometry.PeriodMaps.DirectImage.RealPeriod.Cohomology.Curve
end
