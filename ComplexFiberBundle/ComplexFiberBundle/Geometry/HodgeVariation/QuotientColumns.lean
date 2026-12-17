import ComplexFiberBundle.Geometry.HodgeVariation.PeriodFrameRegular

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


variable {S X D E I : Type} [TopologicalSpace S] [TopologicalSpace X] {f : X → S}
  [NormedAddCommGroup D] [NormedSpace ℂ D] [ChartedSpace D X]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E S]
  (hf : ContMDiff 𝓘(ℂ,D) 𝓘(ℂ,E) ⊤ f) (family : SmoothProjectiveCurves f)

variable [T2Space X] [FiniteDimensional ℂ D] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,D) 1 X] [IsManifold 𝓘(ℂ,E) 1 S]
  (surj : ∀ x, Function.Surjective (mfderiv 𝓘(ℂ,D) 𝓘(ℂ,E) f x))
  (dim : 1 = Module.finrank ℂ D - Module.finrank ℂ E)

open MovingData
variable {W V : Opens S} {k : ℕ} (h : W ≤ V)
  (q : Fin k → Code (oxCoeff D X) (preOpen hf.continuous V))
  (hq : ∀ t (ht : t ∈ V), Function.Bijective (germFrame hf ht q))

def quotientTrivialization (t : S) (ht : t ∈ W) :
    fiberQuotient hf family t ≃ₗ[AnalyticStalk E t] (Fin k → AnalyticStalk E t) :=
  (quotientEquiv hf family surj dim t).trans
    (LinearEquiv.ofBijective (germFrame hf (h ht) q) (hq t (h ht))).symm

theorem quotientTrivialization_eq (t : S) (ht : t ∈ W) (u : holomorphic E (productsOfCurve family) t) :
    germFrame hf (h ht) q
        (quotientTrivialization hf family surj dim h q hq t ht (Submodule.Quotient.mk u)) =
      analyticToOxLinear E D hf (productsOfCurve family) t u := by
  exact (LinearEquiv.ofBijective (germFrame hf (h ht) q) (hq t (h ht))).apply_symm_apply _

theorem quotientTrivialization_frame :
    IsFrame (quotientReg hf family) W (quotientTrivialization hf family surj dim h q hq) := by
  classical
  apply frame_of_regular (quotient_realizes hf family surj dim).sourceGood
    (quotientTrivialization hf family surj dim h q hq)
  intro s hs a ha
  let u (i : Fin k) (t : S) : oxGerm E D hf t :=
    if ht : t ∈ V then codeGerm hf ht (q i) else 0
  have hu (i : Fin k) : oxReg E D hf s (u i) := by
    refine ⟨V,h hs,clQ (q i),fun t ht => ?_⟩
    simp only [u,dite_eq_left ht]
    rfl
  let v (t : S) := (quotientEquiv hf family surj dim t).symm (∑ i, a i t • u i t)
  refine ⟨v,?_,Eventually.of_forall ?_⟩
  · apply (quotientReg_iff hf family surj dim s _).mpr
    simp only [v,LinearEquiv.apply_symm_apply]
    exact regular_sum hf a ha u hu
  · intro t ht
    simp only [quotientTrivialization,LinearEquiv.trans_apply,v,LinearEquiv.apply_symm_apply,u,dite_eq_left (h ht)]
    exact (LinearEquiv.ofBijective (germFrame hf (h ht) q) (hq t (h ht))).symm_apply_apply
      (fun i => a i t)


end ComplexFiberBundle.Geometry.PeriodMaps.DirectImage.RealPeriod.Cohomology.Curve
end
