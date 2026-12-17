import ComplexFiberBundle.Geometry.PeriodMaps.HodgeSheafQuotient

noncomputable section
open Set Filter Topology TopologicalSpace
open scoped ContDiff Manifold
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.HolomorphicConnections.TangentExtensionEvaluation
open NzLean.HolomorphicConnections.TangentExtensionEvaluation.GeometricLeray
open NonlinearHodge.PaperGeometry.MultiComplexRegularity
namespace ComplexFiberBundle.Geometry.PeriodMaps.DirectImage.RealPeriod.Cohomology
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 250000

open scoped TensorProduct
open LocalSheaf
namespace Flat

open MovingData
variable {S X D E : Type} [TopologicalSpace S] [TopologicalSpace X] {f : X → S}
  [NormedAddCommGroup D] [NormedSpace ℂ D] [ChartedSpace D X]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E S]
  (hf : ContMDiff 𝓘(ℂ,D) 𝓘(ℂ,E) ⊤ f) (family : SmoothProjectiveCurves f)
  [T2Space X] [FiniteDimensional ℂ D] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,D) 1 X] [IsManifold 𝓘(ℂ,E) 1 S]
  (surj : ∀ x, Function.Surjective (mfderiv 𝓘(ℂ,D) 𝓘(ℂ,E) f x))
  (dim : 1 = Module.finrank ℂ D - Module.finrank ℂ E)

variable {T Y Z F : Type} [TopologicalSpace T] [TopologicalSpace Y]
  [NormedAddCommGroup Z] [NormedSpace ℂ Z] [FiniteDimensional ℂ Z]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  [T2Space Y] [ChartedSpace Z Y] [IsManifold 𝓘(ℂ,Z) 1 Y]
  [ChartedSpace F T] [IsManifold 𝓘(ℂ,F) 1 T]
  {h : Y → T} {g : T → S} {e : Y → X}
  (q : PullSquare f h e g)
  (hh : ContMDiff 𝓘(ℂ,Z) 𝓘(ℂ,F) ⊤ h)
  (he : ContMDiff 𝓘(ℂ,Z) 𝓘(ℂ,D) ⊤ e)
  (hg : ContMDiff 𝓘(ℂ,F) 𝓘(ℂ,E) ⊤ g)
  (family' : SmoothProjectiveCurves h)
  (surj' : ∀ y, Function.Surjective (mfderiv 𝓘(ℂ,Z) 𝓘(ℂ,F) h y))
  (dim' : 1 = Module.finrank ℂ Z - Module.finrank ℂ F)

abbrev quotientPullReg :=
  letI : ∀ t : T, Algebra (AnalyticStalk E (g t)) (AnalyticStalk F t) := stalkAlg E F hg
  tensor (fun t : T => AnalyticStalk E (g t)) (OReg F) (inverse g (quotientReg hf family))

/-- Compatibility with the induced map on the quotient requires both
a formula on projected flat classes and a formula after applying c. -/
def QuotientChange : Prop :=
  let p := productsOfCurve family
  let r := productsOfCurve family'
  letI : ∀ t : T, Algebra (AnalyticStalk E (g t)) (AnalyticStalk F t) := stalkAlg E F hg
  ∃ L : ∀ t, AnalyticStalk F t ⊗[AnalyticStalk E (g t)] fiberQuotient hf family (g t)
        ≃ₗ[AnalyticStalk F t] fiberQuotient hh family' t,
    Realizes (OReg F) (quotientPullReg hf family hg) (quotientReg hh family') L ∧
    (∀ t b x, quotientEquiv hh family' surj' dim' t (L t (b ⊗ₜ[AnalyticStalk E (g t)] x)) =
        b • pullStructureGerm q hf hh he hg t (quotientEquiv hf family surj dim (g t) x)) ∧
    (∀ t b (x : holomorphic E p (g t)),
      L t (b ⊗ₜ[AnalyticStalk E (g t)] (Submodule.Quotient.mk x)) =
        b • (Submodule.Quotient.mk (flatGerm q p r hg t x) : fiberQuotient hh family' t)) ∧
    ∀ t b x, L t (b ⊗ₜ[AnalyticStalk E (g t)] latticeProjection hf family (g t) x) =
      b • latticeProjection hh family' t (latticeGerm q p r t x)

theorem quotient_change (hc : AnalyticCartesian F D Z f h e g) :
    QuotientChange hf family surj dim q hh he hg family' surj' dim' := by
  let _ : ∀ t : T, Algebra (AnalyticStalk E (g t)) (AnalyticStalk F t) := stalkAlg E F hg
  let p := productsOfCurve family
  let r := productsOfCurve family'
  let a := quotientEquiv hf family surj dim
  let b := quotientEquiv hh family' surj' dim'
  choose Q hQ using fun t => (structureBaseChange q hf hh he hg hc
    surj dim family surj' dim' family' t).exists
  let L := fun t => (((a (g t)).baseChange (AnalyticStalk E (g t))
    (AnalyticStalk F t) _ _).trans (Q t)).trans (b t).symm
  have hl (t) (d : AnalyticStalk F t) (u : fiberQuotient hf family (g t)) :
      b t (L t (d ⊗ₜ[AnalyticStalk E (g t)] u)) =
        d • pullStructureGerm q hf hh he hg t (a (g t) u) := by
    change b t ((b t).symm (Q t (d ⊗ₜ[AnalyticStalk E (g t)] a (g t) u))) = _
    rw [LinearEquiv.apply_symm_apply]
    exact hQ t d _
  have hm (t) (d : AnalyticStalk F t) (x : holomorphic E p (g t)) :
      L t (d ⊗ₜ[AnalyticStalk E (g t)] (Submodule.Quotient.mk x)) =
        d • (Submodule.Quotient.mk (flatGerm q p r hg t x) : fiberQuotient hh family' t) := by
    apply (b t).injective
    rw [hl,map_smul]
    exact congrArg (d • ·) (flatGerm_commutes q p r hg hf hh he t x)
  refine ⟨L,?_,hl,hm,?_⟩
  · let H := quotient_realizes hf family surj dim
    let K := quotient_realizes hh family' surj' dim'
    apply realize (ring_O F) K.source K.sourceGood
    apply tensor_iff (fun t : T => AnalyticStalk E (g t)) (good_O F)
      (H.sourceGood.inverse hg.continuous) K.sourceGood
      (fun t => (L t).toAddEquiv.toIntLinearEquiv) _ K.source.zero K.source.add
    intro t d v hd hv
    apply (K.criterion t _).mpr
    change oxReg F Z hh t (fun y => b y (L y (d y ⊗ₜ[AnalyticStalk E (g y)] v y)))
    simp only [hl]
    apply (module_ox F Z hh).smul t d _ hd
    apply pullStructureGerm_regular q hg hf hh he t (fun z => a (g z) (v z))
    obtain ⟨u,hu,huv⟩ := hv
    exact ⟨_,(H.criterion _ _).mp hu,huv.mono fun z hz => congrArg (a (g z)) hz⟩
  · intro t d x
    unfold latticeProjection
    rw [hm,flatGerm_coefficient]

end Flat
end ComplexFiberBundle.Geometry.PeriodMaps.DirectImage.RealPeriod.Cohomology
end
