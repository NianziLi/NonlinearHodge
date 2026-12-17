import ComplexFiberBundle.Geometry.PeriodMaps.HodgeBundleBaseChange
import ComplexFiberBundle.Geometry.PeriodMaps.HolomorphicHodgeBundles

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

/-- Stalks of the quotient by the period subbundle. -/
abbrev fiberQuotient (s : S) :=
  holomorphic E (productsOfCurve family) s ⧸
    LinearMap.ker (analyticToOxLinear E D hf (productsOfCurve family) s)

/-- A section of the quotient locally lifts to a section of V. -/
def quotientReg : Reg (fiberQuotient hf family) :=
  fun s u => ∃ v, HReg E (productsOfCurve family) s v ∧
    ∀ᶠ t in 𝓝 s, (Submodule.Quotient.mk (v t) : fiberQuotient hf family t) = u t

def quotientEquiv (s : S) :
    fiberQuotient hf family s ≃ₗ[AnalyticStalk E s] oxGerm E D hf s :=
  LinearMap.quotKerEquivOfSurjective (analyticToOxLinear E D hf (productsOfCurve family) s)
    (locally_split_direct_image hf family surj dim s).1

theorem quotientEquiv_mk (s : S) (x : holomorphic E (productsOfCurve family) s) :
    quotientEquiv hf family surj dim s (Submodule.Quotient.mk x) =
      analyticToOxLinear E D hf (productsOfCurve family) s x := rfl

/-- Both directions of regularity. This identifies the quotient sheaf,
including over opens where surjectivity on global sections is unavailable. -/
theorem quotientReg_iff (s : S) (u : ∀ t, fiberQuotient hf family t) :
    quotientReg hf family s u ↔
      oxReg E D hf s (fun t => quotientEquiv hf family surj dim t (u t)) := by
  constructor
  · rintro ⟨v,hv,he⟩
    exact (good_ox E D hf).congr
      (he.mono fun t ht => congrArg (quotientEquiv hf family surj dim t) ht)
      (analyticToOx_regular E D hf (productsOfCurve family) s v hv)
  · intro hu
    obtain ⟨x,hx⟩ := Submodule.Quotient.mk_surjective _ (u s)
    obtain ⟨v,hv,he⟩ := (good_H E (productsOfCurve family)).full s x
    refine ⟨v,hv,?_⟩
    have hw := (good_ox E D hf).separated
      (analyticToOx_regular E D hf (productsOfCurve family) s v hv) hu
      (by rw [he,← hx,quotientEquiv_mk])
    exact hw.mono fun t ht => (quotientEquiv hf family surj dim t).injective ht


theorem quotient_realizes :
    Realizes (OReg E) (quotientReg hf family) (oxReg E D hf)
      (quotientEquiv hf family surj dim) :=
  realize (ring_O E) (module_ox E D hf) (good_ox E D hf)
    (quotientEquiv hf family surj dim) (quotientReg_iff hf family surj dim)

def latticeProjection (s : S) (x : lattice (productsOfCurve family) s) :
    fiberQuotient hf family s :=
  Submodule.Quotient.mk (coefficient E (productsOfCurve family) s x)

theorem quotient_integral (s : S) (x : lattice (productsOfCurve family) s) :
    quotientEquiv hf family surj dim s (latticeProjection hf family s x) =
      mapIntToOx E D hf (productsOfCurve family) s x := by
  have h := analyticToOxLinear_tmul E D hf (productsOfCurve family) s 1 x
  rw [scalarMap_tmul,one_smul,one_smul] at h
  exact h

theorem quotient_lattice (s : S) :
    quotientEquiv hf family surj dim s '' Set.range (latticeProjection hf family s) =
      Set.range (mapIntToOx E D hf (productsOfCurve family) s) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨_,⟨x,rfl⟩,rfl⟩
    exact ⟨x,(quotient_integral hf family surj dim s x).symm⟩
  · rintro _ ⟨x,rfl⟩
    exact ⟨_,⟨x,rfl⟩,quotient_integral hf family surj dim s x⟩

end Flat
end ComplexFiberBundle.Geometry.PeriodMaps.DirectImage.RealPeriod.Cohomology
end
