import ComplexFiberBundle.Geometry.PeriodMaps.IntegralTranslation

noncomputable section
open Set Filter Topology TopologicalSpace
open scoped ContDiff Manifold
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.HolomorphicConnections.TangentExtensionEvaluation
open NzLean.HolomorphicConnections.TangentExtensionEvaluation.GeometricLeray
open NonlinearHodge.PaperGeometry.MultiComplexRegularity
namespace ComplexFiberBundle.Geometry.PeriodMaps.DirectImage.RealPeriod.Cohomology.TConnection

open LocalSheaf Flat RelativeDifferential ZeroHiggs
open ComplexFiberBundle.Geometry.PeriodMaps.RelativeCurve

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {S X D E : Type} [TopologicalSpace S] [TopologicalSpace X] {f : X → S}
  [NormedAddCommGroup D] [NormedSpace ℂ D] [ChartedSpace D X]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E S]
  (hf : ContMDiff 𝓘(ℂ,D) 𝓘(ℂ,E) ⊤ f)
  {V : Opens S}

variable {t : S → ℂ} {a : Logarithms hf V} {α : LocalForms hf a}
    {c : BasicCocycle hf V}

variable (family : SmoothProjectiveCurves f)

theorem integerClass_representative (s : S) (x : lattice (productsOfCurve family) s) :
    ∃ (W : Opens S) (hs : s ∈ W) (n : IntegralCocycle hf W),
      (integerClass hf family n).val ⟨s,hs⟩ = x := by
  obtain ⟨W,hs,a,hx⟩ := abGerm.exists_open (latticeAbEquiv (productsOfCurve family) s x)
  obtain ⟨b,rfl⟩ := (GeometricLeray.comparison_bijective (invCoeff_germs f integerCoordinates)).surjective a
  have h (v : Cech.H1 (invCoeff f integerGerms integerCoordinates) (preOpen hf.continuous W)) :
      ∃ n : IntegralCocycle hf W, Cech.cl n = v := Quot.inductionOn v fun _ => ⟨_,rfl⟩
  obtain ⟨n,rfl⟩ := h b
  exact ⟨W,hs,n,hx.symm⟩

end ComplexFiberBundle.Geometry.PeriodMaps.DirectImage.RealPeriod.Cohomology.TConnection
end
