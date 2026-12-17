import ComplexFiberBundle.Geometry.HodgeVariation.GraphSingularCoordinates
import ComplexFiberBundle.Geometry.HodgeVariation.FlatDeckPeriods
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

namespace LocalGraph
variable {Y C Γ : Type} [TopologicalSpace Y] [TopologicalSpace C] [Group Γ] [MulAction Γ C]
    [LocallyPathConnectedSpace Y] [SimplyConnectedSpace C]
    [∀ t, LocallyPathConnectedSpace (CurveFiber f t)]
    (m : LocalGraph hf family k) {s : S} (hs : s ∈ m.dom)
    (b : FamilyChart f s Y) (P : Automorphic.DeckCover Y C Γ)

include hs in
/-- Each of the integral columns is locally constant as a real function
of the same deck group. No continuity in the choice of primitives is used. -/
theorem deck_axis (j : Fin (k+k)) :
    ∃ u : Γ → ℝ, ∀ᶠ t in 𝓝 s, ∀ ht : t ∈ m.dom, ∀ h : t ∈ b.U,
      (P.transport (IntegralFrame.homeo b t h)).period
        (specialization E (productsOfCurve family) t
          (coefficient E (productsOfCurve family) t (m.column t ht j))) =
        fun g => (u g : ℂ) := by
  classical
  let p := productsOfCurve family
  let d : ∀ t, lattice p t := fun t =>
    if ht : t ∈ m.dom then m.column t ht j else 0
  have he (t : S) (ht : t ∈ m.dom) : d t = m.column t ht j := dite_eq_left ht
  have hd : ZReg p s d := by
    apply (m.m.z_reg s (m.sub hs) d).mpr
    filter_upwards [m.dom.isOpen.eventually_mem hs] with t ht
    intro ht'
    rw [he t ht,he s hs]
    simp only [column,LinearEquiv.apply_symm_apply]
  obtain ⟨u,hu⟩ := P.period_constant E p b s b.center d hd
  refine ⟨u,?_⟩
  filter_upwards [hu] with t ht
  intro ht' h
  rw [← he t ht']
  exact ht h

include hs in
/-- With the whole marked period frame fixed, specialization of an
arbitrary holomorphic germ has deck periods given by its evaluated
coefficients in a fixed real period matrix. -/
theorem deck_columns :
    ∃ u : Fin (k+k) → Γ → ℝ, ∀ᶠ t in 𝓝 s, ∀ ht : t ∈ m.dom, ∀ h : t ∈ b.U,
      ∀ v : holomorphic E (productsOfCurve family) t,
      (P.transport (IntegralFrame.homeo b t h)).period
        (specialization E (productsOfCurve family) t v) =
        ∑ j, entries (m.m.v t (m.sub ht) v) t j • (fun g => (u j g : ℂ)) := by
  choose u hu using fun j => m.deck_axis hs b P j
  refine ⟨u,?_⟩
  filter_upwards [eventually_all.mpr hu] with t ht
  intro ht' h v
  let p := productsOfCurve family
  let Q := P.transport (IntegralFrame.homeo b t h)
  have he := congrArg (fun w => Q.period (specialization E p t w)) (m.expand t ht' v)
  rw [← he,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smulₛₗ,map_smul,analyticValue_rep (entries_eq (m.m.v t (m.sub ht') v) j).symm]
  rw [ht j ht' h]

end LocalGraph

end ComplexFiberBundle.Geometry.PeriodMaps.DirectImage.RealPeriod.Cohomology.Curve
end
