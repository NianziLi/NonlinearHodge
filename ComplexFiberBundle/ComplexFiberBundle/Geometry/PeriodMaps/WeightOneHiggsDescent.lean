import ComplexFiberBundle.Geometry.PeriodMaps.PeriodFieldUniqueness
import ComplexFiberBundle.Geometry.PeriodMaps.CurveCentralAction

/-!
# Descent and the rank-one Kodaira–Spencer field

The same variation V occurs on both sides of the comparison. A marking
means that the specified V presents the integral local system and Hodge
filtration of the given family. It contains no connections on lines or
maps into a moduli space. The residue below is computed from punctured
isomonodromy in these coordinates. All curve families are allowed, with
no genus restriction.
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
open ComplexFiberBundle.Geometry.PeriodMaps.Rees
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000


open TConnection ZeroHiggs ScalarHiggs

variable {S E I : Type} [TopologicalSpace S]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {k : ℕ} [TopologicalSpace (Point S k)] (V : Variation S E I k)

def CurveAction : Prop :=
  ∀ {X D : Type} [TopologicalSpace X] [T2Space X] [RegularSpace X]
    [NormedAddCommGroup D] [NormedSpace ℂ D] [FiniteDimensional ℂ D]
    [ChartedSpace D X] [IsManifold 𝓘(ℂ,D) 1 X]
    [ChartedSpace E S] [IsManifold 𝓘(ℂ,E) 1 S]
    {f : X → S} {hf : ContMDiff 𝓘(ℂ,D) 𝓘(ℂ,E) ⊤ f}
    {family : SmoothProjectiveCurves f}
    (surj : ∀ x, Function.Surjective (mfderiv 𝓘(ℂ,D) 𝓘(ℂ,E) f x))
    (dim : 1 = Module.finrank ℂ D - Module.finrank ℂ E)
    (m : Marking hf family V)
    (W : Opens S) (i : I) (s : W) (hs : s.val ∈ (V.ch i).base.source),
    (∀ (t : S → ℂ), Parameter E W t → ∀ (L : Line hf W), DegreeZero hf L →
      ∀ (β : UnitForms hf L), LineConnection hf t L β →
      ∃ (U : Opens S) (hu : s.val ∈ U) (j : U ≤ W)
        (a : Logarithms hf U) (R : RefinedLog hf j L a) (c : BasicCocycle hf U),
        TConnection.Compatible hf t a (refinedForms hf R β) ∧
        Nonempty (Resolves hf t a (refinedForms hf R β) c) ∧
        ∀ᶠ y in 𝓝 s.val, MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,Pair k)
          (m.rees i ⟨s.val,hu⟩ hs surj dim a c) y) ∧
    (∀ (t : S → ℂ), Parameter E W t → ∀ (z : S → Pair k),
      (∀ᶠ y in 𝓝 s.val, MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,Pair k) z y) →
      ∃ (U : Opens S) (hu : s.val ∈ U) (_ : U ≤ W)
        (a : Logarithms hf U) (α : LocalForms hf a) (c : BasicCocycle hf U),
        LineConnection hf t (expTransitions D a) α ∧ Nonempty (Resolves hf t a α c) ∧
        m.rees i ⟨s.val,hu⟩ hs surj dim a c =ᶠ[𝓝 s.val] z) ∧
    (∀ (t : S → ℂ), Parameter E W t →
      ∀ {Ω : Opens S} {j : W ≤ Ω} {L : Line hf Ω} {β : UnitForms hf L},
      LineConnection hf t L β → ∀ {a a' : Logarithms hf W}
        (R : RefinedLog hf j L a) (R' : RefinedLog hf j L a') {c c' : BasicCocycle hf W},
        Resolves hf t a (refinedForms hf R β) c →
        Resolves hf t a' (refinedForms hf R' β) c' →
        ∃ N : ZVec k, ∀ᶠ y in 𝓝 s.val,
          signed (m.rees i s hs surj dim a' c' y) =
            signed (m.rees i s hs surj dim a c y) +
              translation ((V.ch i).loc ((V.ch i).base y)) (t y) N) ∧
    ∃ p : SourceAtlas surj dim m s.val i hs,
      ∀ z : HiggsSections hf family surj dim W,
        m.Central i s hs surj dim z ∧ m.AtClass i s hs surj dim p z ∧
        m.Residual i s hs surj dim p z

theorem curve_action : CurveAction V := by
  intro X D _ _ _ _ _ _ _ _ _ _ f hf family surj dim m W i s hs
  obtain ⟨p,hp⟩ := m.nonabelianResidual i s hs surj dim
  refine ⟨fun _ ht => m.connection_chart i s hs surj dim ht,?_,?_,p,fun z =>
    ⟨m.central_action i s hs surj dim z,hp z,m.residual i s hs surj dim p z⟩⟩
  · intro t ht z hz
    obtain ⟨U,hu,j,a,α,c,h,hc,e⟩ := m.chart_germ i s hs surj dim ht z hz
    exact ⟨U,hu,j,a,α,c,(exp_operator_iff hf a α).mpr h,hc,e⟩
  · intro t ht Ω j L β e a a' R R' c c' P Q
    exact m.independent i s hs surj dim ht e R R' P Q

end ComplexFiberBundle.Geometry.PeriodMaps.DirectImage.RealPeriod.Cohomology.Curve
end

noncomputable section
open Set Filter Topology
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open NzLean.VariationNonabelianHodgeStructure.PeriodCharts
open NzLean.VariationNonabelianHodgeStructure.PeriodCharts.Variation
namespace ComplexFiberBundle.Geometry.PeriodMaps
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000


open DirectImage.RealPeriod.Cohomology.Curve

/-- The unique holomorphic commuting vertical descent, with its value for
every extension in the Hodge bundle, agrees in the curve case with the
residue of the horizontal lifts of actual degree-zero line connections. -/
theorem weightOneHiggsDescent {S E I : Type} {k : ℕ}
    [TopologicalSpace S] [TopologicalSpace (Point S k)]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (V : Variation S E I k) : Descent V ∧ CurveAction V :=
  ⟨holomorphic_descent V,curve_action V⟩

end ComplexFiberBundle.Geometry.PeriodMaps
end
