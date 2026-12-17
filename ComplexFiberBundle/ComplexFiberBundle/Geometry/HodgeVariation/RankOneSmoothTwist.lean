import ComplexFiberBundle.Geometry.HodgeVariation.RankOneQuotientTwist
import ComplexFiberBundle.Geometry.HodgeVariation.GraphSurfaceMetric
import ComplexFiberBundle.Geometry.HodgeVariation.GraphSmooth

/-! Rank one on a family of curves. One fixed integral period frame,
one presentation of the surface group and one polarized metric serve
for a whole neighborhood. The two twisted identities are evaluated on
classes and their tests run over all singular-period logarithms. -/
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

def RankOneSmoothTwist : Prop :=
  ∃ A₀ : HolomorphicComparison.{0,0,0} f, ∀ s : S,
    ∃ (k : ℕ) (m : LocalGraph hf family k)
      (C Γ : Type) (_ : TopologicalSpace C) (_ : Group Γ) (_ : MulAction Γ C)
      (_ : SimplyConnectedSpace C) (M : (FreeGroup (Letter k) ⧸ normalRelator k) ≃* Γ)
      (u : Fin (k+k) → Γ → ℝ) (Q : RealForm k),
      s ∈ m.dom ∧ 2 ≤ k ∧
      IsFrame (kerReg E D hf (productsOfCurve family)) m.dom (fun t h => m.fieldFrame t h) ∧
      m.IsCupForm M u Q ∧ (∀ x y, Q x y = -Q y x) ∧
      ∀ᶠ r in 𝓝 s, ∃ (hr : r ∈ m.dom) (hc : ConnectedSpace (CurveFiber f r)),
        letI := hc
        HasGenus (CurveFiber f r) k ∧
        m.SurfacePeriods r hr C Γ u ∧
        Polarized.Compatible Q (m.rePart r) (m.imPart r) ∧
        m.SmoothMetricTwist r Q ∧ m.NormLaw r Q ∧
        m.FiberLaw r hr surj dim A₀ Q ∧ m.QuotientLaw r hr A₀ Q

theorem rankOneSmoothTwist
    (genus : ∀ s : S, ∃ g : ℕ, 2 ≤ g ∧ HasGenus (CurveFiber f s) g) :
    RankOneSmoothTwist (hf := hf) (family := family) surj dim := by
  choose g hg h using genus
  let _ : ∀ r, ConnectedSpace (CurveFiber f r) := fun r => (h r).1
  obtain ⟨A₀⟩ := variable_flat f family g h
  refine ⟨A₀,fun s => ?_⟩
  obtain ⟨k,m,hs⟩ := graph_exists (hf := hf) (family := family) surj dim s
  have hkg := m.block_genus s hs (h s)
  have hk : 2 ≤ k := hkg.symm ▸ hg s
  have hks : HasGenus (CurveFiber f s) k := hkg.symm ▸ h s
  obtain ⟨C,Γ,tc,a,d,sc,M,u,Q,hm,hQ,H⟩ := m.surface_metric s hs surj dim hks
  refine ⟨k,m,C,Γ,tc,a,d,sc,M,u,Q,hs,hk,m.isFrame_field,hm,hQ,?_⟩
  filter_upwards [m.dom.isOpen.eventually_mem hs,eventually_eventually_nhds.mpr H] with r hr hn
  obtain ⟨hc,hp⟩ := hn.self_of_nhds
  have hg' : HasGenus (CurveFiber f r) k := (m.block_genus r hr (h r)).symm ▸ h r
  have he := m.chart_polarized r hr Q (hn.mono fun _ h' => h'.1)
  have hl := m.fiber_law r hr surj dim A₀ Q hQ he
  exact ⟨hr,(h r).1,hg',hp hr,hc,m.smooth_metric_twist r hr Q,
    m.norm_law r Q (by omega) hQ hc,hl,LocalGraph.quotient_law surj dim m r hr A₀ Q hl⟩

end ComplexFiberBundle.Geometry.PeriodMaps.DirectImage.RealPeriod.Cohomology.Curve
end
