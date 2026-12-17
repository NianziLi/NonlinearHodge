import ComplexFiberBundle.Geometry.HodgeVariation.GraphRealization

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


open RelativeDifferential
open ComplexFiberBundle.Geometry.PeriodMaps.CurveRank
open NonlinearHodge.PaperGeometry.PeriodCoordinates
open TConnection ZeroHiggs
open ComplexFiberBundle.Geometry.PeriodMaps.RelativeCurve

variable {S X D E : Type} [TopologicalSpace S] [TopologicalSpace X] {f : X → S}
  [NormedAddCommGroup D] [NormedSpace ℂ D] [ChartedSpace D X]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E S]
  {hf : ContMDiff 𝓘(ℂ,D) 𝓘(ℂ,E) ⊤ f} {family : SmoothProjectiveCurves f}
  {k : ℕ}

namespace LocalGraph
variable (m : LocalGraph hf family k) (r : S) (hr : r ∈ m.dom)

/-- Both vector and form coordinates are evaluated on the base manifold. -/
theorem abel_hol (b : fiberQuotient hf family r) :
    ∀ᶠ y in 𝓝 r, MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,PeriodCharts.D k) (m.abel r hr b) y := by
  filter_upwards [m.dom.isOpen.eventually_mem hr,
    Filter.eventually_all.mpr (entries_hol (m.m.b r (m.sub hr) b))] with y hy h
  have H : MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,PeriodCharts.D k)
      (entries (m.m.b r (m.sub hr) b)) y :=
    mdifferentiableAt_pi_space.mpr fun j => (h j).mdifferentiableAt (by simp)
  exact ((m.hb y hy).mdifferentiableAt (by simp)).clm_apply H

theorem field_hol (u : ↥(hodgeKernel E D hf (productsOfCurve family) r)) :
    ∀ᶠ y in 𝓝 r, MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,PeriodCharts.D k) (m.field r hr u) y := by
  filter_upwards [Filter.eventually_all.mpr
    (entries_hol (m.m.v r (m.sub hr) u.val))] with y h
  have H : MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,PeriodCharts.D k)
      (fun t => (m.vector r hr u.val t).1) y :=
    mdifferentiableAt_pi_space.mpr fun j =>
      (h (m.e.symm (.inl j))).mdifferentiableAt (by simp)
  exact H.const_smul (scale⁻¹)

variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) 1 S]

theorem abel_surj (q : S → PeriodCharts.D k)
    (hq : ∀ᶠ y in 𝓝 r, MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,PeriodCharts.D k) q y) :
    ∃ b, m.abel r hr b =ᶠ[𝓝 r] q := by
  let v := fun y => (m.B y).symm (q y)
  have hv (j : Fin k) : analyticGerms E r ↑(fun y => v y j) := by
    apply germ_of_mdiff
    filter_upwards [m.dom.isOpen.eventually_mem hr,hq] with y hy h
    have hm : MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,PeriodCharts.D k) v y :=
      ((m.hi y hy).mdifferentiableAt (by simp)).clm_apply h
    exact mdifferentiableAt_pi_space.mp hm j
  let L := m.m.b r (m.sub hr)
  refine ⟨L.symm (germFrameVec v hv),?_⟩
  filter_upwards [entries_frame v hv] with y hy
  change m.B y (entries (L (L.symm (germFrameVec v hv))) y) = _
  rw [L.apply_symm_apply,hy]
  exact (m.B y).apply_symm_apply (q y)

def matrixLinear (k : ℕ) :
    MarkedPeriodMatrix k →L[ℂ] PeriodCharts.D k →L[ℂ] PeriodCharts.D k :=
  LinearMap.toContinuousLinearMap {
    toFun := mat
    map_add' := by
      intro a b
      apply ContinuousLinearMap.ext
      intro v
      exact Matrix.add_mulVec a b v
    map_smul' := by
      intro a b
      apply ContinuousLinearMap.ext
      intro v
      exact Matrix.smul_mulVec a b v }

theorem field_surj (p : S → PeriodCharts.D k)
    (hp : ∀ᶠ y in 𝓝 r, MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,PeriodCharts.D k) p y) :
    ∃ u, m.field r hr u =ᶠ[𝓝 r] p := by
  let v := fun y => incl (m.π y) (p y)
  have hv : ∀ᶠ y in 𝓝 r, MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,Two k) v y := by
    filter_upwards [m.dom.isOpen.eventually_mem hr,hp] with y hy h
    have hm := ((matrixLinear k).mdifferentiableAt.comp y
      ((m.hol y hy).mdifferentiableAt (by simp))).clm_apply h
    exact (h.const_smul scale).prodMk_space (hm.const_smul scale).neg
  obtain ⟨x,hx⟩ := m.vector_full r hr v hv
  have hk : (Submodule.Quotient.mk x : fiberQuotient hf family r) = 0 := by
    apply m.abel_inj r hr
    have he : ∀ᶠ y in 𝓝 r, ∀ j, entries (0 : Fin k → AnalyticStalk E r) y j = 0 :=
      Filter.eventually_all.mpr fun j => Germ.coe_eq.mp (entries_eq _ j)
    filter_upwards [m.projection r hr x,hx,he] with y h hy h₀
    rw [h,hy,abel,map_zero,show entries (0 : Fin k → AnalyticStalk E r) y = 0 from funext h₀,map_zero]
    simp [v,incl,proj]
  refine ⟨⟨x,(Submodule.Quotient.mk_eq_zero _).mp hk⟩,?_⟩
  filter_upwards [hx] with y hy
  change scale⁻¹ • (m.vector r hr x y).1 = p y
  rw [hy]
  exact inv_smul_smul₀ scale_ne (p y)

end LocalGraph

end ComplexFiberBundle.Geometry.PeriodMaps.DirectImage.RealPeriod.Cohomology.Curve
end
