import ComplexFiberBundle.Geometry.HodgeVariation.GraphAnalyticCoordinates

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

/-- The scaled first block is an analytic-stalk linear map on the
actual kernel of the coefficient map to the holomorphic direct image. -/
def fieldMap :
    ↥(hodgeKernel E D hf (productsOfCurve family) r) →ₗ[AnalyticStalk E r]
      (Fin k → AnalyticStalk E r) where
  toFun u := constantsMap E r (scale⁻¹) •
    (groupPair m.e (m.m.v r (m.sub hr) u.val)).1
  map_add' := by
    intro u v
    funext j
    simp [groupPair,mul_add]
  map_smul' := by
    intro a u
    funext j
    simp [groupPair,mul_left_comm]

theorem fieldMap_entries (u : ↥(hodgeKernel E D hf (productsOfCurve family) r)) :
    entries (m.fieldMap r hr u) =ᶠ[𝓝 r] m.field r hr u :=
  entries_scale (groupPair m.e (m.m.v r (m.sub hr) u.val)).1 (fun _ => scale⁻¹)
    (constantsMap E r (scale⁻¹)).property

variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) 1 S]

theorem fieldMap_bijective : Function.Bijective (m.fieldMap r hr) := by
  constructor
  · intro u v h
    apply m.field_inj r hr
    exact (m.fieldMap_entries r hr u).symm.trans (h.symm ▸ m.fieldMap_entries r hr v)
  · intro p
    have h : ∀ᶠ y in 𝓝 r, MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,PeriodCharts.D k) (entries p) y := by
      filter_upwards [Filter.eventually_all.mpr (entries_hol p)] with y hy
      exact mdifferentiableAt_pi_space.mpr fun i => (hy i).mdifferentiableAt (by simp)
    obtain ⟨u,hu⟩ := m.field_surj r hr _ h
    exact ⟨u,entries_injective ((m.fieldMap_entries r hr u).trans hu)⟩

def fieldFrame :
    ↥(hodgeKernel E D hf (productsOfCurve family) r) ≃ₗ[AnalyticStalk E r]
      (Fin k → AnalyticStalk E r) :=
  LinearEquiv.ofBijective (m.fieldMap r hr) (m.fieldMap_bijective r hr)

include hr in
theorem fieldFrame_regular (u : ∀ t, ↥(hodgeKernel E D hf (productsOfCurve family) t))
    (hu : kerReg E D hf (productsOfCurve family) r u) :
    ∃ a : Fin k → ∀ t, AnalyticStalk E t,
      (∀ i, OReg E r (a i)) ∧ ∀ᶠ t in 𝓝 r, ∀ ht : t ∈ m.dom, ∀ i,
        m.fieldFrame t ht (u t) i = a i t := by
  have hc : OReg E r (fun t => constantsMap E t (scale⁻¹)) :=
    ⟨fun _ => scale⁻¹,Eventually.of_forall fun _ => rfl⟩
  have h := (module_H E (productsOfCurve family)).smul r _
    (fun t => (u t).val) hc hu
  obtain ⟨a,ha,ea⟩ := (m.m.v_reg r (m.sub hr) _).mp h
  let e := fun i => m.e.symm (.inl i)
  refine ⟨fun i => a (e i),fun i => ha _,?_⟩
  filter_upwards [ea] with t ht
  intro h i
  have v := ht (m.sub h) (e i)
  rw [map_smul] at v
  exact v

/-- The analytic coordinates identify the entire kernel sheaf on the
graph domain, including the inverse implication for regular sections. -/
theorem isFrame_field :
    IsFrame (kerReg E D hf (productsOfCurve family)) m.dom (fun t h => m.fieldFrame t h) := by
  intro s hs u
  refine ⟨m.fieldFrame_regular s hs u,?_⟩
  rintro ⟨a,ha,ea⟩
  have h := kerReg_good E D hf (productsOfCurve family)
  obtain ⟨v,hv,ev⟩ := h.full s (u s)
  obtain ⟨b,hb,eb⟩ := m.fieldFrame_regular s hs v hv
  have he (i : Fin k) : ∀ᶠ t in 𝓝 s, b i t = a i t := by
    apply (good_O E).separated (hb i) (ha i)
    rw [← eb.self_of_nhds hs i,ev,ea.self_of_nhds hs i]
  apply h.congr _ hv
  filter_upwards [ea,eb,Filter.eventually_all.mpr he,m.dom.isOpen.eventually_mem hs]
    with t h₁ h₂ h₃ ht
  apply (m.fieldFrame t ht).injective
  funext i
  rw [h₂ ht i,h₃ i,h₁ ht i]

end LocalGraph

end ComplexFiberBundle.Geometry.PeriodMaps.DirectImage.RealPeriod.Cohomology.Curve
end
