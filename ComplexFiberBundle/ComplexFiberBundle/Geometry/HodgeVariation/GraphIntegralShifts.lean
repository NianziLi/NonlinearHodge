import ComplexFiberBundle.Geometry.HodgeVariation.GraphRealization
import ComplexFiberBundle.Geometry.PeriodMaps.CurveTestOrbits
import ComplexFiberBundle.Geometry.HodgeVariation.GraphDolbeaultCoordinates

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

def pairEquiv : ZVec k ≃ IntPair k where
  toFun := groupPair m.e
  invFun := mergePair m.e
  left_inv := merge_group m.e
  right_inv := group_merge m.e

theorem integer_pair (n : ZVec k) :
    groupPair m.e (integerIn k n) = intCoords (m.pairEquiv n) := rfl

theorem pair_integer (n : IntPair k) :
    groupPair m.e (integerIn k (m.pairEquiv.symm n)) = intCoords n := by
  rw [m.integer_pair,m.pairEquiv.apply_symm_apply]

theorem abel_add (b c : fiberQuotient hf family r) :
    ∀ᶠ y in 𝓝 r, m.abel r hr (b + c) y = m.abel r hr b y + m.abel r hr c y := by
  filter_upwards [entries_add (m.m.b r (m.sub hr) b) (m.m.b r (m.sub hr) c)] with y hy
  rw [abel,map_add,hy,map_add,abel,abel]

theorem abel_integer (v : lattice (productsOfCurve family) r) :
    ∀ᶠ y in 𝓝 r, m.abel r hr (latticeProjection hf family r v) y =
      proj (m.π y) (groupPair m.e (integerIn k (m.m.z r (m.sub hr) v))) := by
  filter_upwards [m.projection r hr (coefficient E (productsOfCurve family) r v),
    m.m.integral_eq r (m.sub hr) v] with y h hy
  rw [latticeProjection,h,vector,hy]

theorem abel_orbit (b c : fiberQuotient hf family r) :
    (∃ v, c = b + latticeProjection hf family r v) ↔
      ∃ n : ZVec k, ∀ᶠ y in 𝓝 r, m.abel r hr c y = m.abel r hr b y +
        proj (m.π y) (groupPair m.e (integerIn k n)) := by
  constructor
  · rintro ⟨v,rfl⟩
    refine ⟨m.m.z r (m.sub hr) v,?_⟩
    filter_upwards [m.abel_add r hr b (latticeProjection hf family r v),
      m.abel_integer r hr v] with y h hy
    rw [h,hy]
  · rintro ⟨n,hn⟩
    obtain ⟨v,rfl⟩ := (m.m.z r (m.sub hr)).surjective n
    refine ⟨v,m.abel_inj r hr ?_⟩
    filter_upwards [m.abel_add r hr b (latticeProjection hf family r v),
      m.abel_integer r hr v,hn] with y h hy e
    rw [h,hy,e]

variable [RegularSpace X] [T2Space X] [FiniteDimensional ℂ D] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,D) 1 X] [IsManifold 𝓘(ℂ,E) 1 S]
  (surj : ∀ x, Function.Surjective (mfderiv 𝓘(ℂ,D) 𝓘(ℂ,E) f x))
  (dim : 1 = Module.finrank ℂ D - Module.finrank ℂ E)

theorem abel_exp_iff (b c : fiberQuotient hf family r) :
    Exp hf family surj dim r b = Exp hf family surj dim r c ↔
      ∃ n : ZVec k, ∀ᶠ y in 𝓝 r, m.abel r hr c y = m.abel r hr b y +
        proj (m.π y) (groupPair m.e (integerIn k n)) := by
  rw [← Torus.toPicGerm_orbit,← Torus.toPicGerm_orbit,
    (Torus.toPicGerm hf family surj dim r).injective.eq_iff,Torus.orbit_eq]
  exact m.abel_orbit r hr b c

theorem dol_eq_iff (b c : fiberQuotient hf family r)
    (u v : ↥(hodgeKernel E D hf (productsOfCurve family) r)) :
    ((u,Exp hf family surj dim r b) : HiggsGerm hf family r) = (v,Exp hf family surj dim r c) ↔
      (m.field r hr u =ᶠ[𝓝 r] m.field r hr v) ∧
      ∃ n : ZVec k, ∀ᶠ y in 𝓝 r, m.abel r hr c y = m.abel r hr b y +
        proj (m.π y) (groupPair m.e (integerIn k n)) := by
  rw [Prod.mk.injEq,m.abel_exp_iff r hr surj dim]
  exact and_congr ⟨fun e => e ▸ Filter.EventuallyEq.rfl,m.field_inj r hr⟩ Iff.rfl

theorem dol_eq_iff_pair (b c : fiberQuotient hf family r)
    (u v : ↥(hodgeKernel E D hf (productsOfCurve family) r)) :
    ((u,Exp hf family surj dim r b) : HiggsGerm hf family r) = (v,Exp hf family surj dim r c) ↔
      (m.field r hr u =ᶠ[𝓝 r] m.field r hr v) ∧
      ∃ n : IntPair k, ∀ᶠ y in 𝓝 r, m.abel r hr c y = m.abel r hr b y +
        proj (m.π y) (intCoords n) := by
  rw [m.dol_eq_iff r hr surj dim]
  apply and_congr Iff.rfl
  constructor
  · rintro ⟨n,hn⟩
    exact ⟨m.pairEquiv n,hn⟩
  · rintro ⟨n,hn⟩
    refine ⟨m.pairEquiv.symm n,?_⟩
    filter_upwards [hn] with y hy
    rw [m.pair_integer]
    exact hy

end LocalGraph

end ComplexFiberBundle.Geometry.PeriodMaps.DirectImage.RealPeriod.Cohomology.Curve
end
