import ComplexFiberBundle.Geometry.HodgeVariation.RankOneSmoothTwist
import ComplexFiberBundle.Geometry.HodgeVariation.FrameTwist

/-! The transition matrix is computed from the actual integral
cohomology frames. Its constancy on a neighborhood is proved using the
local system, and its action is tested on singular periods. -/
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
open ComplexFiberBundle.Geometry.PeriodMaps.FlatPeriods.CechPeriod
open ComplexFiberBundle.Geometry.PeriodMaps.SingularPath
open NonlinearHodge.PaperGeometry.PeriodCoordinates.Polarized
namespace LocalGraph
variable (m n : LocalGraph hf family k) (s : S) (hs : s ∈ m.dom) (ht : s ∈ n.dom)
local notation "R" => RealBlock k
local notation "C" => Coordinates (Fin k → ℝ)

def transCols (j : Fin (k+k)) :=
  n.m.z s (n.sub ht) (m.column s hs j)

theorem transCols_near :
    ∀ᶠ y in 𝓝 s, ∀ h : y ∈ m.dom, ∀ h' : y ∈ n.dom,
      m.transCols n y h h' = m.transCols n s hs ht := by
  classical
  have h (j : Fin (k+k)) :
      ∀ᶠ y in 𝓝 s, ∀ h : y ∈ m.dom, ∀ h' : y ∈ n.dom,
        m.transCols n y h h' j = m.transCols n s hs ht j := by
    let x := fun y => if h : y ∈ m.dom then m.column y h j else 0
    have hx : ZReg (productsOfCurve family) s x := by
      apply (m.m.z_reg s (m.sub hs) x).mpr
      filter_upwards [m.dom.isOpen.eventually_mem hs] with y hy h
      have h' : y ∈ m.dom := hy
      simp only [x,dite_eq_left h',dite_eq_left hs,column,LinearEquiv.apply_symm_apply]
    filter_upwards [(n.m.z_reg s (n.sub ht) x).mp hx] with y hy h h'
    simpa only [transCols,x,dite_eq_left h,dite_eq_left hs] using hy (n.sub h')
  filter_upwards [Filter.eventually_all.mpr h] with y hy h h'
  exact funext fun j => hy j h h'

def realTrans : R →ₗ[ℝ] R where
  toFun x := groupPair n.e (realSum m.e (fun j i => (m.transCols n s hs ht j i : ℝ)) x)
  map_add' a b := by rw [map_add]; rfl
  map_smul' a b := by rw [map_smul]; rfl

theorem realTrans_near :
    ∀ᶠ y in 𝓝 s, ∀ h : y ∈ m.dom, ∀ h' : y ∈ n.dom,
      m.realTrans n y h h' = m.realTrans n s hs ht := by
  filter_upwards [m.transCols_near n s hs ht] with y hy h h'
  apply LinearMap.ext
  intro x
  simp only [realTrans,LinearMap.coe_mk,AddHom.coe_mk,hy h h']

theorem realTrans_eq (x : R) :
    ofReal (m.realTrans n s hs ht x) =
      ∑ j, (mergePair m.e (ofReal x) j) •
        groupPair n.e (integerIn k (m.transCols n s hs ht j)) := by
  have e (j : Fin (k+k)) : mergePair m.e (ofReal x) j = (mergePair (A := ℝ) m.e x j : ℂ) := by
    unfold mergePair
    cases m.e j <;> rfl
  simp only [e,group_integer]
  apply Prod.ext <;> funext i <;>
    simp [realTrans,realSum,groupPair,ofReal,Prod.fst_sum,Prod.snd_sum]

theorem singular_real_trans (x : R) :
    n.singular s ht (ofReal (m.realTrans n s hs ht x)) = m.singular s hs (ofReal x) := by
  rw [m.realTrans_eq,map_sum]
  change _ = ∑ j, mergePair m.e (ofReal x) j • integral
    (evaluateStalk (productsOfCurve family) s (m.column s hs j))
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul]
  exact congrArg _ (n.singular_integral s ht (m.column s hs j))

theorem ofReal_injective : Function.Injective (ofReal (k := k)) := by
  intro x y h
  apply Prod.ext
  · funext i
    exact Complex.ofReal_injective (congrFun (congrArg Prod.fst h) i)
  · funext i
    exact Complex.ofReal_injective (congrFun (congrArg Prod.snd h) i)

variable [ConnectedSpace (CurveFiber f s)]

def overlap : R ≃L[ℝ] R :=
  (LinearEquiv.ofBijective (m.realTrans n s hs ht) (by
    have h : Function.Injective (m.realTrans n s hs ht) := by
      intro x y h
      apply ofReal_injective
      apply (m.singular_bijective s hs).1
      rw [← m.singular_real_trans n s hs ht,← m.singular_real_trans n s hs ht,h]
    exact ⟨h,(LinearMap.injective_iff_surjective (f := m.realTrans n s hs ht)).mp h⟩
  )).toContinuousLinearEquiv
end LocalGraph

end ComplexFiberBundle.Geometry.PeriodMaps.DirectImage.RealPeriod.Cohomology.Curve
end
