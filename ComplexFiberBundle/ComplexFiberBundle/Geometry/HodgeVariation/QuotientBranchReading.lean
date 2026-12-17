import ComplexFiberBundle.Geometry.HodgeVariation.QuotientResidualMap
import ComplexFiberBundle.Geometry.HodgeVariation.SliceComparisonDerivative

noncomputable section
open Set Filter
open scoped Topology ContDiff
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift.HiggsData
open ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault
open ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect
open ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.JointReal.FiniteSlices
open ComplexFiberBundle.Geometry.HodgeVariation
open ComplexFiberBundle.Geometry.HodgeVariation.JointComparison
open NonlinearHodge.PaperGeometry
open NonlinearHodge.PaperGeometry.SemisimpleEnergy
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
namespace ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison

set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2400000

variable {X S G : Type*} [TopologicalSpace X] [TopologicalSpace S]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {d : ℕ} {e : OpenPartialHomeomorph G (Coord d)}
    {f : X → S} {A : SmoothProjectiveCurves f}
    {L : ComplexLieChart e}
    {D : Type*} {plots : Plots D} {U : Set S} {s : S}

variable {N : MarkedNeighborhood A s}
    {H : D ≃ Part L A U} {C : GeometricChart plots} {a : C.D.Pts}
    {B : QuotientChart L (curveCoordinates A)} {b : B.D.Pts} {r : S}

namespace ProductGerm

variable (k : ProductGerm H (flatProduct N L).product C a B b r)

variable {X₀ ι : Type*} [TopologicalSpace X₀] {j : CurveAtlas X₀ ι}
  {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℂ 𝔤] {J : AdjointFrames j 𝔤}
  [FiniteDimensional ℂ 𝔤] {P : HiggsData J} {D₀ : PrincipalJet J}
  {M₀ : HitchinConnection P D₀}

/-- The complex-linear reading is obtained by differentiating the actual
uniformizing coordinates. The first projected real derivative of the
marked product supplies its base component. -/
theorem joint_of_branch {m n l : ℕ} {x : Coord n}
    (z : Coord C.D.dim → Coord n) (hz : z a.val = x) (dz : DifferentiableAt ℂ z a.val)
    (iz : Function.Bijective (fderiv ℂ z a.val))
    (π : Coord n → Coord l) (ξ : Coord n → Coord m)
    (dξ : DifferentiableAt ℂ ξ x)
    (θ : Coord m ≃ₗ[ℂ] SemiharmonicTangent M₀)
    (base : Coord l →ₗ[ℂ] BaseTangent j)
    (hbase : ∀ v, tangentProjection M₀ (θ (fderiv ℂ ξ x v)) = base (fderiv ℂ π x v))
    (V : LinearMap.ker (fderiv ℂ π x).toLinearMap ≃ₗ[ℂ] LinearMap.ker (tangentProjection M₀))
    (hV : ∀ v, (V v).val = θ (fderiv ℂ ξ x v.val))
    (T : Coord l ≃ₗ[ℂ] Coord (A.baseDimension r))
    (hT : ∀ v, (k.E v).1 = T (fderiv ℂ π x (fderiv ℂ z a.val v))) :
    ∃ τ : k.JointReading M₀, (∀ v, τ.total v = θ (fderiv ℂ (ξ ∘ z) a.val v)) ∧
      (∀ w, τ.base (T w) = base w) := by
  let W := LinearEquiv.ofBijective (fderiv ℂ z a.val).toLinearMap iz
  let p := T.toLinearMap.comp ((fderiv ℂ π x).toLinearMap.comp W.toLinearMap)
  let Q := θ.toLinearMap.comp ((fderiv ℂ ξ x).toLinearMap.comp W.toLinearMap)
  let Z := kernelTransport (fderiv ℂ π x).toLinearMap p W.symm T (by
    intro v
    change T (fderiv ℂ π x (W (W.symm v))) = _
    rw [W.apply_symm_apply]
    rfl)
  have hh : ∀ v, tangentProjection M₀ (Q v) = (base.comp T.symm.toLinearMap) (p v) := by
    intro v
    change tangentProjection M₀ (θ (fderiv ℂ ξ x (W v))) =
      base (T.symm (T (fderiv ℂ π x (W v))))
    rw [hbase,T.symm_apply_apply]
  have hq : ∀ v : LinearMap.ker p, Q v.val = ((Z.symm.trans V) v).val := by
    intro v
    exact (hV (Z.symm v)).symm
  refine ⟨⟨p,fun v => (hT v).symm,base.comp T.symm.toLinearMap,Q,hh,Z.symm.trans V,hq⟩,?_,?_⟩
  · intro v
    rw [fderiv_comp _ (show DifferentiableAt ℂ ξ (z a.val) by rw [hz]; exact dξ) dz,hz]
    rfl
  · intro w
    change base (T.symm (T w)) = _
    rw [T.symm_apply_apply]

end ProductGerm
end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison
end
