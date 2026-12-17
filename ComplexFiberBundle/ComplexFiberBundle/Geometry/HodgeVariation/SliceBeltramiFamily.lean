import ComplexFiberBundle.Geometry.HodgeVariation.MovingBeltramiAxis
import ComplexFiberBundle.Geometry.HodgeVariation.SliceTensorValues
import ComplexFiberBundle.Geometry.HodgeVariation.FiniteSliceTangent

noncomputable section
open Complex LieAlgebra Filter MeasureTheory
open scoped Manifold ContDiff Topology ComplexConjugate
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open NzLean.VariationNonabelianHodgeStructure.HarmonicAdjointSwap
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift.HiggsData
open ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault
open ComplexFiberBundle.Geometry.HodgeVariation.RotatedVerticalRepresentative
open ComplexFiberBundle.Geometry.HodgeVariation.FiberRotationOnHarmonicClasses
open ComplexFiberBundle.Geometry.HodgeVariation.PlanarDolbeault
open ComplexFiberBundle.Geometry.HodgeVariation.CurveStokes
open ComplexFiberBundle.Geometry.HodgeVariation.LinearizedHodge
open ComplexFiberBundle.Geometry.HodgeVariation.ChernFrameTransfer
open ComplexFiberBundle.Geometry.HodgeVariation.ChernFrameTransfer.MovingReduction
open ComplexFiberBundle.Geometry.Energy
open ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation
open ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation.Connection.Product
namespace ComplexFiberBundle.Geometry.HodgeVariation.RelativeJoint.Coordinates
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
variable {X ι : Type*} [TopologicalSpace X] {j : CurveAtlas X ι}
  {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]

open BeltramiEnergy Set Dirichlet Dirichlet.Reduction
open Dirichlet.Reduction.Harmonic Dirichlet.Parametric MetricJet

open HiggsJets HiggsJets.QuadraticInvariant HiggsJets.QuadraticIntegral
open ProductVariation

open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts
open ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.JointReal
open ComplexFiberBundle.Geometry.HodgeVariation.SignedFiber

variable {G Y : Type*} [TopologicalSpace G] [Group G] [IsTopologicalGroup G] [TopologicalSpace Y]
    {n : ℕ} {g₀ : GroupFrame G L n} {Q : Principal g₀ j Y}
    {P : HiggsData Q.adjoint} {D : PrincipalJet Q.adjoint}
    {Ω B E : Type*} [TopologicalSpace B] [NormedAddCommGroup E] [NormedSpace ℂ E]
    {O : FiniteSlices Ω} {i : O.I} {p : Ω → B} {N : ComplexBase B}
    {c : HitchinConnection P D} {σ : Coord (O.d i) → E}
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

local notation "M₀" => Coord (N.dim (p (O.label i 0)))

/-- In the marked family, the complex structure at the first
product coordinate is the pullback of the actual slice structure.
The marking may depend on both coordinates. -/
def BaseReading (t : O.TangentData i p N c σ)
    (R : SliceValues P σ t.r) (A : SliceMotion j (Coord (O.d i))) (F : Family M₀ j) : Prop :=
  ∀ a z, z ∈ (j.e a).target → ∀ᶠ x in 𝓝 0,
    R.base a (x,A.localMap a (x,z),A.spatial a (x,z) 1) =
    A.spatial a (x,z)
      (structureAt (higgsFactor * (F.m (O.baseExpression i p N x - O.baseExpression i p N 0)).v a z) 1)

theorem beltrami_family_direction (t : O.TangentData i p N c σ)
    (R : SliceValues P σ t.r) (A : SliceMotion j (Coord (O.d i))) (F : Family M₀ j)
    (hr : BaseReading t R A F) (k : ProductCoordinates c M₀ W)
    (T : M₀ × W → Coord (O.d i)) (hT : T (0,0) = 0) (dT : ContDiffAt ℝ ∞ T (0,0))
    (hp : ∀ᶠ v in 𝓝 (0,0), O.baseExpression i p N (T v) =
      O.baseExpression i p N 0 + v.1)
    (hdt : ∀ v, t.d (fderiv ℝ T (0,0) v) = k.joint v) (m : M₀) :
    baseEquiv j (classOf (direction F m)) = k.base m := by
  let y := fderiv ℝ T (0,0) (m,0)
  obtain ⟨u,hu,hc⟩ := t.hd y
  have hclass : (baseChanges j).mkQ (basePart P u) = k.base m := by
    change df P ((jointGauges P).mkQ u) = _
    rw [hc]
    change tangentProjection c (t.d (fderiv ℝ T (0,0) (m,0))) = _
    rw [hdt,k.forget]
  refine Eq.trans ?_ hclass
  change (baseChanges j).mkQ (baseForm (direction F m)) = _
  rw [← sub_eq_zero,← map_sub,← LinearMap.mem_ker,Submodule.ker_mkQ]
  refine ⟨correctionField (A.velocity y),?_⟩
  intro a z hz
  let γ := fun s : ℝ => T (s • m,0)
  have ht0 : γ 0 = 0 := by simp [γ,hT]
  have hl : HasDerivAt (fun s : ℝ => (s • m,(0:W))) (m,0) 0 := by
    simpa using! ((hasDerivAt_id' (0:ℝ)).smul_const m).prodMk (hasDerivAt_const _ (0:W))
  have ht : HasDerivAt γ y 0 := by
    have h := (dT.differentiableAt (by simp)).hasFDerivAt
    rw [← zero_smul ℝ m] at h
    simpa only [zero_smul] using! h.comp_hasDerivAt 0 hl
  have hlim : Tendsto γ (𝓝 0) (𝓝 0) := ht0 ▸ ht.continuousAt.tendsto
  have hline : Tendsto (fun s : ℝ => (s • m,(0:W))) (𝓝 0) (𝓝 (0,0)) := by
    simpa only [zero_smul] using hl.continuousAt.tendsto
  have ds := R.axis_speed ht0 ht t.hσ a z hz
  have hd := A.mark_rate ht0 ht hz (R.base a) (R.base_regular a z hz) ds
    (fun _ => I) (differentiableAt_const I) (R.base_zero a)
  have mf : (F.m ((0:ℝ) • m)).v a z = 0 := by rw [zero_smul,F.center _ _ hz]
  have hv := moving_axis A ht0 ht (speed_line F m hz) mf a z hz
  have hb := hd.unique (hv.congr_of_eventuallyEq (by
    filter_upwards [hline.eventually hp,hlim.eventually (hr a z hz)] with s h₁ h₂
    change O.baseExpression i p N (γ s) = _ + s • m at h₁
    rw [h₁,add_sub_cancel_left] at h₂
    exact h₂))
  have ha := ((A.velocity y).smooth a z hz).differentiableAt (by simp)
  rw [fderiv_fun_mul ha (differentiableAt_const I)] at hb
  simp [smul_eq_mul] at hb
  change ScalarBar _ _ ((direction F m).v a z - u.val.1 a z)
  rw [hu]
  exact correction_field_bar (A.velocity y) a z hz _ _ hb

end ComplexFiberBundle.Geometry.HodgeVariation.RelativeJoint.Coordinates
end
