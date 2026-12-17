import ComplexFiberBundle.Geometry.Energy.HarmonicEnergyExtension
import Mathlib.Analysis.SpecialFunctions.Exponential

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

namespace ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
variable {X ι : Type*} [TopologicalSpace X] {j : CurveAtlas X ι}
  {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
  {J : AdjointFrames j L} {P : HiggsData J} {D : PrincipalJet J}

namespace Dirichlet
open BeltramiEnergy Set


namespace Parametric
open Reduction Reduction.Harmonic MetricJet
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A germ of conformal structures. Away from the central parameter
the dependence on the parameter is unrestricted. -/
structure Family (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (j : CurveAtlas X ι) where
  m : E → BeltramiRep j
  center : ∀ i z, z ∈ (j.e i).target → (m 0).v i z = 0
  smooth : ∀ i z, z ∈ (j.e i).target →
    ContDiffAt ℝ ∞ (fun p : E × ℂ => (m p.1).v i p.2) (0,z)

variable (F : Family E j)

def coeff (i : ι) (p : E × ℂ) := (F.m p.1).v i p.2

def speed (v : E) (i : ι) (z : ℂ) := fderiv ℝ (coeff F i) (0,z) (v,0)

theorem speed_smooth (v : E) {i : ι} {z : ℂ} (hz : z ∈ (j.e i).target) :
    ContDiffAt ℝ ∞ (speed F v i) z := by
  have hs : ContDiffAt ℝ ∞ (coeff F i) (0,z) := F.smooth i z hz
  have hf : ContDiffAt ℝ ∞ (fderiv ℝ (coeff F i)) (0,z) :=
    hs.fderiv_right (by simp)
  exact (hf.comp (f := fun w => ((0:E),w)) z
    (contDiffAt_const.prodMk contDiffAt_id)).clm_apply contDiffAt_const

theorem speed_line (v : E) {i : ι} {z : ℂ} (hz : z ∈ (j.e i).target) :
    HasDerivAt (fun t : ℝ => (F.m (t • v)).v i z) (speed F v i z) 0 := by
  have hs : DifferentiableAt ℝ (coeff F i) (0,z) :=
    (F.smooth i z hz).differentiableAt (by simp)
  have h : HasDerivAt (fun t : ℝ => (t • v,z)) (v,0) 0 := by
    simpa using! ((hasDerivAt_id' (0:ℝ)).smul_const v).prodMk (hasDerivAt_const _ z)
  have hc := hs.hasFDerivAt
  rw [← zero_smul ℝ v] at hc
  simpa only [zero_smul] using! hc.comp_hasDerivAt 0 h

def direction (v : E) : BeltramiRep j where
  v := speed F v
  smooth := fun _ _ hz => speed_smooth F v hz
  law := by
    intro i k x hi hk
    have h := (speed_line F v ((j.e i).map_source hi)).const_mul (j.jac i k x)
    have h' := (speed_line F v ((j.e k).map_source hk)).const_mul (conj (j.jac i k x))
    rw [show (fun t : ℝ => j.jac i k x * (F.m (t • v)).v i (j.e i x)) = _
      from funext fun t => (F.m (t • v)).law i k x hi hk] at h
    exact h.unique h'

def directions : E →ₗ[ℝ] baseForms j where
  toFun v := baseForm (direction F v)
  map_add' x y := by
    apply Subtype.ext
    funext i z
    change fderiv ℝ (coeff F i) (0,z) (x+y,0) =
      fderiv ℝ (coeff F i) (0,z) (x,0) + fderiv ℝ (coeff F i) (0,z) (y,0)
    rw [← map_add,Prod.mk_add_mk,add_zero]
  map_smul' c x := by
    apply Subtype.ext
    funext i z
    change fderiv ℝ (coeff F i) (0,z) (c • x,0) =
      c • fderiv ℝ (coeff F i) (0,z) (x,0)
    rw [← map_smul,Prod.smul_mk,smul_zero]

end Parametric
end Dirichlet

end ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation
end
