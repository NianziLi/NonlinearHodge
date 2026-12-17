import ComplexFiberBundle.Geometry.Energy.GaugeHitchinLinearization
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

open BeltramiEnergy Set Dirichlet Dirichlet.Reduction
open Dirichlet.Reduction.Harmonic Dirichlet.Parametric MetricJet

namespace GaugeEnergy
open HiggsJets HiggsJets.QuadraticInvariant HiggsJets.QuadraticIntegral
open Horizontal
variable {G Y : Type*} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
  [TopologicalSpace Y] {n : ℕ} {g : GroupFrame G L n} {Q : Principal g j Y}
  {P : HiggsData Q.adjoint} {D : PrincipalJet Q.adjoint}

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A germ of actual connections and Higgs fields over varying
conformal structures, in the fixed principal bundle. -/
structure FamilyOfPairs (P : HiggsData Q.adjoint) (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] where
  F : Parametric.Family E j
  fields : Fields P F
  c : E → Bar Q.adjoint
  center : c 0 = 0
  smooth : ∀ i z, z ∈ (j.e i).target → ∀ l : L →ₗ[ℂ] ℂ,
    ContDiffAt ℝ ∞ (fun p : E × ℂ => l ((c p.1).val i p.2)) (0,z)

variable (W : FamilyOfPairs P E)

def config (x : E) : Config Q := by
  classical
  exact if h : small (beltrami W.F x) then
    ⟨beltrami W.F x,h,W.c x,W.fields.a x⟩ else centralConfig P

def projection (x : E) := point P (config W x)

omit [FiniteDimensional ℂ L] in
theorem config_small {x : E} (h : small (beltrami W.F x)) :
    config W x = ⟨beltrami W.F x,h,W.c x,W.fields.a x⟩ := by
  classical
  exact dite_eq_left h

omit [FiniteDimensional ℂ L] in
theorem config_around [CompactSpace X] :
    ∀ᶠ x in 𝓝 (0:E), (config W x).b = beltrami W.F x ∧
      (config W x).c = W.c x ∧ (config W x).a = W.fields.a x := by
  filter_upwards [Parametric.uniform_small W.F] with x hx
  rw [config_small W (beltrami_small W.F hx)]
  exact ⟨rfl,rfl,rfl⟩

theorem projection_zero :
    projection W 0 = point P (centralConfig P) := by
  unfold projection
  rw [config_small W (beltrami_small W.F (center_small W.F)),W.center,W.fields.center]
  let u : FiniteGauge Q := {
    e := Homeomorph.refl _
    base_eq := fun _ => rfl
    equivariant := fun _ _ => rfl
    smooth := by
      intro i x hx
      have he : gaugeChart Q (Homeomorph.refl _) i x =ᶠ[𝓝 (j.e i x)] (fun _ => g.c 1) := by
        filter_upwards [(j.e i).open_target.mem_nhds ((j.e i).map_source hx)] with z hz
        simp only [gaugeChart,gaugeFactor,Homeomorph.refl_apply,id_eq,Q.normal i x hx,
          Q.normal i _ ((j.e i).map_target hz),inv_one,mul_one]
      exact contDiffAt_const.congr_of_eventuallyEq he }
  have h (i : ι) (x : X) (hx : x ∈ (j.e i).source) : gaugeFactor Q u.e i x = 1 :=
    Q.normal i x hx
  apply Quot.sound
  refine ⟨u,?_,?_⟩
  · intro i x hx v
    rw [h i x hx,inv_one,g.Ad_one,g.Ad_one]
  · intro i x hx
    refine ⟨?_,?_,?_⟩
    · simp [beltrami,scaleBeltrami,W.F.center i _ ((j.e i).map_source hx),centralConfig,zeroBase]
    · rw [h i x hx,inv_one,g.Ad_one]; rfl
    · rw [h i x hx,inv_one,g.Ad_one]
      have he : (fun z => g.B.equivFun.symm (gaugeChart Q u.e i x z)) =ᶠ[𝓝 (j.e i x)]
          (fun _ => g.B.equivFun.symm (g.c 1)) := by
        filter_upwards [(j.e i).open_target.mem_nhds ((j.e i).map_source hx)] with z hz
        simp only [gaugeChart,h i x hx,h i _ ((j.e i).map_target hz),inv_one,mul_one]
      simp only [centralConfig,Submodule.coe_zero,Pi.zero_apply,sub_self]
      intro l
      rw [map_zero]
      have hd : DifferentiableAt ℂ (fun _ : ℂ => l (g.B.equivFun.symm (g.c 1))) (j.e i x) :=
        differentiableAt_const _
      exact ScalarBar.ofHol (hd.congr_of_eventuallyEq (he.mono fun _ hy => congrArg l hy))

end GaugeEnergy

end ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation
end
