import NonlinearBKNMorphism.Geometry.HarmonicMetrics.HarmonicQuotientIndependence
import NonlinearBKNMorphism.Geometry.HarmonicMetrics.HarmonicInvariantSubspace
import Batteries.Tactic.OpenPrivate

noncomputable section
open Set Filter NonlinearHodge.PaperGeometry
open scoped Manifold Topology ContDiff Matrix Matrix.Norms.Frobenius ComplexOrder
open ComplexFiberBundle.Analysis.HarmonicMaps
open ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow
open ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parabolic
open NzLean.NonlinearHarmonicMetrics.ConnectedActionPreservesKahlerClass (IsKahler)
open NzLean.NonlinearHarmonicMetrics.Definition515
open NzLean.Algebra.RealFormDifferentialExtension

namespace ComplexFiberBundle.Geometry.HarmonicMetrics
open Siu Matrix
namespace JointGram

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

universe u
local instance commutantTopology {r : ℕ} : TopologicalSpace (HMat r) := gramTopology
local instance commutantModule {r : ℕ} : Module ℝ (HMat r) := gramModule
local instance commutantCModule {r : ℕ} : Module ℂ (HMat r) := gramCModule
local instance commutantCharts {r : ℕ} : ChartedSpace (HMat r) (HMat r) := gramCharts

open private rep_frame from NonlinearBKNMorphism.Geometry.HarmonicMetrics.GramLocalAlpha
open IsManifold

variable (G : ComplexManifold.{u}) [NormedSpace ℝ G.model] [IsScalarTower ℝ ℂ G.model]
    [FiniteDimensional ℂ G.model] [Group G.carrier] [LieGroup 𝓘(ℂ,G.model) ∞ G.carrier]
    [ConnectedSpace G.carrier]
    (K : Subgroup G.carrier) (X : Submodule ℝ G.model)
    [ChartedSpace X K] [LieGroup 𝓘(ℝ,X) ∞ K]
    (hsplit : Function.Bijective (fun z : X × X =>
      differential X G.model K.subtype z.1 + Complex.I • differential X G.model K.subtype z.2))
    (hi : ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,G.model) ∞ K.subtype)
    {n : ℕ} (ρ : G.carrier →* HMat n) (hu : ∀ k ∈ K, (ρ k)ᴴ = ρ (k⁻¹))
    (hρ : ContMDiff 𝓘(ℂ,G.model) 𝓘(ℂ,HMat n) ∞ (fun g => ρ g))
    (σ : G.model →L[ℂ] HMat n)
    (hσ : HasMFDerivAt 𝓘(ℂ,G.model) 𝓘(ℂ,HMat n) (fun g => ρ g) (1 : G.carrier) σ)

omit [ConnectedSpace G.carrier] [LieGroup 𝓘(ℂ,G.model) ∞ G.carrier]
    [FiniteDimensional ℂ G.model] in
include hσ in
/-- A constant matrix commutes with the differential of a commuting representation. -/
theorem commute_differential (B : HMat n) (hB : ∀ g, ρ g * B = B * ρ g) (v : G.model) :
    σ v * B = B * σ v := by
  let c := chartAt G.model (1 : G.carrier)
  let F := fun z => ρ (c.symm z)
  have hd : HasFDerivAt F (σ.restrictScalars ℝ) (c 1) := repDerivative ρ G.model σ hσ
  have e : (fun z => F z * B) = (fun z => B * F z) := funext fun _ => hB _
  have he := congrArg (fun f => fderiv ℝ f (c 1) v) e
  rw [fdMul hd.differentiableAt (differentiableAt_const _),
    fdMul (differentiableAt_const _) hd.differentiableAt,
    hd.fderiv, fderiv_const_apply, zero_apply,zero_mul,mul_zero,zero_add,add_zero] at he
  exact he

include hρ hσ in
/-- A matrix commuting with the Lie algebra commutes with the connected group. -/
theorem commute_representation (B : HMat n) (hB : ∀ v, σ v * B = B * σ v)
    (g : G.carrier) : ρ g * B = B * ρ g := by
  let _ : IsManifold 𝓘(ℝ,G.model) ∞ G.carrier := Submersion.underlyingRealManifold
  let F := fun x : G.carrier => ρ x * B * ρ x⁻¹
  have hl : IsLocallyConstant F := by
    intro T
    apply isOpen_iff_mem_nhds.mpr
    intro a ha
    let c := chartAt G.model a
    have hc : ContMDiffOn 𝓘(ℝ,G.model) 𝓘(ℝ,G.model) ∞ c.symm c.target :=
      contMDiffOn_chart_symm
    have ham : a ∈ c.source := mem_chart_source _ _
    obtain ⟨r,hr,hrc⟩ := Metric.mem_nhds_iff.mp (c.open_target.mem_nhds (c.map_source ham))
    have dz (z : G.model) (hz : z ∈ Metric.ball (c a) r) :
        HasFDerivAt (F ∘ c.symm) (0 : G.model →L[ℝ] HMat n) z := by
      have hcz := hc.contMDiffAt (c.open_target.mem_nhds (hrc hz))
      let L := fun z => ρ (c.symm z)
      let R := fun z => ρ (c.symm z)⁻¹
      have hL : DifferentiableAt ℝ L z :=
        ((repRealSmooth ρ G.model hρ _).comp z hcz).contDiffAt.differentiableAt (by simp)
      have hR : DifferentiableAt ℝ R z :=
        ((repRealInvSmooth ρ G.model hρ _).comp z hcz).contDiffAt.differentiableAt (by simp)
      have hLB : DifferentiableAt ℝ (fun z => L z * B) z := hL.mul (differentiableAt_const _)
      have hf : DifferentiableAt ℝ (F ∘ c.symm) z := hLB.mul hR
      suffices fderiv ℝ (F ∘ c.symm) z = 0 by rw [← this]; exact hf.hasFDerivAt
      ext1 v
      let W := σ (localA G c.symm z v)
      have dl : fderiv ℝ L z v = L z * W := rep_frame G ρ σ hσ hcz v
      have dr : fderiv ℝ R z v = -(W * R z) := by
        have e : (fun z => L z * R z) = (fun _ => (1 : HMat n)) := by
          ext1 w
          change ρ (c.symm w) * ρ (c.symm w)⁻¹ = 1
          rw [← map_mul,mul_inv_cancel,map_one]
        have he := congrArg (fun f => fderiv ℝ f z v) e
        rw [fdMul hL hR,dl,fderiv_const_apply,zero_apply] at he
        apply eq_neg_of_add_eq_zero_left
        have hRL : R z * L z = 1 := by
          change ρ (c.symm z)⁻¹ * ρ (c.symm z) = 1
          rw [← map_mul,inv_mul_cancel,map_one]
        simpa only [mul_add,← mul_assoc,hRL,one_mul,mul_zero] using
          congrArg (fun y => R z * y) he
      change fderiv ℝ (fun y => L y * B * R y) z v = 0
      rw [fdMul hLB hR,fdMul hL (differentiableAt_const _),fderiv_const_apply,
        zero_apply,mul_zero,zero_add,dl,dr,mul_neg,mul_assoc (L z) W B,
        show W * B = B * W from hB _,mul_assoc (L z) B, mul_assoc (L z),
        mul_assoc B,neg_add_cancel]
    have dif : DifferentiableOn ℝ (F ∘ c.symm) (Metric.ball (c a) r) :=
      fun z hz => (dz z hz).differentiableAt.differentiableWithinAt
    filter_upwards [c.open_source.mem_nhds ham,
      c.continuousAt ham (Metric.ball_mem_nhds (c a) hr)] with y hy hyy
    have ey := Metric.isOpen_ball.is_const_of_fderiv_eq_zero
      (convex_ball (c a) r).isPreconnected dif (fun z hz => (dz z hz).fderiv) hyy (Metric.mem_ball_self hr)
    simp only [Function.comp_apply,c.left_inv hy,c.left_inv ham] at ey
    change F y ∈ T
    rw [ey]
    exact ha
  have he := hl.apply_eq_of_preconnectedSpace g 1
  simp only [F,map_one, inv_one,one_mul,mul_one] at he
  simpa only [mul_assoc _ (ρ g⁻¹), ← map_mul ρ g⁻¹,inv_mul_cancel,map_one,mul_one] using
    congrArg (fun y => y * ρ g) he

include hρ hσ hu hi hsplit in
/-- For a representation unitary on a real form, its centralizer is stable under
adjoints. This permits the two factors of a product to share a Gram matrix. -/
theorem commute_adjoint (B : HMat n) (hB : ∀ g, ρ g * B = B * ρ g)
    (g : G.carrier) : ρ g * Bᴴ = Bᴴ * ρ g := by
  apply commute_representation G ρ hρ σ hσ
  intro v
  have he (x : X) : σ (differential X G.model K.subtype x) * Bᴴ =
      Bᴴ * σ (differential X G.model K.subtype x) := by
    have e := congrArg Matrix.conjTranspose
      (commute_differential G ρ σ hσ B hB (differential X G.model K.subtype x)).symm
    simpa only [conjTranspose_mul,rep_skew K ρ hu G.model σ hσ X hi,neg_mul,mul_neg,
      neg_inj] using e
  obtain ⟨⟨x,y⟩,rfl⟩ := hsplit.surjective v
  simp only [map_add,map_smul,add_mul,mul_add,smul_mul_assoc,mul_smul_comm,he]

end JointGram
end ComplexFiberBundle.Geometry.HarmonicMetrics
end
