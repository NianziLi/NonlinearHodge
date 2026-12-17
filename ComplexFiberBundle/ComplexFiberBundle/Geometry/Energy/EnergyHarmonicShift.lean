import ComplexFiberBundle.Geometry.Energy.HorizontalMixedDerivative
import ComplexFiberBundle.Geometry.Energy.VerticalHarmonicMetric
import ComplexFiberBundle.Geometry.ComplexBundles.ProductLeviForm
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
variable {X ι : Type*} [TopologicalSpace X] {j : CurveAtlas X ι}
  {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]


open BeltramiEnergy Set Dirichlet Dirichlet.Reduction
open Dirichlet.Reduction.Harmonic Dirichlet.Parametric MetricJet

namespace Connection
open HiggsJets HiggsJets.QuadraticInvariant HiggsJets.QuadraticIntegral
open Horizontal
variable [T2Space X] [CompactSpace X]
  {G Y : Type*} [TopologicalSpace G] [Group G] [IsTopologicalGroup G] [TopologicalSpace Y]
  {n : ℕ} {g₀ : GroupFrame G L n} {Q : Principal g₀ j Y}


open ComplexFiberBundle.Geometry.HodgeVariation.HiggsHamiltonianDescent
open ComplexFiberBundle.Geometry.Energy.VerticalHarmonic
open Mixed
open ComplexFiberBundle.Geometry.HodgeVariation.JointComparison
variable {P : HiggsData Q.adjoint} {D : PrincipalJet Q.adjoint}

omit [FiniteDimensional ℂ L] [T2Space X] [CompactSpace X] in
theorem theta_eq (ξ : RealTangent j) :
    thetaClass (centralPair Q P) ξ = thetaAt P ξ := by
  induction ξ using Quot.inductionOn with
  | h m => rfl

theorem theta_unique (ξ : RealTangent j) (h : HasHarmonicTheta P ξ) :
    ∃! a : V P, toClass P a = thetaClass (centralPair Q P) ξ := by
  obtain ⟨a,ha⟩ := h
  have he : toClass P a = thetaClass (centralPair Q P) ξ := by
    rw [theta_eq]
    refine (toClass_eq P a).trans ?_
    change (verticalEquiv P).symm (project a) = _
    rw [ha]
    exact (verticalEquiv P).symm_apply_apply _
  exact ⟨a,he,fun b hb => toClass_injective P (hb.trans he.symm)⟩

def theta (P : HiggsData Q.adjoint) (ξ : RealTangent j) (h : HasHarmonicTheta P ξ) :
    V P := (theta_unique ξ h).exists.choose

theorem theta_spec (ξ : RealTangent j) (h : HasHarmonicTheta P ξ) :
    toClass P (theta P ξ h) = thetaClass (centralPair Q P) ξ :=
  (theta_unique ξ h).exists.choose_spec

theorem mixed_harmonic (ξ : RealTangent j) (h : HasHarmonicTheta P ξ) (v : V P) :
    mixedDifferential ξ (centralPair Q P) (toClass P v) =
      (2:ℂ) * omega P (theta P ξ h) v := by
  change (2:ℂ) * omegaB (centralPair Q P) (thetaClass (centralPair Q P) ξ) (toClass P v) = _
  rw [← theta_spec ξ h,omegaB_omega]

theorem mixed_metric (c : HitchinConnection P D)
    (ξ : RealTangent j) (h : HasHarmonicTheta P ξ) (v : V P) :
    mixedDifferential ξ (centralPair Q P) (toClass P v) =
      (2:ℂ) * (-(g P (C P (theta P ξ h)) v : ℂ) - I * (g P (A P (theta P ξ h)) v : ℂ)) := by
  rw [mixed_harmonic ξ h,omega_eq P c]

end Connection

end ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation
end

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
variable {X ι : Type*} [TopologicalSpace X] {j : CurveAtlas X ι}
  {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]


open BeltramiEnergy Set Dirichlet Dirichlet.Reduction
open Dirichlet.Reduction.Harmonic Dirichlet.Parametric MetricJet

namespace Connection
open HiggsJets HiggsJets.QuadraticInvariant HiggsJets.QuadraticIntegral
open Horizontal
variable [T2Space X] [CompactSpace X]
  {G Y : Type*} [TopologicalSpace G] [Group G] [IsTopologicalGroup G] [TopologicalSpace Y]
  {n : ℕ} {g₀ : GroupFrame G L n} {Q : Principal g₀ j Y}


open ComplexFiberBundle.Geometry.HodgeVariation.HiggsHamiltonianDescent
open ComplexFiberBundle.Geometry.Energy.VerticalHarmonic
open Mixed
open ComplexFiberBundle.Geometry.HodgeVariation.JointComparison
variable {P : HiggsData Q.adjoint} {D : PrincipalJet Q.adjoint}

section Base
variable {J : AdjointFrames j L}

omit [FiniteDimensional ℂ L] [T2Space X] [CompactSpace X] in
private theorem theta_sum (F : HiggsField J) (m n r : BeltramiRep j)
    (hr : baseForm m + baseForm n = baseForm r) :
    thetaCycle F r = thetaCycle F m + thetaCycle F n := by
  apply Subtype.ext
  apply Prod.ext
  · funext i z
    change higgsFactor • (r.v i z • F.a i z) = _
    rw [show r.v i z = m.v i z + n.v i z from congrArg (fun w : baseForms j => w.val i z) hr.symm]
    exact (congrArg (higgsFactor • ·) (add_smul (m.v i z) (n.v i z) (F.a i z))).trans
      (smul_add _ _ _)
  · exact (zero_add _).symm

omit [FiniteDimensional ℂ L] [T2Space X] [CompactSpace X] in
private theorem theta_smul (F : HiggsField J) (c : ℂ) (m : BeltramiRep j) :
    thetaCycle F (scaleBeltrami c m) = c • thetaCycle F m := by
  apply Subtype.ext
  apply Prod.ext
  · funext i z
    change higgsFactor • ((c * m.v i z) • F.a i z) = c • (higgsFactor • (m.v i z • F.a i z))
    rw [mul_smul,smul_comm higgsFactor c]
  · exact (smul_zero c).symm

theorem theta_proj (ξ : RealTangent j) (h : HasHarmonicTheta P ξ) :
    toClass P (theta P ξ h) = thetaAt P ξ := (theta_spec _ h).trans (theta_eq _)

def thetaOperator (P : HiggsData Q.adjoint) (H : ∀ ξ, HasHarmonicTheta P ξ) :
    BaseTangent j →ₗ[ℂ] V P where
  toFun v := theta P ((baseEquiv j).symm v) (H _)
  map_add' u v := by
    obtain ⟨m,rfl⟩ : ∃ m : BeltramiRep j, u = (baseChanges j).mkQ (baseForm m) := by
      obtain ⟨a,rfl⟩ := (baseEquiv j).surjective u
      exact Quot.inductionOn a fun b => ⟨b,rfl⟩
    obtain ⟨n,rfl⟩ : ∃ m : BeltramiRep j, v = (baseChanges j).mkQ (baseForm m) := by
      obtain ⟨a,rfl⟩ := (baseEquiv j).surjective v
      exact Quot.inductionOn a fun b => ⟨b,rfl⟩
    apply toClass_injective P
    obtain ⟨r,hr⟩ : ∃ r : BeltramiRep j, (baseForm m + baseForm n).val = r.v :=
      (baseForm m + baseForm n).property
    have h : baseForm m + baseForm n = baseForm r := Subtype.ext hr
    rw [map_add (toClass P),theta_proj,theta_proj,theta_proj,← map_add (baseChanges j).mkQ,h]
    change thetaAt P ((baseEquiv j).symm (baseEquiv j (classOf r))) =
      thetaAt P ((baseEquiv j).symm (baseEquiv j (classOf m))) +
      thetaAt P ((baseEquiv j).symm (baseEquiv j (classOf n)))
    simp only [Equiv.symm_apply_apply,thetaAt_class,theta_sum P.H m n r h,map_add]
  map_smul' c u := by
    obtain ⟨m,rfl⟩ : ∃ m : BeltramiRep j, u = (baseChanges j).mkQ (baseForm m) := by
      obtain ⟨a,rfl⟩ := (baseEquiv j).surjective u
      exact Quot.inductionOn a fun b => ⟨b,rfl⟩
    apply toClass_injective P
    rw [map_smul (toClass P),theta_proj,theta_proj,← map_smul (baseChanges j).mkQ]
    change thetaAt P ((baseEquiv j).symm (baseEquiv j (classOf (scaleBeltrami c m)))) =
      c • thetaAt P ((baseEquiv j).symm (baseEquiv j (classOf m)))
    simp only [Equiv.symm_apply_apply,thetaAt_class,theta_smul,map_smul]

theorem thetaOperator_eq (H : ∀ ξ, HasHarmonicTheta P ξ) (μ : BaseTangent j) :
    toClass P (thetaOperator P H μ) = thetaAt P ((baseEquiv j).symm μ) :=
  (theta_spec _ (H _)).trans (theta_eq _)

end Base

end Connection

end ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation
end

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
variable {X ι : Type*} [TopologicalSpace X] {j : CurveAtlas X ι}
  {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]


open BeltramiEnergy Set Dirichlet Dirichlet.Reduction
open Dirichlet.Reduction.Harmonic Dirichlet.Parametric MetricJet

namespace Connection
open HiggsJets HiggsJets.QuadraticInvariant HiggsJets.QuadraticIntegral
open Horizontal
variable [T2Space X] [CompactSpace X]
  {G Y : Type*} [TopologicalSpace G] [Group G] [IsTopologicalGroup G] [TopologicalSpace Y]
  {n : ℕ} {g₀ : GroupFrame G L n} {Q : Principal g₀ j Y}


open ComplexFiberBundle.Geometry.HodgeVariation.HiggsHamiltonianDescent
open ComplexFiberBundle.Geometry.Energy.VerticalHarmonic
open Mixed
open ComplexFiberBundle.Geometry.HodgeVariation.JointComparison
variable {P : HiggsData Q.adjoint} {D : PrincipalJet Q.adjoint}

/-- For F = (dE(ℓμ) − i dE(ℓiμ))/2 the mixed real Levi form on v is
−Im dF(v) − Re dF(Av). Its identification with the actual exterior
derivative in arbitrary product charts follows below. -/
def mixedLevi (P : HiggsData Q.adjoint) (μ : BaseTangent j) (v : V P) : ℝ :=
  let d := mixedDifferential ((baseEquiv j).symm μ) (centralPair Q P)
  (-(d (toClass P v)).im - (d (toClass P (A P v))).re)

def omegaA (P : HiggsData Q.adjoint) (u v : V P) : ℝ :=
  g P (A P u) v

/-- Insert a vertical vector in the second slot of i∂∂̄E, using the
fiber potential from L2784 on two vertical vectors. -/
def againstVertical (P : HiggsData Q.adjoint)
    (x : BaseTangent j × V P) (v : V P) : ℝ :=
  mixedLevi P x.1 v + omegaA P x.2 v

def shift (P : HiggsData Q.adjoint) (H : ∀ ξ, HasHarmonicTheta P ξ) :
    BaseTangent j →ₗ[ℝ] V P :=
  (2:ℝ) • ((LinearMap.id - C P).comp ((thetaOperator P H).restrictScalars ℝ))

theorem shift_apply (H : ∀ ξ, HasHarmonicTheta P ξ) (μ : BaseTangent j) :
    shift P H μ = (2:ℝ) • (thetaOperator P H μ - C P (thetaOperator P H μ)) := rfl

theorem shift_complex (H : ∀ ξ, HasHarmonicTheta P ξ) (μ : BaseTangent j) :
    shift P H (I • μ) = A P (shift P H μ) := by
  rw [shift_apply,shift_apply,map_smul,← B_apply,CB,map_smul,map_sub,AC]
  abel_nf

theorem mixedLevi_eq (c : HitchinConnection P D) (H : ∀ ξ, HasHarmonicTheta P ξ)
    (μ : BaseTangent j) (v : V P) :
    mixedLevi P μ (A P v) = g P (shift P H μ) v := by
  unfold mixedLevi
  dsimp only
  rw [mixed_harmonic _ (H _),mixed_harmonic _ (H _),A_sq,map_neg,mul_neg,Complex.neg_re,
    shift_apply,map_smul,map_sub,LinearMap.smul_apply,LinearMap.sub_apply,smul_eq_mul]
  simp only [mul_re,mul_im,Complex.re_ofNat,Complex.im_ofNat,zero_mul,add_zero,sub_zero,
    omega_re P c,omega_im P c,g_A P c]
  change -(2 * -g P (thetaOperator P H μ) v) - -(2 * -g P (C P (thetaOperator P H μ)) v) = _
  ring

theorem lift_unique (c : HitchinConnection P D) (H : ∀ ξ, HasHarmonicTheta P ξ)
    (μ : BaseTangent j) (u : V P) :
    (∀ v, againstVertical P (μ,-u) v = 0) ↔ u = shift P H μ := by
  have e (v : V P) :
      againstVertical P (μ,-u) (A P v) = g P (shift P H μ - u) v := by
    simp only [againstVertical,mixedLevi_eq c H,omegaA,map_neg,LinearMap.neg_apply,
      g_A P c,map_sub,LinearMap.sub_apply]
    abel
  constructor
  · intro h
    by_contra hu
    have hp := g_pos P c (sub_ne_zero.mpr (Ne.symm hu))
    rw [← e,h] at hp
    exact (lt_irrefl _ hp)
  · intro hu v
    have h := e (-A P v)
    rw [map_neg,A_sq,neg_neg,hu,sub_self,map_zero,LinearMap.zero_apply] at h
    rw [hu]
    exact h

end Connection

end ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation
end
