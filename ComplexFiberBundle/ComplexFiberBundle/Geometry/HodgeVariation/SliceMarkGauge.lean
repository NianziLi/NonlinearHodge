import ComplexFiberBundle.Geometry.HodgeVariation.TangentGenus
import ComplexFiberBundle.Geometry.HodgeVariation.PullbackVelocityFormula
import ComplexFiberBundle.Geometry.Energy.JointVertical

noncomputable section
open Complex LieAlgebra Filter
open scoped ContDiff Topology ComplexConjugate
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open ComplexFiberBundle.Geometry.HodgeVariation
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault
open ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.FramedJet.Coordinates
open ComplexFiberBundle.Geometry.Energy.VerticalHarmonic
namespace ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation.Connection.Product

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {X ι : Type*} [TopologicalSpace X] {j : CurveAtlas X ι}
  {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
  {J : AdjointFrames j L} {P : HiggsData J} {D : PrincipalJet J}

/-- The coordinate and gauge terms of the infinitesimal pullback
are determined by the joint class. -/
theorem marking_gauge (C : HitchinConnection P D) (u : jointCycles P)
    (v : V P) (h : (jointGauges P).mkQ u = fiberMap P (toClass P v)) :
    ∃ (W : TangentField j) (s : ι → ℂ → L),
      ∀ i z, z ∈ (j.e i).target →
        I * fderiv ℝ (W.v i) z 1 - fderiv ℝ (W.v i) z I = u.val.1 i z ∧
        ∀ ℓ : L →ₗ[ℂ] ℂ,
          fderiv ℝ (fun y => ℓ (W.v i y • P.H.a i y)) z 1 +
            ℓ ⁅P.H.a i z,s i z⁆ - ℓ (u.val.1 i z • higgsPart P i z) =
              ℓ (u.val.2.2 i z - v.val.2 i z) := by
  obtain ⟨m,b,p,hp,he⟩ := u.property
  have hu : u = cycleOf hp := Subtype.ext he
  have hu' : readJet C (writeJet C hp) = u := (read_write C hp).trans hu.symm
  have hs : PrincipalPullback (writeJet C hp) (fixedJet P D (toCycle P v)) := by
    apply (pullback_iff_frameIso C _ _).mpr
    apply (gauge_iff_frameIso C _ _).mp
    rw [hu',read_fixedJet]
    exact (sameClass_iff P _ _).mp h
  have hf (i : ι) (z : ℂ) : fullHiggs P i z = P.H.a i z := by
    change ((2:ℂ)*I) • (higgsFactor • P.H.a i z) = _
    rw [higgsFactor,one_div,smul_inv_smul₀ (mul_ne_zero two_ne_zero Complex.I_ne_zero)]
  obtain ⟨W,s,hr⟩ := hs
  refine ⟨W,s.val,?_⟩
  intro i z hz
  obtain ⟨a,b',ha,_,hJ,hΦ⟩ := hr i z hz
  have h₁ := difference_of_bar_velocity ha hJ.1
  change I * fderiv ℝ (W.v i) z 1 - fderiv ℝ (W.v i) z I = m.v i z - 0 at h₁
  rw [hu]
  refine ⟨by rw [h₁,sub_zero]; rfl,?_⟩
  intro ℓ
  have h₂ := higgs_of_pullback_velocity hΦ ℓ
  simp only [hf,writeJet,fixedJet,zeroBase,sub_zero] at h₂
  exact h₂

variable [T2Space X] [CompactSpace X]

/-- The infinitesimal change to the fixed complex curve cancels
the infinitesimal base component of the principal pullback. -/
theorem marking_velocity_unique {g : ℕ} (hg : HasGenus X g) (h2 : 2 ≤ g)
    (W A : TangentField j)
    (h : ∀ i z, z ∈ (j.e i).target →
      I * fderiv ℝ (W.v i) z 1 - fderiv ℝ (W.v i) z I =
        fderiv ℝ (A.v i) z I - I * fderiv ℝ (A.v i) z 1) :
    ∀ i z, z ∈ (j.e i).target → A.v i z = - W.v i z := by
  let U : TangentField j := {
    v := fun i z => A.v i z + W.v i z
    smooth := fun i z hz => (A.smooth i z hz).add (W.smooth i z hz)
    law := fun i k x hi hk => by rw [mul_add,A.law i k x hi hk,W.law i k x hi hk] }
  have hu (i : ι) (z : ℂ) (hz : z ∈ (j.e i).target) : ScalarBar (U.v i) z 0 := by
    have ha := (A.smooth i z hz).differentiableAt (by simp)
    have hw := (W.smooth i z hz).differentiableAt (by simp)
    refine ⟨_,ha.hasFDerivAt.add hw.hasFDerivAt,?_⟩
    simp only [add_apply,mul_zero,sub_zero]
    linear_combination - h i z hz
  intro i z hz
  exact eq_neg_of_add_eq_zero_left (SmoothKernel.tangent_zero j hg h2 U hu i z hz)

end ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation.Connection.Product
end
