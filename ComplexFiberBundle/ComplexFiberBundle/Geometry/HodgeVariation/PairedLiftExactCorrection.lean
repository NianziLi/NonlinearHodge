import ComplexFiberBundle.Geometry.GaugeTheory.IsomonodromicGaugePrimitive
import ComplexFiberBundle.Geometry.HodgeVariation.HiggsHamiltonianDescent

/-!
Li–Sheng, Proposition 6.25, equations immediately after CTW25 Lemma 5.12.
Compute the exact correction using the *two* Hermitian primitives.
The class in the result lives in the vertical Dolbeault quotient
identified with the harmonic model in RotatedVerticalRepresentative.
-/
noncomputable section
open Complex LieAlgebra Filter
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
open ComplexFiberBundle.Geometry.HodgeVariation.MarkedHolonomyTangent
open ComplexFiberBundle.Geometry.HodgeVariation.ParallelConnectionVariation
open ComplexFiberBundle.Geometry.HodgeVariation.SemiharmonicLiftFlatClass
open ComplexFiberBundle.Geometry.HodgeVariation.SemiharmonicLiftFlatClass.ReducedSurface
open ComplexFiberBundle.Geometry.HodgeVariation.ChernFrameTransfer
open ComplexFiberBundle.Geometry.HodgeVariation.ChernFrameTransfer.MovingReduction

namespace ComplexFiberBundle.Geometry.HodgeVariation.LinearizedHodge
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 250000

variable {X ι : Type*} [TopologicalSpace X] {j : CurveAtlas X ι}
  {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
  {J : AdjointFrames j L} {P : HiggsData J} {D₀ : PrincipalJet J}


open ComplexFiberBundle.Geometry.HodgeVariation.HiggsHamiltonianDescent
  (thetaCycle thetaChange)

abbrev VerticalDeformation (P : HiggsData J) :=
  NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential.Tangent P.H

/-- Θ in the holomorphic adjoint frames, on the actual Beltrami quotient. -/
def thetaAt (P : HiggsData J) (ξ : RealTangent j) : VerticalDeformation P :=
  Quot.lift (fun μ : BeltramiRep j => (gauges P.H).mkQ (thetaCycle P.H μ))
    (fun _ _ h => thetaChange P.H h) ξ

theorem thetaAt_class (P : HiggsData J) (μ : BeltramiRep j) :
    thetaAt P (classOf μ) = (gauges P.H).mkQ (thetaCycle P.H μ) := rfl

/-- The vertical complex structure from the Dolbeault model. -/
def verticalB (P : HiggsData J) : Module.End ℝ (VerticalDeformation P) :=
  I • (LinearMap.id : Module.End ℝ (VerticalDeformation P))

theorem verticalB_square (P : HiggsData J) (x : VerticalDeformation P) :
    verticalB P (verticalB P x) = -x := by
  change I • (I • x) = -x
  rw [smul_smul,I_mul_I,neg_one_smul]

private theorem i_factor : I * higgsFactor = (2:ℂ)⁻¹ := by
  rw [higgsFactor,← mul_div_assoc,mul_one,← one_div]
  apply (div_eq_div_iff (mul_ne_zero (by norm_num) I_ne_zero) (by norm_num)).mpr
  ring

omit [FiniteDimensional ℂ L] in
private theorem factor_apply (x : L) :
    higgsFactor • x = -((2:ℂ)⁻¹ • (I • x)) := by
  rw [smul_smul,← i_factor,mul_comm _ I,← mul_assoc,I_mul_I,neg_one_mul,neg_smul,neg_neg]

omit [FiniteDimensional ℂ L] in
private theorem bar_coeff (a b m : L) :
    higgsFactor • (-a + m) - I • (higgsFactor • (-b + I • m)) =
      (2:ℂ)⁻¹ • (I • a + b) - I • m := by
  have hh : (2:ℂ)⁻¹ • (I • m) + (2:ℂ)⁻¹ • (I • m) = I • m := by
    rw [← two_smul ℂ,smul_smul,mul_inv_cancel₀ (two_ne_zero : (2:ℂ) ≠ 0),one_smul]
  rw [smul_smul,i_factor,factor_apply]
  simp only [smul_neg,smul_add]
  calc
    _ = (2:ℂ)⁻¹ • (I • a) + (2:ℂ)⁻¹ • b -
      ((2:ℂ)⁻¹ • (I • m) + (2:ℂ)⁻¹ • (I • m)) := by abel
    _ = _ := by rw [hh]

omit [FiniteDimensional ℂ L] in
private theorem hol_coeff (a b : L) :
    higgsFactor • a - I • (higgsFactor • b) =
      (2:ℂ)⁻¹ • ((-I) • a - b) := by
  rw [smul_smul,i_factor,factor_apply,neg_smul,smul_sub,smul_neg]

theorem theta_half (P : HiggsData J) (μ : BeltramiRep j) (i : ι) (z : ℂ) :
    I • (thetaCycle P.H μ).val.1 i z = (2:ℂ)⁻¹ • (μ.v i z • P.H.a i z) := by
  change I • (higgsFactor • (μ.v i z • P.H.a i z)) = _
  rw [smul_smul,i_factor]

def rotationCoefficients (P : HiggsData J) (β₁ β₂ : Bar J) (ψ₁ ψ₂ : Hol J) :=
  (fun i z => (2:ℂ)⁻¹ • (I • P.dag i z (ψ₁.val i z) + P.dag i z (ψ₂.val i z)),
   fun i z => (2:ℂ)⁻¹ • ((-I) • P.dag i z (β₁.val i z) - P.dag i z (β₂.val i z)))

/-- Both equations of D″(ζ₁ − iζ₂) = r − (Φμ/2,0). -/
def ExactCorrection (P : HiggsData J) (μ : BeltramiRep j) (r : cycles P.H)
    (u : Sec J) : Prop :=
  ∀ i z, z ∈ (j.e i).target →
    DbarAt (u.val i) z (r.val.1 i z - (2:ℂ)⁻¹ • (μ.v i z • P.H.a i z)) ∧
    ⁅higgsPart P i z,u.val i z⁆ = r.val.2 i z

theorem correction_formula (P : HiggsData J) (μ : BeltramiRep j)
    (β₁ β₂ : Bar J) (ψ₁ ψ₂ : Hol J)
    (h₁ : Semiharmonic P μ β₁ ψ₁)
    (h₂ : Semiharmonic P (scaleBeltrami I μ) β₂ ψ₂)
    (ζ₁ ζ₂ : Sec J) (g₁ : HiggsPrimitive (representative h₁) ζ₁)
    (g₂ : HiggsPrimitive (representative h₂) ζ₂)
    (r : cycles P.H) (hr : r.val = rotationCoefficients P β₁ β₂ ψ₁ ψ₂) :
    ExactCorrection P μ r (ζ₁ - I • ζ₂) := by
  intro i z hz
  obtain ⟨d₁,q₁⟩ := g₁ i z hz
  obtain ⟨d₂,q₂⟩ := g₂ i z hz
  let m := beltramiHiggs P μ i z
  have hμ : beltramiHiggs P (scaleBeltrami I μ) i z = I • m := by
    exact mul_smul I (μ.v i z) (higgsPart P i z)
  have hm : I • m = (2:ℂ)⁻¹ • (μ.v i z • P.H.a i z) := by
    unfold m beltramiHiggs higgsPart
    rw [smul_comm (μ.v i z),smul_smul,i_factor]
  rw [curvePart_representative,hμ] at d₂
  rw [curvePart_representative] at d₁
  have h := barMinus d₁ (DbarAt.scale d₂ I)
  rw [bar_coeff,hm] at h
  rw [hr]
  refine ⟨h,?_⟩
  change ⁅higgsPart P i z,ζ₁.val i z - I • ζ₂.val i z⁆ = _
  rw [lie_sub,lie_smul,q₁,q₂,hol_coeff]
  rfl

/-- Passage to the quotient uses the same smooth section in both slots.
The equality in the holomorphic slot holds also off the chart by zero
extension of the coefficients. -/
theorem correction_class (P : HiggsData J) (μ : BeltramiRep j)
    (r : cycles P.H) (u : Sec J) (h : ExactCorrection P μ r u) :
    (gauges P.H).mkQ r = verticalB P (thetaAt P (classOf μ)) := by
  rw [thetaAt_class]
  change _ = I • (gauges P.H).mkQ (thetaCycle P.H μ)
  rw [← map_smul,← sub_eq_zero,← map_sub,← LinearMap.mem_ker,Submodule.ker_mkQ]
  refine ⟨u.val,u.property,?_,?_⟩
  · intro i z hz
    change DbarAt _ _ (r.val.1 i z - I • (thetaCycle P.H μ).val.1 i z)
    rw [theta_half]
    exact (h i z hz).1
  · intro i z
    change r.val.2 i z - I • (0:L) = _
    rw [smul_zero,sub_zero]
    by_cases hz : z ∈ (j.e i).target
    · rw [← (h i z hz).2,higgsPart,smul_lie]
    · rw [r.property.2.1.1 i z hz,u.property.1 i z hz,lie_zero,smul_zero]

variable {p : X} {κ : Type*} {A : ParallelCover X p κ}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V] [FiniteDimensional ℝ V]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [ChartedSpace V G] [LieGroup 𝓘(ℂ,V) ∞ G]
  {D : Transport X G} {K : CompactForm V G}
  {C : HitchinConnection P D₀} (B : Frames V A D (ofHitchin C))
  {R : ReducedSurface V A D K}


open ComplexFiberBundle.Geometry.HodgeVariation

/-- Li–Sheng, proof of Proposition 6.25. The Beltrami components μ
and iμ are specified on the holomorphic side. The marked tangents
are allowed to be arbitrary lifts with these representatives. The
output also identifies the class with the rotation of the harmonic
vertical average in the actual harmonic model. -/
theorem pairedLiftExactCorrection [T2Space X] [CompactSpace X] [ConnectedSpace X]
    (μ : BeltramiRep j) (β₁ β₂ : Bar J) (ψ₁ ψ₂ : Hol J)
    (h₁ : Semiharmonic P μ β₁ ψ₁)
    (h₂ : Semiharmonic P (scaleBeltrami I μ) β₂ ψ₂)
    (ν₁ ν₂ : TeichTangent R.surface)
    (hx₁ : IsomonodromicLift B ν₁ (tangentClass C (representative h₁)))
    (hx₂ : IsomonodromicLift B ν₂ (tangentClass C (representative h₂))) :
    let t := (2:ℝ)⁻¹
    let U := t • (tangentClass C (representative h₁) +
      tangentClass C (totalComplex P (representative h₂)))
    ∃ (ζ₁ ζ₂ : Sec J) (r : cycles P.H),
      Hermitian P ζ₁ ∧ Hermitian P ζ₂ ∧
      HiggsPrimitive (representative h₁) ζ₁ ∧ HiggsPrimitive (representative h₂) ζ₂ ∧
      r.val = rotationCoefficients P β₁ β₂ ψ₁ ψ₂ ∧
      ExactCorrection P μ r (ζ₁ - I • ζ₂) ∧
      (gauges P.H).mkQ r = verticalB P (thetaAt P (classOf μ)) ∧
      U ∈ (tangentProjection C).ker ∧
      ∃ a : FiberRotationOnHarmonicClasses.HarmonicPair (reductionAtlas P) P.H,
        includeFiber C ((verticalEquiv P).symm (ofPair a).val) = inFrames C U ∧
        (rotate a).val = r.val ∧
        (verticalEquiv P).symm (JA (ofPair a)).val = verticalB P (thetaAt P (classOf μ)) := by
  obtain ⟨ζ₁,hζ₁,g₁⟩ := isomonodromicGaugePrimitive B ν₁ _ (representative h₁) hx₁ rfl
  obtain ⟨ζ₂,hζ₂,g₂⟩ := isomonodromicGaugePrimitive B ν₂ _ (representative h₂) hx₂ rfl
  obtain ⟨_,_,_,hk,_,_,a,_,_,ha,_,⟨r,hr,he⟩,_,_,hf⟩ :=
    rotatedVerticalLift P C μ β₁ β₂ ψ₁ ψ₂ h₁ h₂
  have er : r.val = rotationCoefficients P β₁ β₂ ψ₁ ψ₂ := by
    rw [hr,hf]
    simp only [rotationCoefficients,Complex.ofReal_inv,Complex.ofReal_ofNat]
  have hd := correction_formula P μ β₁ β₂ ψ₁ ψ₂ h₁ h₂ ζ₁ ζ₂ g₁ g₂ r er
  have eq := correction_class P μ r _ hd
  exact ⟨ζ₁,ζ₂,r,hζ₁,hζ₂,g₁,g₂,er,hd,eq,hk,a,ha,hr.symm,he.trans eq⟩

end ComplexFiberBundle.Geometry.HodgeVariation.LinearizedHodge
end
