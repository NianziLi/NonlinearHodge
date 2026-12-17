import ComplexFiberBundle.Geometry.HodgeVariation.RelativeJointDifferential
noncomputable section
open Complex LieAlgebra
open scoped Manifold ContDiff Topology ComplexConjugate
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open NzLean.VariationNonabelianHodgeStructure.HarmonicAdjointSwap
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift.HiggsData
open ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault
open ComplexFiberBundle.Geometry.HodgeVariation.RotatedVerticalRepresentative
open ComplexFiberBundle.Geometry.HodgeVariation.FiberRotationOnHarmonicClasses
open ComplexFiberBundle.Geometry.HodgeVariation.LinearizedHodge
open ComplexFiberBundle.Geometry.Energy.VerticalHarmonic

open ComplexFiberBundle.Geometry.HodgeVariation
open ComplexFiberBundle.Geometry.HodgeVariation.JointComparison

open NonlinearHodge.PaperGeometry
open NonlinearHodge.PaperGeometry.SemisimpleEnergy
open ComplexFiberBundle.Geometry.HodgeVariation.SectionResidue
open ComplexFiberBundle.Geometry.HodgeVariation.SignedFiber
namespace ComplexFiberBundle.Geometry.HodgeVariation.RelativeJoint
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 250000

variable {X ι : Type*} [TopologicalSpace X] {j : CurveAtlas X ι}
  {L : Type*} [LieRing L] [LieAlgebra ℂ L] {J : AdjointFrames j L}
  [FiniteDimensional ℂ L] {P : HiggsData J} {D : PrincipalJet J}

universe u
variable {S : ComplexManifold.{u}} {Drel : HiggsMorphisms.Object S}
  {x : Drel.total.carrier} {M : HitchinConnection P D}


variable [T2Space X] [CompactSpace X]

/-- The mixed coefficient from the quadratic Hamiltonian, followed by
the vertical Hitchin Kähler form in a fixed-character product. -/
def levi (P : HiggsData J) (θ u v : V P) : ℝ :=
  -((2:ℂ) * omega P θ v).im - ((2:ℂ) * omega P θ (A P v)).re + g P (A P u) v

theorem levi_rotation (M : HitchinConnection P D) (θ u v : V P) :
    levi P θ (-u) (A P v) = g P ((2:ℝ) • (θ - C P θ) - u) v := by
  unfold levi
  rw [A_sq,map_neg,mul_neg,Complex.neg_re,map_neg,map_neg,LinearMap.neg_apply,g_A P M,
    map_sub,LinearMap.sub_apply,map_smul,map_sub,LinearMap.smul_apply,LinearMap.sub_apply,smul_eq_mul]
  simp only [mul_re,mul_im,Complex.re_ofNat,Complex.im_ofNat,zero_mul,add_zero,sub_zero,
    omega_re P M,omega_im P M,g_A P M]
  ring

theorem levi_criterion (M : HitchinConnection P D) (θ u : V P) :
    (∀ v, levi P θ (-u) v = 0) ↔ u = (2:ℝ) • (θ - C P θ) := by
  constructor
  · intro h
    by_contra hu
    have hp := g_pos P M (sub_ne_zero.mpr (Ne.symm hu))
    rw [← levi_rotation M,h] at hp
    exact (lt_irrefl _ hp)
  · intro hu v
    have h := levi_rotation M θ u (-A P v)
    rw [map_neg,A_sq,neg_neg,hu,sub_self,map_zero,LinearMap.zero_apply] at h
    rw [hu]
    exact h

namespace Coordinates
variable (d : Coordinates Drel x M) (l q : NativeLift Drel x)

def transport (u : V P →ₗ[ℝ] V P) :
    NativeVertical Drel x →ₗ[ℝ] NativeVertical Drel x :=
  (d.harmonic.symm.restrictScalars ℝ).toLinearMap.comp
    (u.comp (d.harmonic.restrictScalars ℝ).toLinearMap)

def native : NativeReconstruction Drel x where
  gm := l
  symplectic := q
  A := d.transport (A P)
  B := d.transport (B P)
  metric v w := g P (d.harmonic v) (d.harmonic w)

theorem native_A (v) :
    d.harmonic ((d.native l q).A v) = A P (d.harmonic v) :=
  d.harmonic.apply_symm_apply _

theorem native_B (v) :
    d.harmonic ((d.native l q).B v) = B P (d.harmonic v) :=
  d.harmonic.apply_symm_apply _

theorem dolbeault (v) : (d.native l q).B v = I • v := by
  apply d.harmonic.injective
  rw [d.native_B,map_smul,B_apply]

theorem native_metric (v w) :
    (d.native l q).metric v w = g P (d.harmonic v) (d.harmonic w) := rfl

theorem hReal (t : ℝ) (v) :
    d.harmonic (t • v) = t • d.harmonic v :=
  (d.harmonic.restrictScalars ℝ).map_smul t v

theorem quaternionic :
    IsHyperkahlerTangent Drel x (d.native l q).A (d.native l q).B
      (d.native l q).metric where
  add_left u v w := by simp only [native_metric,map_add,LinearMap.add_apply]
  smul_left t v w := by simp only [native_metric,hReal,map_smul,LinearMap.smul_apply,smul_eq_mul]
  add_right u v w := by simp only [native_metric,map_add]
  smul_right t v w := by simp only [native_metric,hReal,map_smul,smul_eq_mul]
  symmetric v w := g_symm P M _ _
  positive v hv := g_pos P M ((map_ne_zero_iff _ d.harmonic.injective).mpr hv)
  A_square v := by
    apply d.harmonic.injective
    rw [native_A,native_A,A_sq,map_neg]
  B_square v := by
    apply d.harmonic.injective
    rw [native_B,native_B,B_sq,map_neg]
  anticommute v := by
    apply d.harmonic.injective
    rw [native_B,native_A,BA,map_neg,native_A,native_B,AB]
  A_orthogonal v w := by rw [native_metric,native_A,native_A,g_A P M,native_metric]
  B_orthogonal v w := by rw [native_metric,native_B,native_B,g_B P M,native_metric]

def Orthogonal : Prop :=
  ∀ μ : S.model, ∀ v : V P, levi P (d.harmonic (verticalHiggs Drel x μ))
    (-d.harmonic (Splittings.difference q l μ)) v = 0

theorem laws_iff (hl : d.Stationary l) (hθ : d.KodairaSpencer) :
    (d.native l q).Laws ↔ d.Orthogonal l q := by
  rw [(d.native l q).laws_iff_joint (d.quaternionic l q) (d.dolbeault l q)]
  have h₁ (μ : S.model) : Splittings.difference (nativeHolPart Drel x l) l μ =
      I • (d.native l q).A (verticalHiggs Drel x μ) := by
    apply d.harmonic.injective
    erw [map_smul,d.native_A]
    exact d.dbar l hl hθ μ
  constructor
  · intro h μ
    apply (levi_criterion M _ _).mpr
    change d.harmonic (Splittings.difference (d.native l q).symplectic (d.native l q).gm μ) = _
    erw [h.2 μ,d.hReal,map_sub,d.native_A,d.native_B,AB]
  · intro h
    refine ⟨h₁,fun μ => d.harmonic.injective ?_⟩
    erw [d.hReal,map_sub,d.native_A,d.native_B,AB]
    exact (levi_criterion M _ _).mp (h μ)

/-- The connection selected by the mixed and vertical energy
coefficients exists and is unique. It gives all reciprocal pointwise
twisted Simpson identities on the original relative tangent. -/
theorem unique_lift (hl : d.Stationary l) (hθ : d.KodairaSpencer) :
    (∃! q, d.Orthogonal l q) ∧
    (∀ q, d.Orthogonal l q → (d.native l q).Laws) ∧
    ∀ l' : NativeLift Drel x, d.Stationary l' → l' = l := by
  refine ⟨?_,fun q => (d.laws_iff l q hl hθ).mpr,d.stationary_unique l hl⟩
  let r := d.native l l
  let q₀ := Splittings.translate l (-r.correction)
  have eq : Splittings.difference q₀ l = r.correction := by
    have h : l = Splittings.translate q₀ r.correction := by
      dsimp only [q₀]
      erw [← Splittings.translate_add,add_neg_cancel,Splittings.translate_zero]
    exact (congrArg (Splittings.difference q₀) h).trans (Splittings.difference_translate _ _)
  refine ⟨q₀,?_,?_⟩
  · intro μ
    apply (levi_criterion M _ _).mpr
    erw [eq]
    have h : r.correction μ = (2:ℝ) • (verticalHiggs Drel x μ -
        (d.native l l).A ((d.native l l).B (verticalHiggs Drel x μ))) :=
      HitchinTwist.two_sqrt_mul_inverse r.A r.B _
    erw [h,d.hReal,map_sub,d.native_A,d.native_B,AB]
  · intro q hq
    exact ((d.laws_iff l q hl hθ).mpr hq).recover_symplectic

end Coordinates
end ComplexFiberBundle.Geometry.HodgeVariation.RelativeJoint
end
