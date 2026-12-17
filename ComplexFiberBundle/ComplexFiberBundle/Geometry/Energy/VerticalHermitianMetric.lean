import ComplexFiberBundle.Geometry.Energy.VerticalHarmonicSpace
import ComplexFiberBundle.Geometry.Energy.MarkedHitchinFirstVariation
import ComplexFiberBundle.Geometry.HodgeVariation.HiggsHamiltonianDescent

noncomputable section

open Complex LieAlgebra MeasureTheory Filter
open scoped ContDiff Topology ComplexConjugate
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open NzLean.VariationNonabelianHodgeStructure.HarmonicAdjointSwap
open ComplexFiberBundle.Geometry.HodgeVariation
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift.HiggsData
open ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault
open ComplexFiberBundle.Geometry.HodgeVariation.RotatedVerticalRepresentative
open ComplexFiberBundle.Geometry.HodgeVariation.FiberRotationOnHarmonicClasses
open ComplexFiberBundle.Geometry.HodgeVariation.LinearizedHodge
open ComplexFiberBundle.Geometry.HodgeVariation.JointComparison

namespace ComplexFiberBundle.Geometry.Energy.VerticalHarmonic
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {X ι : Type*} [TopologicalSpace X] {j : CurveAtlas X ι}
  {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
  {J : AdjointFrames j L} (P : HiggsData J)

open ComplexFiberBundle.Geometry.HodgeVariation.HiggsHamiltonianDescent
open HitchinFirstVariation HiggsJets HiggsJets.QuadraticInvariant

/-- Both Hermitian products use the same sign in coordinates, since
the order of dz and dż is opposite in the two wedge integrals. -/
def coefficient (u v : V P) (i : ι) (z : ℂ) : ℂ :=
  killingForm ℂ L (u.val.1 i z) (P.dag i z (v.val.1 i z)) +
  killingForm ℂ L (u.val.2 i z) (P.dag i z (v.val.2 i z))

def partition (j : CurveAtlas X ι) [T2Space X] [CompactSpace X] :=
  Classical.choice (partition_exists j)

variable [T2Space X] [CompactSpace X]

def herm (u v : V P) : ℂ :=
  2 * atlasIntegral (partition j).atlas (coefficient P u v)

def omega : V P →ₗ[ℂ] V P →ₗ[ℂ] ℂ :=
  let w := verticalOmega P.H (partition j).atlas
  LinearMap.mk₂ ℂ (fun u v => w (toClass P u) (toClass P v))
    (fun _ _ _ => by simp only [map_add,LinearMap.add_apply])
    (fun _ _ _ => by simp only [map_smul,LinearMap.smul_apply])
    (fun _ _ _ => by simp only [map_add])
    (fun _ _ _ => by simp only [map_smul])

theorem omega_cycle {α : Type*} (U : AtlasPartition j α) (u v : V P) :
    omega P u v = cycleOmega P.H U (toCycle P u) (toCycle P v) :=
  verticalOmega_formula P.H (partition j).atlas U (toCycle P u) (toCycle P v)

theorem omega_skew (u v : V P) : omega P u v = -omega P v u := by
  have e (w : V P) : omega P w w = 0 := by
    rw [omega_cycle P (partition j).atlas,cycleOmega_alternating]
  have h := e (u+v)
  simp only [map_add,LinearMap.add_apply,e,zero_add,add_zero] at h
  rw [add_comm] at h
  exact eq_neg_of_add_eq_zero_left h

private theorem herm_integral {α : Type*} (U : AtlasPartition j α) (u v : V P) :
    2 * atlasIntegral U (coefficient P u v) = -omega P u (C P v) := by
  rw [omega_cycle P U]
  have e : wedgeDensity P.H (toCycle P u) (toCycle P (C P v)) = -coefficient P u v := by
    funext i z
    change killingForm ℂ L ((C P v).val.2 i z) (u.val.1 i z) -
      killingForm ℂ L (u.val.2 i z) ((C P v).val.1 i z) = -coefficient P u v i z
    rw [(C_apply P v i z).2,(C_apply P v i z).1,map_neg,LinearMap.neg_apply,
      killingSwap _ (u.val.1 i z),coefficient]
    ring
  change _ = -(I * ((-2 * I) * atlasIntegral U
    (wedgeDensity P.H (toCycle P u) (toCycle P (C P v)))))
  rw [e]
  have en : atlasIntegral U (-coefficient P u v) = -atlasIntegral U (coefficient P u v) := by
    simp only [atlasIntegral,Pi.neg_apply,mul_neg,integral_neg,tsum_neg]
  rw [en]
  ring_nf
  simp

theorem herm_omega (u v : V P) : herm P u v = -omega P u (C P v) :=
  herm_integral P (partition j).atlas u v

/-- The real part of the integrated pair of Hermitian products. -/
def g : V P →ₗ[ℝ] V P →ₗ[ℝ] ℝ := by
  refine LinearMap.mk₂ ℝ (fun u v => (herm P u v).re) ?_ ?_ ?_ ?_
  · intro u v w
    simp only [herm_omega,map_add,LinearMap.add_apply,Complex.neg_re,Complex.add_re]
    ring
  · intro r u w
    change (herm P ((r:ℂ) • u) w).re = r * _
    simp only [herm_omega,map_smul,LinearMap.smul_apply,smul_eq_mul,
      Complex.neg_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,mul_neg]
  · intro u v w
    simp only [herm_omega,map_add,Complex.neg_re,Complex.add_re]
    ring
  · intro r u w
    rw [herm_omega,herm_omega,map_smul]
    change (-omega P u ((r:ℂ) • C P w)).re = r * _
    simp only [map_smul,smul_eq_mul,Complex.neg_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,mul_neg]

theorem g_herm (u v : V P) : g P u v = (herm P u v).re := rfl

theorem g_formula {α : Type*} (U : AtlasPartition j α) (u v : V P) :
    g P u v = 2 * (atlasIntegral U (fun i z =>
      killingForm ℂ L (u.val.1 i z) (P.dag i z (v.val.1 i z)) +
      killingForm ℂ L (u.val.2 i z) (P.dag i z (v.val.2 i z)))).re := by
  rw [g_herm,herm_omega,← herm_integral P U]
  simp
  rfl

variable {D : PrincipalJet J} (h : HitchinConnection P D)
include h

omit [CompactSpace X] [T2Space X] in
theorem coefficient_conj (u v : V P) (i : ι) (z : ℂ) (hz : z ∈ (j.e i).target) :
    coefficient P u v i z = conj (coefficient P v u i z) := by
  have he (a b : L) :
      killingForm ℂ L a (P.dag i z b) = conj (killingForm ℂ L b (P.dag i z a)) := by
    rw [killingSwap]
    change kill _ _ = conj (kill b _)
    rw [← real_killing h i z hz,dag_square]
  rw [coefficient,coefficient,map_add,he (u.val.1 i z),he (u.val.2 i z)]

theorem herm_symm (u v : V P) : herm P u v = conj (herm P v u) := by
  rw [herm,herm,map_mul,map_ofNat]
  congr 1
  unfold atlasIntegral
  rw [Complex.conj_tsum]
  apply tsum_congr
  intro a
  rw [← integral_conj]
  refine setIntegral_congr_fun (j.e _).open_target.measurableSet ?_
  intro z hz
  dsimp only
  rw [coefficient_conj P h u v _ z hz,map_mul]
  exact congrArg (fun c : ℂ => c * _) (Complex.conj_ofReal _).symm

theorem g_symm (u v : V P) : g P u v = g P v u := by
  rw [g_herm,g_herm,herm_symm P h,Complex.conj_re]

theorem omega_re (u v : V P) : (omega P u v).re = -g P (C P u) v := by
  rw [g_symm P h,g_herm,herm_omega,C_sq,map_neg,neg_neg,omega_skew P v u,
    Complex.neg_re,neg_neg]

theorem omega_im (u v : V P) : (omega P u v).im = -g P (A P u) v := by
  rw [g_symm P h,g_herm,herm_omega,CA,B_apply,map_smul,smul_eq_mul,
    Complex.neg_re,neg_neg,Complex.I_mul_re,omega_skew P v u,Complex.neg_im,neg_neg]

theorem g_A (u v : V P) : g P (A P u) (A P v) = g P u v := by
  have hm := omega_im P h (A P v) u
  rw [A_sq,map_neg,LinearMap.neg_apply,neg_neg,g_symm P h v u] at hm
  rw [omega_skew,Complex.neg_im,omega_im P h,neg_neg] at hm
  exact hm

theorem g_C (u v : V P) : g P (C P u) (C P v) = g P u v := by
  have hm := omega_re P h (C P v) u
  rw [C_sq,map_neg,LinearMap.neg_apply,neg_neg,g_symm P h v u] at hm
  rw [omega_skew,Complex.neg_re,omega_re P h,neg_neg] at hm
  exact hm

theorem g_B (u v : V P) : g P (B P u) (B P v) = g P u v := by
  rw [← g_A P h,AB,AB,g_C P h]

theorem omega_eq (u v : V P) :
    omega P u v = -(g P (C P u) v : ℂ) - I * (g P (A P u) v : ℂ) := by
  apply Complex.ext
  · simp [omega_re P h]
  · simp [omega_im P h]

omit h
variable {G Z : Type*} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
  [TopologicalSpace Z] {n : ℕ} {g₀ : GroupFrame G L n}

theorem omegaB_omega (Q : Principal g₀ j Z) (P : HiggsData Q.adjoint)
    (u v : V P) :
    omegaB (centralPair Q P) (toClass P u) (toClass P v) = omega P u v := by
  rw [omega_cycle P (partition j).atlas]
  exact omegaB_formula (centralPair Q P) (partition j).atlas (toCycle P u) (toCycle P v)

theorem omegaB_eq (Q : Principal g₀ j Z) {P : HiggsData Q.adjoint}
    {D : PrincipalJet Q.adjoint} (h : HitchinConnection P D) (u v : V P) :
    omegaB (centralPair Q P) (toClass P u) (toClass P v) =
      -(g P (C P u) v : ℂ) - I * (g P (A P u) v : ℂ) :=
  (omegaB_omega Q P u v).trans (omega_eq P h u v)

end ComplexFiberBundle.Geometry.Energy.VerticalHarmonic
end
