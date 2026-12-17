import ComplexFiberBundle.Geometry.Energy.HitchinChernDivergence
import ComplexFiberBundle.Geometry.Energy.HitchinPartitionIndependence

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
open ComplexFiberBundle.Geometry.HodgeVariation.LinearizedHodge
open ComplexFiberBundle.Geometry.HodgeVariation.ChernFrameTransfer
open ComplexFiberBundle.Geometry.HodgeVariation.ChernFrameTransfer.MovingReduction

namespace ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 250000

variable {X ι : Type*} [TopologicalSpace X] {j : CurveAtlas X ι}
  {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
  {J : AdjointFrames j L} {P : HiggsData J} {D : PrincipalJet J}

open MeasureTheory Set
namespace Partition
variable (M : Partition j)

/-- Joint differentiability at the central fibre suffices. Use the compact
support of each partition weight to find its own uniform time interval. -/
theorem germDeriv {f : ι → ℝ × ℂ → ℝ} {g : ι → ℂ → ℝ}
    (hf : ∀ i z, z ∈ (j.e i).target → ContDiffAt ℝ 1 (f i) (0,z))
    (hg : ∀ i z, z ∈ (j.e i).target → HasDerivAt (fun t => f i (t,z)) (g i z) 0) :
    HasDerivAt (fun t => M.integral (fun i z => f i (t,z))) (M.integral g) 0 := by
  have h (a : X) :
      HasDerivAt (fun t => ∫ z in M.support a, M.wt a z * f (M.win a).idx (t,z))
        (∫ z in M.support a, M.wt a z * g (M.win a).idx z) 0 := by
    let L := fun p : ℝ × ℂ => M.wt a p.2 * f (M.win a).idx p
    have hN : IsOpen {p | ContDiffAt ℝ 1 L p} :=
      isOpen_iff_mem_nhds.mpr fun p (hp : ContDiffAt ℝ 1 L p) => hp.eventually (by simp)
    have hin : ({0} : Set ℝ) ×ˢ M.support a ⊆ {p | ContDiffAt ℝ 1 L p} := by
      rintro ⟨t,z⟩ ⟨ht,hz⟩
      change t = 0 at ht
      subst t
      have hw : ContDiffAt ℝ 1 (M.wt a) z := (M.smoothWeight a _ z (M.inside a hz)).of_le (by simp)
      exact (hw.comp (0,z) contDiffAt_snd).mul (hf _ _ (M.inside a hz))
    obtain ⟨U,V,hU,_,hz,hV,hw⟩ :=
      generalized_tube_lemma isCompact_singleton (M.compact a) hN hin
    refine cell_deriv hU (hz (mem_singleton 0)) (M.compact a) (f := L)
      (g := fun z => M.wt a z * g (M.win a).idx z) ?_ ?_
    · exact fun p hp => hw ⟨hp.1,hV hp.2⟩
    · exact fun z hz => (hg _ _ (M.inside a hz)).const_mul (M.wt a z)
  unfold integral
  classical
  induction M.patches using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact hasDerivAt_const (0 : ℝ) (0 : ℝ)
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a).add ih

theorem removeDivergence [CompactSpace X] [T2Space X] (m : BeltramiRep j)
    (d : quadratic j) (pr : ScalarOneForm j) :
    M.integral (fun i z => (-2 * I * (d.val i z * m.v i z)).re + 8 * pr.divergence i z) =
      (functional (classOf m) d).re := by
  let q := fun i z => (-2 * Complex.I * (d.val i z * m.v i z)).re
  have hq (i : ι) (z : ℂ) (hz : z ∈ (j.e i).target) : ContinuousAt (q i) z :=
    Complex.continuous_re.continuousAt.comp
      ((continuousAt_const (y := -2 * Complex.I)).mul ((d.property.2.1 i z hz).continuousAt.mul
        (m.smooth i z hz).continuousAt))

  rw [← M.coefficient m d]
  have decomp : M.integral (fun i z => q i z + 8 * pr.divergence i z) =
      M.integral q + 8 * M.integral pr.divergence := by
    unfold Partition.integral
    rw [Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a _
    rw [← integral_const_mul,← integral_add (M.integrable q hq a)
      ((M.integrable pr.divergence pr.divergence_cont a).const_mul 8)]
    apply setIntegral_congr_fun (M.compact a).measurableSet
    intro z hz
    ring
  exact decomp.trans (by rw [M.stokes pr,mul_zero,add_zero])
end Partition

open ComplexFiberBundle.Geometry.Energy.HiggsPairingDensity

def axis (v : L) : ℂ →ₗ[ℂ] L := (LinearMap.id : ℂ →ₗ[ℂ] ℂ).smulRight v
def antiAxis (m : ℂ) : ℂ →ₛₗ[starRingEnd ℂ] ℂ where
  toFun z := starRingEnd ℂ z * m
  map_add' a b := by rw [map_add,add_mul]
  map_smul' a b := by simp [mul_assoc]

def paired (σ : L →ₛₗ[starRingEnd ℂ] L) (v : L) (m : ℂ) : ℂ :=
  Complex.I * wedge (LieModule.traceForm ℂ L L) (axis v)
    (starForm σ (starForm σ (normalizedBeltrami (axis v) (antiAxis m)))) 1 Complex.I

omit [FiniteDimensional ℂ L] in
theorem paired_orthonormal (g : CompatibleMetric ℂ) (σ : L →ₛₗ[starRingEnd ℂ] L)
    (v : L) (m : ℂ) :
    metricContraction g (LinearEquiv.refl ℂ ℂ) (LieModule.traceForm ℂ L L) σ
      (axis v) (starForm σ (normalizedBeltrami (axis v) (antiAxis m))) *
        (g.volume 1 Complex.I : ℂ) = paired σ v m :=
  contraction_density _ _ _ _ _ _ _ _

omit [FiniteDimensional ℂ L] in
theorem paired_formula (σ : L →ₛₗ[starRingEnd ℂ] L) (hσ : Function.Involutive σ)
    (v : L) (m : ℂ) :
    paired σ v m = (1/2 : ℂ) * (-2 * Complex.I * (kill v v * m)) := by
  unfold paired wedge
  rw [starForm_twice_apply σ hσ,starForm_twice_apply σ hσ]
  change Complex.I * (kill _ ((2*Complex.I)⁻¹ • (axis v) (antiAxis m Complex.I)) -
    kill _ ((2*Complex.I)⁻¹ • (axis v) (antiAxis m 1))) = _
  simp only [kill,axis,antiAxis,LinearMap.smulRight_apply,LinearMap.id_apply,
    LinearMap.coe_mk,AddHom.coe_mk,map_one,one_mul,one_smul,Complex.conj_I,
    map_smul,LinearMap.smul_apply,smul_eq_mul]
  have hi : Complex.I * (2 * Complex.I)⁻¹ = (1 / 2 : ℂ) := by
    rw [← div_eq_mul_inv]
    apply (div_eq_div_iff (by simp) (by norm_num)).2
    ring
  rw [← mul_sub, ← mul_assoc, hi]
  ring



def beltramiInner (P : HiggsData J) (M : Partition j) (m : BeltramiRep j) : ℝ :=
  M.integral (fun i z => (paired (P.dag i z) (P.H.a i z) (m.v i z)).re)

theorem inner_eq [CompactSpace X] [T2Space X] (P : HiggsData J)
    (M : Partition j) (m : BeltramiRep j) :
    beltramiInner P M m = (1/2 : ℝ) * (functional (classOf m) (higgsSquare P)).re := by
  rw [← M.coefficient m (higgsSquare P)]
  unfold beltramiInner Partition.integral
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [← integral_const_mul]
  apply setIntegral_congr_fun (M.compact a).measurableSet
  intro z hz
  dsimp only
  rw [paired_formula _ (dag_square P _ _)]
  change M.wt a z * ((1/2 : ℂ) * (-2 * Complex.I *
    ((higgsSquare P).val (M.win a).idx z * m.v (M.win a).idx z))).re = _
  simp only [Complex.mul_re]
  norm_num [Complex.div_re,Complex.div_im]
  ring

end ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation
end
