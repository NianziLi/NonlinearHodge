import ComplexFiberBundle.Geometry.Energy.AmbientSemiharmonicDeformation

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

namespace Partition
variable (M : Partition j)

theorem congr_density {f g : ι → ℂ → ℝ}
    (h : ∀ i z, z ∈ (j.e i).target → f i z = g i z) :
    M.integral f = M.integral g := by
  unfold Partition.integral
  apply Finset.sum_congr rfl
  intro a _
  apply setIntegral_congr_fun (M.compact a).measurableSet
  intro z hz
  dsimp only
  rw [h _ z (M.inside a hz)]

theorem integral_add' (f g : ι → ℂ → ℝ)
    (hf : ∀ i z, z ∈ (j.e i).target → ContinuousAt (f i) z)
    (hg : ∀ i z, z ∈ (j.e i).target → ContinuousAt (g i) z) :
    M.integral (fun i z => f i z + g i z) = M.integral f + M.integral g := by
  unfold Partition.integral
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  rw [← integral_add (M.integrable _ hf a) (M.integrable _ hg a)]
  simp only [mul_add]

theorem integral_scale (c : ℝ) (f : ι → ℂ → ℝ) :
    M.integral (fun i z => c * f i z) = c * M.integral f := by
  unfold Partition.integral
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [← integral_const_mul]
  simp only [mul_left_comm c]

end Partition

def baseArea (P : HiggsData J) (b : baseForms j) (i : ι) (z : ℂ) :=
  (-2 * I * ((higgsSquare P).val i z * b.val i z)).re

theorem baseArea_cont (P : HiggsData J) (b : baseForms j)
    (i : ι) (z : ℂ) (hz : z ∈ (j.e i).target) : ContinuousAt (baseArea P b i) z := by
  obtain ⟨m,hm⟩ := b.property
  unfold baseArea
  rw [hm]
  exact Complex.continuous_re.continuousAt.comp
    ((continuousAt_const (y := -2 * I)).mul
      (((higgsSquare P).property.2.1 i z hz).continuousAt.mul
        (m.smooth i z hz).continuousAt))

def baseSlope (P : HiggsData J) (M : Partition j) : baseForms j →ₗ[ℝ] ℝ where
  toFun b := M.integral (baseArea P b)
  map_add' b c := by
    rw [← M.integral_add' _ _ (baseArea_cont P b) (baseArea_cont P c)]
    apply M.congr_density
    intro i z _
    simp only [baseArea,Submodule.coe_add,Pi.add_apply,mul_add,add_re]
  map_smul' r b := by
    change _ = r * M.integral _
    rw [← M.integral_scale]
    apply M.congr_density
    intro i z _
    change (-2 * I * ((higgsSquare P).val i z * ((r:ℂ) * b.val i z))).re = _
    rw [mul_left_comm _ (r:ℂ),mul_left_comm _ (r:ℂ),mul_re,ofReal_re,ofReal_im,
      zero_mul,sub_zero]
    rfl

theorem baseSlope_spec [CompactSpace X] [T2Space X] (P : HiggsData J) (M : Partition j)
    (b : baseForms j) :
    baseSlope P M b = (functional ((baseEquiv j).symm ((baseChanges j).mkQ b)) (higgsSquare P)).re := by
  obtain ⟨m,hm⟩ := b.property
  rw [show b = baseForm m from Subtype.ext hm,
    show (baseChanges j).mkQ (baseForm m) = baseEquiv j (classOf m) from rfl,Equiv.symm_apply_apply]
  exact M.coefficient m _

def baseDifferential [CompactSpace X] [T2Space X] (P : HiggsData J) (M : Partition j) :
    BaseTangent j →ₗ[ℝ] ℝ :=
  ((baseChanges j).restrictScalars ℝ).liftQ (baseSlope P M) (by
    intro b hb
    have he : (baseChanges j).mkQ b = (baseChanges j).mkQ 0 := by
      rw [map_zero,← LinearMap.mem_ker,Submodule.ker_mkQ]
      exact hb
    rw [LinearMap.mem_ker,baseSlope_spec P M b,he,← baseSlope_spec P M 0,map_zero])

theorem baseDifferential_apply [CompactSpace X] [T2Space X] (P : HiggsData J)
    (M : Partition j) (x : BaseTangent j) :
    baseDifferential P M x = (functional ((baseEquiv j).symm x) (higgsSquare P)).re := by
  obtain ⟨b,rfl⟩ := (baseChanges j).mkQ_surjective x
  exact baseSlope_spec P M b

/-- The term coming from the flat connection velocity. -/
def flatArea (P : HiggsData J) (a : OneForm J) (i : ι) (z : ℂ) :=
  8 * (kill (higgsPart P i z) (a.1.val i z + P.dag i z (a.2.val i z))).re

theorem flatArea_cross (P : HiggsData J) (a : OneForm J) (i : ι) (z : ℂ) :
    flatArea P a i z =
    8 * normCross P ⟨_,q_form P⟩ (holStar P a.1 + a.2) i z := by
  change _ = 8 * (kill (higgsPart P i z)
    (P.dag i z (P.dag i z (a.1.val i z) + a.2.val i z))).re
  rw [map_add,dag_square]
  rfl

theorem flatArea_cont (P : HiggsData J) (a : OneForm J) (i : ι) (z : ℂ)
    (hz : z ∈ (j.e i).target) : ContinuousAt (flatArea P a i) z := by
  rw [funext (flatArea_cross P a i)]
  exact continuousAt_const.mul (normCross_smooth _ _ _ _ _ hz).continuousAt

def flatSlope (P : HiggsData J) (M : Partition j) : OneForm J →ₗ[ℝ] ℝ where
  toFun a := M.integral (flatArea P a)
  map_add' a b := by
    rw [← M.integral_add' _ _ (flatArea_cont P a) (flatArea_cont P b)]
    apply M.congr_density
    intro i z _
    simp only [flatArea,Submodule.coe_add,Prod.fst_add,Prod.snd_add,Pi.add_apply,
      kill,map_add,add_re,mul_add]
    ring
  map_smul' r a := by
    change _ = r * M.integral _
    rw [← M.integral_scale]
    apply M.congr_density
    intro i z _
    change 8 * (kill (higgsPart P i z)
      ((r:ℂ) • a.1.val i z + P.dag i z ((r:ℂ) • a.2.val i z))).re = _
    unfold kill
    rw [map_smulₛₗ,conj_ofReal,← smul_add,map_smul,smul_eq_mul,mul_re,ofReal_re,ofReal_im,
      zero_mul,sub_zero,mul_left_comm]
    rfl

theorem flatSlope_exact [T2Space X] (C : HitchinConnection P D)
    (M : Partition j) (a : OneForm J) (ha : a ∈ exactForms P) : flatSlope P M a = 0 := by
  obtain ⟨u,hu⟩ := ha
  change M.integral _ = 0
  let r := traceSection P (u + adjSec P u)
  rw [← show 8 * M.integral r.divergence = 0 by rw [M.stokes,mul_zero], ← M.integral_scale]
  apply M.congr_density
  exact fun i z hz => congrArg (fun t : ℝ => 8*t) (exactTrace C a u hu i z hz).symm

def flatDifferential [T2Space X] (C : HitchinConnection P D) (M : Partition j) :
    FlatQuotient P →ₗ[ℝ] ℝ :=
  ((exactForms P).restrictScalars ℝ).liftQ (flatSlope P M)
    (fun a ha => (LinearMap.mem_ker.mpr (flatSlope_exact C M a ha)))

theorem flatDifferential_apply [T2Space X] (C : HitchinConnection P D)
    (M : Partition j) (a : OneForm J) :
    flatDifferential C M ((exactForms P).mkQ a) = M.integral (flatArea P a) := rfl

/-- The full real covector in conformal and flat coordinates. The
connection summand descends even before imposing linearized flatness. -/
def productDifferential [CompactSpace X] [T2Space X] (C : HitchinConnection P D)
    (M : Partition j) : BaseTangent j × FlatQuotient P →ₗ[ℝ] ℝ :=
  (baseDifferential P M).coprod (flatDifferential C M)

theorem productDifferential_independent [CompactSpace X] [T2Space X] (C : HitchinConnection P D)
    (M N : Partition j) : productDifferential C M = productDifferential C N := by
  apply LinearMap.ext
  rintro ⟨x,a⟩
  obtain ⟨u,rfl⟩ := (exactForms P).mkQ_surjective a
  simp only [productDifferential,LinearMap.coprod_apply,baseDifferential_apply,
    flatDifferential_apply]
  congr 1
  apply M.integral_independent N _ (flatArea_cont P u)
  intro i k y hi hk
  rw [flatArea_cross,flatArea_cross,normCross_glue _ _ _ _ _ y hi hk,mul_left_comm]


theorem productDifferential_form [CompactSpace X] [T2Space X] (C : HitchinConnection P D)
    (M : Partition j) (m : BeltramiRep j) (a : OneForm J) :
    productDifferential C M (baseEquiv j (classOf m),(exactForms P).mkQ a) =
      M.integral (fun i z => baseArea P (baseForm m) i z + flatArea P a i z) := by
  rw [M.integral_add' _ _ (baseArea_cont P _) (flatArea_cont P _)]
  rfl

theorem productDifferential_class [CompactSpace X] [T2Space X] (C : HitchinConnection P D)
    (M : Partition j) (w : semiharmonicTriples P) :
    productDifferential C M (tangentProjection C (tangentClass C w),
      (exactForms P).mkQ (velocity w)) =
    quotientSlope C M (tangentClass C w) := by
  rw [tangentProjection_comparison,forgetCurve_class,productDifferential_form,quotientSlope_class]
  apply M.congr_density
  exact fun i z _ => (slope_velocity w i z).symm

theorem productDifferential_horizontal [CompactSpace X] [T2Space X] (C : HitchinConnection P D)
    (M : Partition j) (ξ : RealTangent j) :
    productDifferential C M (baseEquiv j ξ,0) = (functional ξ (higgsSquare P)).re := by
  simp only [productDifferential,LinearMap.coprod_apply,baseDifferential_apply,
    Equiv.symm_apply_apply,map_zero,add_zero]

end ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation
end
