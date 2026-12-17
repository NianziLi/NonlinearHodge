import ComplexFiberBundle.Geometry.Energy.MarkedHitchinFirstVariation
import ComplexFiberBundle.Geometry.HodgeVariation.SemiharmonicLiftFlatClass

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

/- Lemma 6.28. A central harmonic reduction gives a real linear functional
on the full quotient of semiharmonic first jets. The reduction to Stokes
uses exactness of the connection velocity only, not a solution path. -/

/-- The cross term in the norm of the Higgs component. -/
def normSlope (P : HiggsData J) (ψ : Hol J) (i : ι) (z : ℂ) : ℝ :=
  4 * (kill (P.H.a i z) (P.dag i z (ψ.val i z))).re

omit [FiniteDimensional ℂ L] in
theorem holCoefficients (P : HiggsData J) : P.H.a ∈ forms J id := by
  refine ⟨P.H.off, ?_, P.H.glue⟩
  intro i z hz l
  have hp : DifferentiableOn ℂ (fun w => l (P.H.a i w)) (j.e i).target :=
    fun w hw => (P.H.hol i w hw l).differentiableWithinAt
  exact ((hp.analyticOnNhd (j.e i).open_target z hz).contDiffAt (n := ∞)).restrict_scalars ℝ

def normCross (P : HiggsData J) (a b : Hol J) (i : ι) (z : ℂ) : ℝ :=
  (kill (a.val i z) (P.dag i z (b.val i z))).re

theorem normCross_smooth (P : HiggsData J) (a b : Hol J) (i : ι) (z : ℂ)
    (hz : z ∈ (j.e i).target) : ContDiffAt ℝ ∞ (normCross P a b i) z := by
  let e := Module.finBasis ℂ L
  have h : (fun w => kill (a.val i w) (P.dag i w (b.val i w))) =
      fun w => ∑ k, e.coord k (a.val i w) * kill (e k) (dagger P b.val i w) :=
    funext fun _ => killing_expansion _ _
  apply Complex.reCLM.contDiff.contDiffAt.comp (f := fun w =>
    kill (a.val i w) (P.dag i w (b.val i w))) z
  rw [h]
  refine ContDiffAt.sum fun k _ => ?_
  exact (a.property.2.1 i z hz (e.coord k)).mul
    ((barStar P b).property.2.1 i z hz (LieModule.traceForm ℂ L L (e k)))

theorem normCross_glue (P : HiggsData J) (a b : Hol J) (i k : ι) (x : X)
    (hi : x ∈ (j.e i).source) (hk : x ∈ (j.e k).source) :
    normCross P a b i (j.e i x) = ‖j.jac i k x‖ ^ 2 * normCross P a b k (j.e k x) := by
  unfold normCross
  rw [a.property.2.2 i k x hi hk, b.property.2.2 i k x hi hk, id_eq,
    map_smulₛₗ (P.dag i (j.e i x)), dag_glue P i k x hi hk]
  change (killingForm ℂ L (_ • _) (_ • _)).re = _
  rw [killing_smul, map_smul, smul_eq_mul, killing_transport _ (J.bracket i k x hi hk),
    ← mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

theorem normSlope_cont (P : HiggsData J) (a : Hol J) (i : ι) (z : ℂ)
    (hz : z ∈ (j.e i).target) : ContinuousAt (normSlope P a i) z :=
  continuousAt_const.mul (normCross_smooth P ⟨P.H.a,holCoefficients P⟩ a i z hz).continuousAt

theorem normSlope_independent [T2Space X] [CompactSpace X]
    (P : HiggsData J) (a : Hol J) (M N : Partition j) :
    M.integral (normSlope P a) = N.integral (normSlope P a) := by
  apply M.integral_independent N _ (normSlope_cont P a)
  intro i k x hi hk
  change 4 * normCross P ⟨P.H.a,holCoefficients P⟩ a i _ =
    _ * (4 * normCross P ⟨P.H.a,holCoefficients P⟩ a k _)
  rw [normCross_glue _ _ _ i k x hi hk,mul_left_comm]

def densitySlope (P : HiggsData J) (M : Partition j) : semiharmonicTriples P →ₗ[ℝ] ℝ where
  toFun w := M.integral (normSlope P w.val.2.2)
  map_add' w u := by
    unfold Partition.integral
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a _
    rw [← integral_add (M.integrable _ (normSlope_cont P w.val.2.2) a)
      (M.integrable _ (normSlope_cont P u.val.2.2) a)]
    congr 1
    funext z
    simp only [normSlope,Submodule.coe_add,Prod.snd_add,Pi.add_apply,map_add,add_re,mul_add]
  map_smul' r w := by
    change _ = r * M.integral (normSlope P w.val.2.2)
    unfold Partition.integral
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    rw [← integral_const_mul]
    congr 1
    funext z
    let i := (M.win a).idx
    change M.wt a z * (4 * (kill (P.H.a i z)
      (P.dag i z ((r : ℂ) • w.val.2.2.val i z))).re) = _
    unfold kill
    rw [map_smulₛₗ,conj_ofReal,map_smul,smul_eq_mul,mul_re,ofReal_re,ofReal_im]
    dsimp [normSlope,i]
    ring

theorem exactTrace (C : HitchinConnection P D) (a : OneForm J)
    (u : Sec J) (hu : Derivative P u a) (i : ι) (z : ℂ) (hz : z ∈ (j.e i).target) :
    (traceSection P (u + adjSec P u)).divergence i z =
      (kill (higgsPart P i z) (a.1.val i z + P.dag i z (a.2.val i z))).re := by
  obtain ⟨h₁,h₂⟩ := hu i z hz
  unfold ChernAt at h₂
  rw [trace_divergence C _ i z hz _ (h₁.add h₂)]
  rw [map_sub,dag_bracket P i z hz,← lie_skew (P.dag i z (u.val i z))]
  have eq := mixedTrace C i z hz (u.val i z)
  simp only [adjointPart,kill,map_sub,map_add,map_neg,Complex.add_re,Complex.sub_re,
    Complex.neg_re] at eq ⊢
  rw [eq]
  ring

theorem slope_velocity (w : semiharmonicTriples P) (i : ι) (z : ℂ) :
    normSlope P w.val.2.2 i z =
      (-2 * I * ((higgsSquare P).val i z * (curvePart w).v i z)).re +
       8 * (kill (higgsPart P i z)
          ((velocity w).1.val i z + P.dag i z ((velocity w).2.val i z))).re := by
  rw [velBar,velHol,map_smulₛₗ,starFactor,map_sub,map_add,dag_square,dag_square]
  change _ = (-2 * I * (kill (P.H.a i z) (P.H.a i z) * (curvePart w).v i z)).re + _
  simp only [normSlope,higgsPart,beltramiHiggs,kill,map_add,map_sub,map_smul,
    LinearMap.smul_apply,smul_eq_mul]
  rw [show higgsFactor = -I/2 from by
    unfold higgsFactor
    field_simp
    ring_nf
    simp]
  simp only [Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,
    Complex.sub_re,Complex.sub_im,Complex.I_re,Complex.I_im,Complex.neg_re,Complex.neg_im]
  norm_num [Complex.div_re,Complex.div_im]
  ring

theorem slope_exact [T2Space X] [CompactSpace X] (C : HitchinConnection P D)
    (M : Partition j) (w : semiharmonicTriples P)
    (h : (exactForms P).mkQ (velocity w) = 0) :
    densitySlope P M w = (functional (classOf (curvePart w)) (higgsSquare P)).re := by
  rw [← LinearMap.mem_ker, Submodule.ker_mkQ] at h
  obtain ⟨u,hu⟩ := h
  rw [← M.removeDivergence _ _ (traceSection P (u + adjSec P u))]
  change M.integral _ = _
  unfold Partition.integral
  apply Finset.sum_congr rfl
  intro a _
  apply setIntegral_congr_fun (M.compact a).measurableSet
  intro z hz
  dsimp only
  rw [exactTrace C _ u hu _ z (M.inside a hz),slope_velocity]

variable [T2Space X] [CompactSpace X]

theorem slope_descent (C : HitchinConnection P D) (M : Partition j)
    (w v : semiharmonicTriples P) (he : tangentClass C w = tangentClass C v) :
    densitySlope P M w = densitySlope P M v := by
  have eq : (exactForms P).mkQ (velocity (w - v)) = 0 := by
    rw [velocitySub, map_sub, descent C w v he, sub_self]
  have eq₀ : (exactForms P).mkQ (velocity (0 : semiharmonicTriples P)) = 0 := by
    rw [← sub_self v, velocitySub,sub_self,map_zero]
  have hclass : classOf (curvePart (w-v)) =
      classOf (curvePart (0 : semiharmonicTriples P)) := by
    rw [← forgetCurve_class C,← forgetCurve_class C]
    exact congrArg (forgetCurve C) ((map_sub (tangentClass C) w v).trans
      (by rw [he,sub_self,map_zero]))
  rw [← sub_eq_zero, ← map_sub, slope_exact C M _ eq, hclass, ← slope_exact C M _ eq₀, map_zero]

private def chosenJet (C : HitchinConnection P D) (x : SemiharmonicTangent C) :=
  (tangentClass_surjective C x).choose

omit [T2Space X] [CompactSpace X] in
private theorem chosen_eq (C : HitchinConnection P D) (x : SemiharmonicTangent C) :
    tangentClass C (chosenJet C x) = x := (tangentClass_surjective C x).choose_spec

/-- Real covector on the semiharmonic subspace of the joint deformation
quotient. Its definition involves no horizontal lift or Hamiltonian. -/
def quotientSlope (C : HitchinConnection P D) (M : Partition j) :
    SemiharmonicTangent C →ₗ[ℝ] ℝ where
  toFun x := densitySlope P M (chosenJet C x)
  map_add' x y := by
    rw [← map_add]
    apply slope_descent C
    rw [map_add,chosen_eq,chosen_eq,chosen_eq]
  map_smul' r x := by
    change _ = r • densitySlope P M (chosenJet C x)
    rw [← map_smul]
    apply slope_descent C
    change tangentClass C (chosenJet C (r • x)) = tangentClass C ((r : ℂ) • chosenJet C x)
    rw [chosen_eq,map_smul,chosen_eq]
    rfl

theorem quotientSlope_class (C : HitchinConnection P D) (M : Partition j)
    (w : semiharmonicTriples P) :
    quotientSlope C M (tangentClass C w) = M.integral (normSlope P w.val.2.2) :=
  slope_descent C M (chosenJet C (tangentClass C w)) w (chosen_eq C _)

theorem quotientSlope_independent (C : HitchinConnection P D) (M N : Partition j) :
    quotientSlope C M = quotientSlope C N := by
  apply LinearMap.ext
  intro x
  obtain ⟨w,rfl⟩ := tangentClass_surjective C x
  rw [quotientSlope_class,quotientSlope_class]
  exact normSlope_independent P _ M N

end ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation
end
