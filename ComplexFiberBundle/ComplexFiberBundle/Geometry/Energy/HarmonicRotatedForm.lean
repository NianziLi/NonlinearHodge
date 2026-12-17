import ComplexFiberBundle.Geometry.Energy.FixedMonodromyDirichlet

/-!
The original (1,0) component of the real adjoint-valued form composed
with the varying complex structure and multiplied by -i.
-/

noncomputable section
open Complex
open scoped ContDiff ComplexConjugate
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open NzLean.VariationNonabelianHodgeStructure.HarmonicAdjointSwap
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open ComplexFiberBundle.Geometry.HodgeVariation.LinearizedHodge

namespace ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation.Dirichlet.Reduction.Harmonic

open BeltramiEnergy

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {X ι : Type*} [TopologicalSpace X] {j : CurveAtlas X ι}
  {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
  {J : AdjointFrames j L}

private theorem projection_mul (F : ℂ →L[ℝ] ℂ) (d : ℂ) :
    F (d * 1) - I * F (d * I) = d * (F 1 - I * F I) := by
  have sr (r : ℝ) (x : ℂ) : r • x = (r : ℂ) * x := Algebra.smul_def r x
  have e : d * 1 = d.re • (1 : ℂ) + d.im • I := by
    rw [sr, sr, mul_one, mul_one, Complex.re_add_im]
  have h : d * I = d.re • I - d.im • (1 : ℂ) := by
    rw [sr, sr, mul_one]
    conv_lhs => rw [← Complex.re_add_im d]
    rw [add_mul, mul_assoc, I_mul_I, mul_neg_one, sub_eq_add_neg]
  rw [e,h,map_add,map_sub,map_smul,map_smul,map_smul,map_smul,sr,sr,sr,sr]
  conv_rhs => rw [← Complex.re_add_im d]
  ring_nf
  rw [show I ^ 2 = -1 by rw [pow_two,I_mul_I]]
  ring

omit [FiniteDimensional ℂ L] in
private theorem split_projection_mul (q r : L) (F : ℂ →L[ℝ] ℂ) (d : ℂ) :
    splitCoeff q r (F (d * 1)) - I • splitCoeff q r (F (d * I)) =
      d • (splitCoeff q r (F 1) - I • splitCoeff q r (F I)) := by
  have h : conj (F (d*1)) - I * conj (F (d*I)) = d * (conj (F 1) - I * conj (F I)) :=
    projection_mul (Complex.conjCLE.toContinuousLinearMap.comp F) d
  simp only [splitCoeff,smul_add,smul_smul]
  rw [add_sub_add_comm, ← sub_smul, ← sub_smul, projection_mul, h]
  rw [add_sub_add_comm, ← sub_smul, ← sub_smul, smul_add, smul_smul, smul_smul]

private theorem compose_change (R : HiggsData J) (a : Hol J)
    (m : BeltramiRep j) (t : ℝ) (ht : admissible m t) (i k : ι) (x : X)
    (hi : x ∈ (j.e i).source) (hk : x ∈ (j.e k).source) (v : ℂ) :
    realForm R a i (j.e i x) (structureAt ((t:ℂ)*higgsFactor*m.v i (j.e i x)) v) =
      J.g i k x (realForm R a k (j.e k x)
        (structureAt ((t:ℂ)*higgsFactor*m.v k (j.e k x)) (j.jac i k x * v))) := by
  let b := scaleBeltrami ((t:ℂ)*higgsFactor) m
  have hb : ‖b.v i (j.e i x)‖ < 1 :=
    lt_of_le_of_lt (ht i _ ((j.e i).map_source hi)) (by norm_num)
  have hc : ‖b.v k (j.e k x)‖ < 1 :=
    lt_of_le_of_lt (ht k _ ((j.e k).map_source hk)) (by norm_num)
  have e := structure_change _ _ _ (b.law i k x hi hk) hb hc v
  change realForm R a i _ (structureAt (b.v i (j.e i x)) v) =
    J.g i k x (realForm R a k _ (structureAt (b.v k (j.e k x)) (j.jac i k x * v)))
  rw [e]
  simp only [realForm,splitCoeff,a.property.2.2 i k x hi hk,id_eq,
    map_smulₛₗ (R.dag i (j.e i x)),dag_glue R i k x hi hk,map_mul,
    map_add (J.g i k x),map_smul (J.g i k x),smul_smul]
  rw [mul_comm (j.jac i k x),mul_comm (conj (j.jac i k x))]

private theorem compose_smooth (R : HiggsData J) (a : Hol J)
    (m : BeltramiRep j) (t : ℝ) (ht : admissible m t)
    (i : ι) (z : ℂ) (hz : z ∈ (j.e i).target) (l : L →ₗ[ℂ] ℂ) (v : ℂ) :
    ContDiffAt ℝ ∞ (fun w => l (realForm R a i w
      (structureAt ((t:ℂ)*higgsFactor*m.v i w) v))) z := by
  let b (w : ℂ) := (t:ℂ)*higgsFactor*m.v i w
  have hs : ContDiffAt ℝ ∞ b z := contDiffAt_const.mul (m.smooth i z hz)
  have hb : ‖b z‖ < 1 := lt_of_le_of_lt (ht i z hz) (by norm_num)
  have hv : ContDiffAt ℝ ∞ (fun w => structureAt (b w) v) z :=
    (structure_smooth (b z) v hb).comp (f := fun w => (b w,v)) z
      (hs.prodMk contDiffAt_const)
  simp only [realForm,splitCoeff,map_add,map_smul,smul_eq_mul]
  exact (hv.mul (a.property.2.1 i z hz l)).add
    ((Complex.conjCLE.contDiff.contDiffAt.comp z hv).mul
      ((barStar R a).property.2.1 i z hz l))

/-- The coefficient of -i(Ψ ∘ j_t) in type (1,0) for the original atlas. -/
def rotated (R : HiggsData J) (a : Hol J) (m : BeltramiRep j)
    (t : ℝ) (ht : admissible m t) : Hol J := by
  refine ⟨fun i z => (-I / 2 : ℂ) •
    (realForm R a i z (structureAt ((t:ℂ)*higgsFactor*m.v i z) 1) -
      I • realForm R a i z (structureAt ((t:ℂ)*higgsFactor*m.v i z) I)),?_,?_,?_⟩
  · intro i z hz
    simp [realForm,splitCoeff,a.property.1 i z hz]
  · intro i z hz l
    simp only [map_smul,map_sub,smul_eq_mul]
    exact contDiffAt_const.mul ((compose_smooth R a m t ht i z hz l 1).sub
      (contDiffAt_const.mul (compose_smooth R a m t ht i z hz l I)))
  · intro i k x hi hk
    simp only [id_eq]
    rw [compose_change R a m t ht i k x hi hk,
      compose_change R a m t ht i k x hi hk,
      ← map_smul (J.g i k x), ← map_sub (J.g i k x)]
    unfold realForm
    rw [split_projection_mul,map_smul,map_smul,smul_comm]

theorem rotated_val (R : HiggsData J) (a : Hol J) (m : BeltramiRep j)
    (t : ℝ) (ht : admissible m t) (i : ι) (z : ℂ) (_hz : z ∈ (j.e i).target) :
    (rotated R a m t ht).val i z = (-I / 2 : ℂ) •
      (realForm R a i z (structureAt ((t:ℂ)*higgsFactor*m.v i z) 1) -
        I • realForm R a i z (structureAt ((t:ℂ)*higgsFactor*m.v i z) I)) := rfl

end ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation.Dirichlet.Reduction.Harmonic
end
