import ComplexFiberBundle.Geometry.HodgeVariation.SourceDensity
import Batteries.Tactic.OpenPrivate
import ComplexFiberBundle.Geometry.HodgeVariation.SemiharmonicBaseChange

noncomputable section
open Complex LieAlgebra Filter
open scoped ContDiff ComplexConjugate Topology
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

namespace ComplexFiberBundle.Geometry.HodgeVariation.LinearizedHodge
set_option maxHeartbeats 2400000
variable {X ι : Type*} [TopologicalSpace X] {j : CurveAtlas X ι}
  {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
  {J : AdjointFrames j L}

private def formBar (u : Hol J) (i : ι) (z : ℂ) : L :=
  let e := Module.finBasis ℂ L
  ∑ a, dbar (fun w => e.coord a (u.val i w)) z • e a

private theorem formBar_eval (u : Hol J) (i : ι) (z : ℂ) (hz : z ∈ (j.e i).target)
    (l : L →ₗ[ℂ] ℂ) :
    l (formBar u i z) = dbar (fun w => l (u.val i w)) z := by
  let e := Module.finBasis ℂ L
  let f := fun a w => e.coord a (u.val i w)
  have hf (a) : DifferentiableAt ℝ (f a) z :=
    (u.property.2.1 i z hz (e.coord a)).differentiableAt (by simp)
  have he : (fun w => l (u.val i w)) = (fun w => ∑ a, f a w * l (e a)) := by
    funext w
    have h := congrArg l (e.sum_repr (u.val i w))
    simpa only [map_sum,map_smul,smul_eq_mul,Module.Basis.coord_apply,f] using h.symm
  rw [he,(dbar_sum Finset.univ (fun a w => f a w * l (e a))
    (fun a => (hf a).mul (differentiableAt_const _))).2]
  change l (∑ a, dbar (f a) z • e a) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro a _
  have hc : DifferentiableAt ℂ (fun _ : ℂ => l (e a)) z := differentiableAt_const _
  rw [map_smul,smul_eq_mul,dbar_mul (hf a) (hc.restrictScalars ℝ),dbar_hol hc,mul_zero,add_zero]

private theorem formBar_glue (u : Hol J) (i k : ι) (x : X)
    (hi : x ∈ (j.e i).source) (hk : x ∈ (j.e k).source) :
    formBar u i (j.e i x) =
      (star (j.jac i k x) * j.jac i k x) • J.g i k x (formBar u k (j.e k x)) := by
  let e := Module.finBasis ℂ L
  let g := fun w => j.e k ((j.e i).symm w)
  let z := j.e i x
  have hz : z ∈ (j.e i).target := (j.e i).map_source hi
  have hg : DifferentiableAt ℂ g z := j.compatible i k x hi hk
  have hgz : g z = j.e k x := congrArg (j.e k) ((j.e i).left_inv hi)
  let f := fun a w => e.coord a (u.val k w)
  have hf (a) : DifferentiableAt ℝ (f a) (g z) := by
    rw [hgz]
    exact (u.property.2.1 k _ ((j.e k).map_source hk) (e.coord a)).differentiableAt (by simp)
  apply e.repr.injective
  ext b
  let l := e.coord b
  have hder : DifferentiableAt ℂ (deriv g) z := by
    have hmem : ∀ᶠ w in 𝓝 z, (j.e i).symm w ∈ (j.e k).source := by
      refine ((j.e i).continuousAt_symm hz) ((j.e k).open_source.mem_nhds ?_)
      rwa [show (j.e i).symm z = x from (j.e i).left_inv hi]
    have ha : ∀ᶠ w in 𝓝 z, DifferentiableAt ℂ g w := by
      filter_upwards [(j.e i).open_target.mem_nhds hz,hmem] with w hw hw'
      have h := j.compatible i k _ ((j.e i).map_target hw) hw'
      rw [(j.e i).right_inv hw] at h
      exact h
    exact ((show DifferentiableOn ℂ g {w | DifferentiableAt ℂ g w} from
      fun _ h => DifferentiableAt.differentiableWithinAt h).analyticAt ha).deriv.differentiableAt
  let t := fun a w => l (J.g i k ((j.e i).symm w) (e a)) * deriv g w
  have ht (a) : DifferentiableAt ℂ (t a) z := (J.hol i k x hi hk (e a) l).mul hder
  have he : (fun w => l (u.val i w)) =ᶠ[𝓝 z] fun w => ∑ a, (f a ∘ g) w * t a w := by
    have hmem : ∀ᶠ w in 𝓝 z, (j.e i).symm w ∈ (j.e k).source := by
      refine ((j.e i).continuousAt_symm hz) ((j.e k).open_source.mem_nhds ?_)
      rwa [show (j.e i).symm z = x from (j.e i).left_inv hi]
    filter_upwards [(j.e i).open_target.mem_nhds hz,hmem] with w hw hw'
    have h := u.property.2.2 i k _ ((j.e i).map_target hw) hw'
    unfold CurveAtlas.jac at h
    rw [(j.e i).right_inv hw] at h
    rw [h,map_smul,smul_eq_mul,mul_comm]
    have hsum := congrArg (fun a => l (J.g i k ((j.e i).symm w) a))
      (e.sum_repr (u.val k (g w)))
    rw [← hsum]
    simp only [map_sum,map_smul,smul_eq_mul,f,t,Module.Basis.coord_apply,g,
      Function.comp_apply,Finset.sum_mul,mul_assoc,id_eq]
  change l (formBar u i z) = l _
  rw [formBar_eval u i z hz l,dbar_congr he]
  rw [(dbar_sum Finset.univ (fun a w => (f a ∘ g) w * t a w) (z := z)
      (fun a => ((hf a).comp z (hg.restrictScalars ℝ)).mul ((ht a).restrictScalars ℝ))).2]
  change _ = l ((star (j.jac i k x) * j.jac i k x) • J.g i k x
    (∑ a, dbar (f a) (j.e k x) • e a))
  simp only [map_smul,map_sum,smul_eq_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [dbar_mul ((hf a).comp z (hg.restrictScalars ℝ)) ((ht a).restrictScalars ℝ),
    dbar_comp hg (hf a),dbar_hol (ht a),mul_zero,add_zero,hgz]
  unfold t
  rw [show (j.e i).symm z = x from (j.e i).left_inv hi]
  change star (deriv g z) * dbar (f a) (j.e k x) *
      (l (J.g i k x (e a)) * deriv g z) =
    (star (deriv g z) * deriv g z) * (dbar (f a) (j.e k x) * l (J.g i k x (e a)))
  ring

/-- The Dolbeault derivative of a smooth (1,0)-form is a smooth mixed form. -/
theorem dbarHol (u : Hol J) :
    ∃ b : MixedForm J, ∀ i z, z ∈ (j.e i).target → DbarAt (u.val i) z (b.val i z) := by
  classical
  let b : Table ι L := fun i => (j.e i).target.indicator (formBar u i)
  have hb (i : ι) (z : ℂ) (hz : z ∈ (j.e i).target) (l : L →ₗ[ℂ] ℂ) :
      l (b i z) = dbar (fun w => l (u.val i w)) z := by
    rw [show b i z = formBar u i z from Set.indicator_of_mem hz _,formBar_eval u i z hz l]
  refine ⟨⟨b,?_,?_,?_⟩,?_⟩
  · exact fun i z hz => Set.indicator_of_notMem hz _
  · intro i z hz l
    have hs : ContDiffAt ℝ ∞ (fderiv ℝ (fun w => l (u.val i w))) z :=
      (u.property.2.1 i z hz l).fderiv_right (by simp)
    have hd : ContDiffAt ℝ ∞ (dbar (fun w => l (u.val i w))) z :=
      (contDiffAt_const (c := (2:ℂ)⁻¹)).mul
        ((hs.clm_apply (contDiffAt_const (c := (1:ℂ)))).add
          ((contDiffAt_const (c := I)).mul (hs.clm_apply (contDiffAt_const (c := I)))))
    apply hd.congr_of_eventuallyEq
    filter_upwards [(j.e i).open_target.mem_nhds hz] with w hw
    exact hb i w hw l
  · intro i k x hi hk
    unfold b
    rw [Set.indicator_of_mem ((j.e i).map_source hi),
      Set.indicator_of_mem ((j.e k).map_source hk)]
    exact formBar_glue u i k x hi hk
  · intro i z hz l
    have hd := (u.property.2.1 i z hz l).differentiableAt (by simp)
    refine ⟨_,hd.hasFDerivAt,?_⟩
    change _ = I * (_ - 2 * l (b i z))
    rw [hb i z hz l]
    simp only [dbar,smul_eq_mul]
    ring_nf
    simp [I_sq]

theorem chernBar (P : HiggsData J) (u : Bar J) :
    ∃ η : MixedForm J, ∀ i z, z ∈ (j.e i).target → ChernAt P i (u.val i) z (η.val i z) := by
  obtain ⟨b,hb⟩ := dbarHol (holStar P u)
  let η : MixedForm J := ⟨dagger P b.val,dag_mem P b
    (fun c => by simp only [star_mul,star_star])⟩
  refine ⟨η,fun i z hz => ?_⟩
  change DbarAt ((holStar P u).val i) z (P.dag i z (P.dag i z (b.val i z)))
  rw [dag_square]
  exact hb i z hz

def contractedHiggs (P : HiggsData J) (m : BeltramiRep j) : Bar J := by
  refine ⟨beltramiHiggs P m,?_,?_,?_⟩
  · intro i z hz
    rw [beltramiHiggs,(q_form P).1 i z hz,smul_zero]
  · intro i z hz l
    simp only [beltramiHiggs,map_smul,smul_eq_mul]
    exact (m.smooth i z hz).mul ((q_form P).2.1 i z hz l)
  · intro i k x hi hk
    rw [beltramiHiggs,beltramiHiggs,(q_form P).2.2 i k x hi hk,map_smul,
      id_eq,smul_smul,smul_smul,mul_comm,m.law i k x hi hk]
    rfl

theorem formBracket (s : Bar J) (v : Hol J) :
    (fun i z => ⁅s.val i z,v.val i z⁆) ∈ forms J (fun c => star c * c) := by
  refine ⟨?_,?_,?_⟩
  · intro i z hz
    dsimp only
    rw [s.property.1 i z hz,zero_lie]
  · intro i z hz l
    let e := Module.finBasis ℂ L
    have ex (x y : L) :
        l ⁅x,y⁆ = ∑ k, e.coord k y * l ⁅x,e k⁆ := by
      calc
        _ = l ⁅x,∑ k, e.coord k y • e k⁆ := (congrArg (fun a : L => l ⁅x,a⁆) (e.sum_repr y)).symm
        _ = _ := by
          change l ((bracketLin L x) _) = _
          simp only [map_sum,map_smul,smul_eq_mul]
          rfl
    rw [show (fun w => l ⁅s.val i w,v.val i w⁆) = (fun w => ∑ k, e.coord k (v.val i w) * l ⁅s.val i w,e k⁆) from funext (fun w => ex _ _)]
    apply ContDiffAt.sum
    intro k _
    have h := s.property.2.1 i z hz
      (l.comp ((bracketLin L).flip (e k)))
    exact (v.property.2.1 i z hz (e.coord k)).mul h
  · intro i k x hi hk
    dsimp only
    rw [s.property.2.2 i k x hi hk,v.property.2.2 i k x hi hk,
      smul_lie,lie_smul,smul_smul,id_eq,J.bracket i k x hi hk]

/-- The joint equation, with a prescribed smooth mixed-form error. -/
def JointError (P : HiggsData J) (m : BeltramiRep j) (b : Bar J)
    (p : Hol J) (η : MixedForm J) : Prop :=
  ∀ i z, z ∈ (j.e i).target → ∃ c,
    ChernAt P i (beltramiHiggs P m i) z c ∧
    DbarAt (p.val i) z (⁅higgsPart P i z,b.val i z⁆ + c + η.val i z)

theorem joint_error (P : HiggsData J) (m : BeltramiRep j) (b : Bar J) (p : Hol J) :
    ∃ η : MixedForm J, JointError P m b p η := by
  obtain ⟨q,hq⟩ := chernBar P (contractedHiggs P m)
  obtain ⟨w,hw⟩ := dbarHol p
  let B : MixedForm J := ⟨_,formBracket b ⟨_,q_form P⟩⟩
  refine ⟨w+B-q,fun i z hz => ⟨q.val i z,hq i z hz,?_⟩⟩
  change DbarAt (p.val i) z (⁅higgsPart P i z,b.val i z⁆ + q.val i z +
    (w.val i z + ⁅b.val i z,higgsPart P i z⁆ - q.val i z))
  rw [← lie_skew (higgsPart P i z)]
  convert hw i z hz using 1
  abel

open private barMinus from ComplexFiberBundle.Geometry.HodgeVariation.OppositeBaseHarmonicAverage
theorem remove_error {P : HiggsData J} {m : BeltramiRep j} {b : Bar J}
    {p : Hol J} {η : MixedForm J} (h : JointError P m b p η)
    {v : Bar J × Hol J}
    (hv : ∀ i z, z ∈ (j.e i).target →
      DbarAt (v.2.val i) z (⁅higgsPart P i z,v.1.val i z⁆ + η.val i z)) :
    DeformationEquation P m (b-v.1) (p-v.2) := by
  intro i z hz
  obtain ⟨c,hc,hp⟩ := h i z hz
  refine ⟨c,hc,?_⟩
  change DbarAt (fun w => p.val i w - v.2.val i w) z
    (⁅higgsPart P i z,b.val i z - v.1.val i z⁆ + c)
  rw [lie_sub]
  convert barMinus hp (hv i z hz) using 1
  abel

open private chernSum from ComplexFiberBundle.Geometry.HodgeVariation.OppositeBaseHarmonicAverage

def baseRead (a : baseForms j) : BeltramiRep j :=
  ⟨a.val,by obtain ⟨m,hm⟩ := a.property; rw [hm]; exact m.smooth,
    by obtain ⟨m,hm⟩ := a.property; rw [hm]; exact m.law⟩

theorem JointError.unique {P : HiggsData J} {m : BeltramiRep j} {b : Bar J}
    {p : Hol J} {η τ : MixedForm J}
    (h : JointError P m b p η) (k : JointError P m b p τ) : η = τ := by
  apply Subtype.ext
  funext i z
  by_cases hz : z ∈ (j.e i).target
  · obtain ⟨u,hu,ha⟩ := h i z hz
    obtain ⟨v,hv,hb⟩ := k i z hz
    have e : u = v := by
      have d := dbarUnique P hu hv
      simpa only [dag_square] using congrArg (P.dag i z) d
    subst v
    exact add_left_cancel (dbarUnique P ha hb)
  exact (η.property.1 i z hz).trans (τ.property.1 i z hz).symm

def jointErrorMap (P : HiggsData J) :
    ((baseForms j) × Bar J × Hol J) →ₗ[ℂ] MixedForm J where
  toFun x := (joint_error P (baseRead x.1) x.2.1 x.2.2).choose
  map_add' x y := by
    apply (joint_error P (baseRead (x+y).1) (x+y).2.1 (x+y).2.2).choose_spec.unique
    intro i z hz
    obtain ⟨u,hu,ha⟩ := (joint_error P (baseRead x.1) x.2.1 x.2.2).choose_spec i z hz
    obtain ⟨v,hv,hb⟩ := (joint_error P (baseRead y.1) y.2.1 y.2.2).choose_spec i z hz
    refine ⟨u+v,?_,?_⟩
    · have he : beltramiHiggs P (baseRead (x+y).1) i =
          fun w => beltramiHiggs P (baseRead x.1) i w + beltramiHiggs P (baseRead y.1) i w :=
        funext fun w => add_smul (x.1.val i w) (y.1.val i w) (higgsPart P i w)
      rw [he]
      exact chernSum hu hv
    · change DbarAt (fun w => x.2.2.val i w + y.2.2.val i w) z
        (⁅higgsPart P i z,x.2.1.val i z + y.2.1.val i z⁆ + (u+v) +
          ((joint_error P (baseRead x.1) x.2.1 x.2.2).choose.val i z +
           (joint_error P (baseRead y.1) y.2.1 y.2.2).choose.val i z))
      rw [lie_add]
      convert DbarAt.add ha hb using 1
      abel
  map_smul' c x := by
    apply (joint_error P (baseRead (c • x).1) (c • x).2.1 (c • x).2.2).choose_spec.unique
    intro i z hz
    obtain ⟨u,hu,ha⟩ := (joint_error P (baseRead x.1) x.2.1 x.2.2).choose_spec i z hz
    refine ⟨c • u,?_,?_⟩
    · have he : beltramiHiggs P (baseRead (c • x).1) i =
          fun w => c • beltramiHiggs P (baseRead x.1) i w :=
        funext fun w => mul_smul c (x.1.val i w) (higgsPart P i w)
      rw [he]
      exact ChernAt.scale hu c
    · change DbarAt (fun w => c • x.2.2.val i w) z
        (⁅higgsPart P i z,c • x.2.1.val i z⁆ + c • u +
          c • (joint_error P (baseRead x.1) x.2.1 x.2.2).choose.val i z)
      rw [lie_smul,← smul_add,← smul_add]
      exact DbarAt.scale ha c

theorem jointErrorMap_spec (P : HiggsData J) (m : BeltramiRep j) (b : Bar J) (p : Hol J) :
    JointError P m b p (jointErrorMap P (baseForm m,b,p)) :=
  (joint_error P m b p).choose_spec

theorem jointErrorMap_zero (P : HiggsData J) (m : BeltramiRep j) (b : Bar J) (p : Hol J) :
    jointErrorMap P (baseForm m,b,p) = 0 ↔ DeformationEquation P m b p := by
  have he := jointErrorMap_spec P m b p
  constructor
  · intro h i z hz
    rw [h] at he
    obtain ⟨c,hc,hp⟩ := he i z hz
    refine ⟨c,hc,?_⟩
    change DbarAt (p.val i) z (_ + c + (0:L)) at hp
    rwa [add_zero] at hp
  · intro h
    apply he.unique
    intro i z hz
    obtain ⟨c,hc,hp⟩ := h i z hz
    refine ⟨c,hc,?_⟩
    change DbarAt (p.val i) z (_ + c + (0:L))
    rwa [add_zero]

end ComplexFiberBundle.Geometry.HodgeVariation.LinearizedHodge
end
