import ComplexFiberBundle.Geometry.HodgeVariation.SemiharmonicGreen

/-!
The residual orbit of semiharmonic representatives. Write q = Φ/(2i)
and u = ι_V q. In the joint infinitesimal pullback the D″s term is
forced to vanish by Stokes. The remaining base motion contributes
the single global gauge primitive (u−u*)/(2i).
-/

noncomputable section
open Complex LieAlgebra
open scoped ContDiff ComplexConjugate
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
  {J : AdjointFrames j L} {P : HiggsData J} {D : PrincipalJet J}


theorem q_form (P : HiggsData J) : higgsPart P ∈ forms J id := by
  refine ⟨?_,?_,?_⟩
  · intro i z hz
    simp only [higgsPart,P.H.off i z hz,smul_zero]
  · intro i z hz l
    have hd : DifferentiableOn ℂ (fun w => l (P.H.a i w)) (j.e i).target :=
      fun w hw => (P.H.hol i w hw l).differentiableWithinAt
    have hx : ContDiffAt ℂ ∞ (fun w => l (P.H.a i w)) z :=
      (hd.analyticAt ((j.e i).open_target.mem_nhds hz)).contDiffAt
    simp only [higgsPart,map_smul,smul_eq_mul]
    exact contDiffAt_const.mul (hx.restrict_scalars ℝ)
  · intro i k x hi hk
    rw [higgsPart,higgsPart,P.H.glue i k x hi hk,map_smul]
    exact smul_comm _ _ _

def contraction (P : HiggsData J) (V : TangentField j) : Sec J := by
  refine ⟨fun i z => V.v i z • higgsPart P i z,?_,?_,?_⟩
  · intro i z hz
    dsimp only
    rw [(q_form P).1 i z hz,smul_zero]
  · intro i z hz l
    simp only [map_smul,smul_eq_mul]
    exact (V.smooth i z hz).mul ((q_form P).2.1 i z hz l)
  · intro i k x hi hk
    dsimp only
    rw [(q_form P).2.2 i k x hi hk,map_smul,one_smul,smul_smul]
    change (V.v i (j.e i x) * j.jac i k x) • _ = _
    rw [mul_comm,V.law i k x hi hk]

def adjSec (P : HiggsData J) (s : Sec J) : Sec J :=
  ⟨dagger P s.val,dag_mem P s (fun _ => star_one _)⟩

def bracketLin (L : Type*) [LieRing L] [LieAlgebra ℂ L] :
    L →ₗ[ℂ] L →ₗ[ℂ] L := LinearMap.mk₂ ℂ (fun x y : L => ⁅x,y⁆)
      (fun x y z => add_lie x y z) (fun a x y => smul_lie a x y)
      (fun x y z => lie_add x y z) (fun a x y => lie_smul a x y)

theorem mixedBracket (s : Sec J) (v : Hol J) :
    (fun i z => ⁅s.val i z,v.val i z⁆) ∈ forms J id := by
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
      one_smul,lie_smul,J.bracket i k x hi hk]

theorem barBracketHol (P : HiggsData J) (i : ι) (z : ℂ)
    (hz : z ∈ (j.e i).target) {f : ℂ → L} {a : L} (h : DbarAt f z a) :
    DbarAt (fun w => ⁅f w,higgsPart P i w⁆) z ⁅a,higgsPart P i z⁆ := by
  intro l
  let B : L →ₗ[ℂ] L →ₗ[ℂ] ℂ :=
    (LinearMap.llcomp ℂ L L ℂ l).comp (bracketLin L)
  have hq : HolAt (higgsPart P i) z := by
    intro l
    simp only [higgsPart,map_smul,smul_eq_mul]
    exact (P.H.hol i z hz l).const_mul _
  exact DbarAt.pair B h hq

/-- The pure complex-gauge part of a semiharmonic orbit vector is zero. -/
theorem pure_gauge [T2Space X] [CompactSpace X]
    (P : HiggsData J) (β : Bar J) (ψ : Hol J) (V : TangentField j) (s : Sec J)
    (hs : ∀ i z, z ∈ (j.e i).target →
      ChernAt P i (β.val i) z ⁅adjointPart P i z,ψ.val i z⁆ ∧
      DbarAt (s.val i) z (β.val i z - ⁅adjointPart P i z,(contraction P V).val i z⁆) ∧
      ChernAt P i ((contraction P V).val i) z (ψ.val i z - ⁅higgsPart P i z,s.val i z⁆)) :
    ∀ i z, z ∈ (j.e i).target →
      β.val i z = ⁅adjointPart P i z,(contraction P V).val i z⁆ ∧
      ⁅higgsPart P i z,s.val i z⁆ = 0 := by
  let u := contraction P V
  let p : Hol J := ⟨(dagger P β.val) -
      (fun i z => ⁅(adjSec P u).val i z,higgsPart P i z⁆),
    (forms J id).sub_mem (dag_mem P β (fun a => star_star a))
      (mixedBracket (adjSec P u) ⟨higgsPart P,q_form P⟩)⟩
  let b := fun i z => β.val i z - ⁅adjointPart P i z,u.val i z⁆
  have he : ∀ i z, z ∈ (j.e i).target → b i z = 0 ∧ ⁅higgsPart P i z,s.val i z⁆ = 0 := by
    apply energy P s p b
    intro i z hz
    obtain ⟨hβ,hb,hu⟩ := hs i z hz
    refine ⟨hb,?_,?_⟩
    · change P.dag i z (β.val i z) - ⁅P.dag i z (u.val i z),higgsPart P i z⁆ =
        P.dag i z (β.val i z - ⁅P.dag i z (higgsPart P i z),u.val i z⁆)
      rw [map_sub,dag_bracket P i z hz,dag_square]
    · unfold ChernAt at hβ hu
      have h := barMinus hβ (barBracketHol P i z hz hu)
      rw [dag_bracket P i z hz,adjointPart,dag_square,map_sub,sub_lie] at h
      have he' (x y q : L) : ⁅x,q⁆ - (⁅x,q⁆ - ⁅y,q⁆) = -⁅q,y⁆ := by
        rw [sub_sub_cancel,lie_skew]
      rw [he'] at h
      exact h
  intro i z hz
  exact ⟨sub_eq_zero.mp (he i z hz).1,(he i z hz).2⟩

end ComplexFiberBundle.Geometry.HodgeVariation.LinearizedHodge
end
