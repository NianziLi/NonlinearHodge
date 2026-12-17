import ComplexFiberBundle.Geometry.HodgeVariation.HodgeReductionRate

/-!
The flat linearized curvature and descent modulo global smooth
d_D-exact forms. In the joint quotient the kernel includes motion
of the marking. Its contribution is seen explicitly in orbitExact.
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


/-- The ε-coefficient of curvature for D + εa, D = A + q + q*. -/
def FlatAtFirstOrder (P : HiggsData J) (a : OneForm J) : Prop :=
  ∀ i z, z ∈ (j.e i).target → ∃ b c : L,
    ChernAt P i (a.1.val i) z b ∧ DbarAt (a.2.val i) z c ∧
    b - c + ⁅higgsPart P i z,a.1.val i z⁆ - ⁅adjointPart P i z,a.2.val i z⁆ = 0

private theorem flatCoeff (q r b bb p pp d e : L) (μ ν : ℂ) :
    higgsFactor • (⁅r,p⁆ - (⁅bb,r⁆ + e) + d) -
    higgsFactor • (⁅pp,q⁆ + (⁅q,b⁆ + d) - e) +
    ⁅q,higgsFactor • (b - pp + μ • q)⁆ - ⁅r,higgsFactor • (bb + p - ν • r)⁆ = 0 := by
  simp only [lie_add,lie_sub,lie_smul,lie_self,smul_zero,smul_add,smul_sub,
    ← lie_skew bb r,← lie_skew pp q,smul_neg]
  abel

theorem velocityFlat (w : semiharmonicTriples P) : FlatAtFirstOrder P (velocity w) := by
  intro i z hz
  have hs := recoverSemiharmonic w
  obtain ⟨d,hm,hp⟩ := hs.closed i z hz
  have ha := ChernAt.scale (chernPlus (chernMinus (hs.gauge i z hz)
    (starChern (P:=P) (i:=i) hp)) hm) higgsFactor
  have hb := DbarAt.scale (barMinus (DbarAt.add (gaugeBar w i z hz) hp) hm) higgsFactor
  refine ⟨_,_,ha,hb,?_⟩
  rw [velBar,velHol,map_add,dag_bracket P i z hz,beltramiHiggs,map_smulₛₗ]
  exact flatCoeff _ _ _ _ _ _ _ _ _ _

def Derivative (P : HiggsData J) (s : Sec J) (a : OneForm J) : Prop :=
  ∀ i z, z ∈ (j.e i).target →
    DbarAt (s.val i) z (a.1.val i z - ⁅adjointPart P i z,s.val i z⁆) ∧
    ChernAt P i (s.val i) z (a.2.val i z - ⁅higgsPart P i z,s.val i z⁆)

def exactForms (P : HiggsData J) : Submodule ℂ (OneForm J) where
  carrier := {a | ∃ s : Sec J, Derivative P s a}
  zero_mem' := by
    refine ⟨0,?_⟩
    intro i z _
    change DbarAt (fun _ => (0:L)) z (0 - ⁅_,(0:L)⁆) ∧
      ChernAt P i (fun _ => (0:L)) z (0 - ⁅_,(0:L)⁆)
    unfold ChernAt
    simp only [lie_zero,sub_zero,map_zero]
    exact ⟨DbarAt.zero z,DbarAt.zero z⟩
  add_mem' := by
    rintro a b ⟨s,hs⟩ ⟨t,ht⟩
    refine ⟨s+t,?_⟩
    intro i z hz
    obtain ⟨hs1,hs2⟩ := hs i z hz
    obtain ⟨ht1,ht2⟩ := ht i z hz
    have h := And.intro (DbarAt.add hs1 ht1) (chernPlus hs2 ht2)
    simp only [sub_add_sub_comm,← lie_add] at h
    exact h
  smul_mem' := by
    rintro c a ⟨s,hs⟩
    refine ⟨c • s,?_⟩
    intro i z hz
    obtain ⟨hs1,hs2⟩ := hs i z hz
    have h := And.intro (DbarAt.scale hs1 c) (ChernAt.scale hs2 c)
    simp only [smul_sub,← lie_smul] at h
    exact h

abbrev FlatQuotient (P : HiggsData J) := (OneForm J) ⧸ exactForms P

theorem class_eq_iff (P : HiggsData J) (a b : OneForm J) :
    (exactForms P).mkQ a = (exactForms P).mkQ b ↔ ∃ s : Sec J, Derivative P s (a - b) := by
  have h : (a - b ∈ LinearMap.ker (exactForms P).mkQ) ↔
      (a - b ∈ exactForms P) := by
    rw [Submodule.ker_mkQ]
  rw [LinearMap.mem_ker, map_sub, sub_eq_zero] at h
  exact h

theorem velocitySub (a b : semiharmonicTriples P) :
    velocity (a-b) = velocity a - velocity b := by
  apply form_ext
  intro i z hz
  have hm : beltramiHiggs P (curvePart (a-b)) i z =
      beltramiHiggs P (curvePart a) i z - beltramiHiggs P (curvePart b) i z :=
    sub_smul _ _ _
  change _ = (velocity a).1.val i z - (velocity b).1.val i z ∧
    _ = (velocity a).2.val i z - (velocity b).2.val i z
  rw [velBar,velBar,velBar,velHol,velHol,velHol,hm]
  simp only [Submodule.coe_sub,Prod.fst_sub,Prod.snd_sub,Pi.sub_apply,map_sub,smul_sub,smul_add]
  constructor <;> abel

/-- The primitive on an orbit is globally defined. It absorbs the
infinitesimal coordinate change, not just the vertical gauge. -/
theorem orbitExact [T2Space X] [CompactSpace X] (C : HitchinConnection P D)
    (w : semiharmonicTriples P) (hw : IsJointGauge P (fromSemiharmonic P w)) :
    velocity w ∈ exactForms P := by
  obtain ⟨V,s,h⟩ := hw
  let u := contraction P V
  have hg := pure_gauge P w.val.2.1 w.val.2.2 V s
    (fun i z hz => ⟨(recoverSemiharmonic w).gauge i z hz,(h i z hz).2⟩)
  refine ⟨higgsFactor • (u-adjSec P u),?_⟩
  intro i z hz
  obtain ⟨hb,hs⟩ := hg i z hz
  have hV : ScalarBar (V.v i) z ((curvePart w).v i z) := (h i z hz).1
  have h1 : DbarAt (u.val i) z (beltramiHiggs P (curvePart w) i z) := by
    have hf := barTimesVector hV (C.holomorphic i z hz)
    rw [smul_zero,add_zero] at hf
    exact hf
  have h2 : ChernAt P i (u.val i) z (w.val.2.2.val i z) := by
    have hf : ChernAt P i (u.val i) z (w.val.2.2.val i z - ⁅higgsPart P i z,s.val i z⁆) :=
      (h i z hz).2.2
    rwa [hs,sub_zero] at hf
  have hq : ⁅higgsPart P i z,u.val i z⁆ = 0 := by
    change ⁅higgsPart P i z,V.v i z • higgsPart P i z⁆ = 0
    rw [lie_smul,lie_self,smul_zero]
  have hr : ⁅adjointPart P i z,P.dag i z (u.val i z)⁆ = 0 := by
    have ht := congrArg (P.dag i z) hq
    rw [dag_bracket P i z hz,← lie_skew,map_zero] at ht
    exact neg_eq_zero.mp ht
  change w.val.2.1.val i z = ⁅adjointPart P i z,u.val i z⁆ at hb
  constructor
  · have hb' : DbarAt ((adjSec P u).val i) z (P.dag i z (w.val.2.2.val i z)) := h2
    have h0 := DbarAt.scale (barMinus h1 hb') higgsFactor
    change DbarAt _ z ((velocity w).1.val i z - ⁅adjointPart P i z,
      higgsFactor • (u.val i z - P.dag i z (u.val i z))⁆)
    rw [velBar,lie_smul,lie_sub,hr,sub_zero,← hb,← smul_sub]
    rw [show ∀ x y t : L, x-y+t-x=t-y from by intros; abel]
    exact h0
  · have h0 := ChernAt.scale (chernMinus h2 (starChern (P:=P) (i:=i) h1)) higgsFactor
    change ChernAt P i _ z ((velocity w).2.val i z - ⁅higgsPart P i z,
      higgsFactor • (u.val i z - P.dag i z (u.val i z))⁆)
    rw [velHol,lie_smul,lie_sub,hq,zero_sub,hb,dag_bracket P i z hz,adjointPart,dag_square,
      lie_skew,← smul_sub]
    rw [show ∀ x y t : L, x+y-t-x=y-t from by intros; abel]
    exact h0

theorem descent [T2Space X] [CompactSpace X] (C : HitchinConnection P D)
    (a b : semiharmonicTriples P) (h : tangentClass C a = tangentClass C b) :
    (exactForms P).mkQ (velocity a) = (exactForms P).mkQ (velocity b) := by
  have h0 : jointClass P a = jointClass P b := congrArg (sliceCoordinates C) h
  have hg : IsJointGauge P (fromSemiharmonic P (a-b)) := by
    exact (sameClass_iff P (fromSemiharmonic P a) (fromSemiharmonic P b)).mp h0
  apply (class_eq_iff P _ _).mpr
  rw [← velocitySub]
  exact orbitExact C _ hg

end ComplexFiberBundle.Geometry.HodgeVariation.LinearizedHodge
end
