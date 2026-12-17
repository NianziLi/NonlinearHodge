import ComplexFiberBundle.Geometry.HodgeVariation.SemiharmonicGauge

/-!
Tangent of the associated connection, on the fixed marked bundle.
The two entries of a one-form are ordered (bar,z). Differentiating
the type equation determines the missing bar component of δΦ, and
differentiation of metric compatibility gives
δA_z + (δA_bar)* = ∂ₐs, where s = h⁻¹δh. For the adjoint we use
δ(v*) = (δv)* + [v*,s], the coefficient of ε in
(1−εs)(v*+ε(δv)*)(1+εs).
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

theorem recoverSemiharmonic (a : semiharmonicTriples P) :
    Semiharmonic P (curvePart a) a.val.2.1 a.val.2.2 := by
  obtain ⟨m, b, p, h, e⟩ := a.property
  have he : a = representative h := Subtype.ext e
  rw [he]
  exact h

abbrev OneForm (J : AdjointFrames j L) := Bar J × Hol J

def moving (P : HiggsData J) (m : BeltramiRep j) : Bar J := by
  refine ⟨beltramiHiggs P m,?_,?_,?_⟩
  · intro i z hz
    rw [beltramiHiggs,(q_form P).1 i z hz,smul_zero]
  · intro i z hz l
    simp only [beltramiHiggs,map_smul,smul_eq_mul]
    exact (m.smooth i z hz).mul ((q_form P).2.1 i z hz l)
  · intro i k x hi hk
    rw [beltramiHiggs,beltramiHiggs,(q_form P).2.2 i k x hi hk,map_smul,smul_smul,smul_smul]
    change (m.v i (j.e i x) * j.jac i k x) • _ = _
    rw [mul_comm,m.law i k x hi hk]
    rfl

def holStar (P : HiggsData J) (a : Bar J) : Hol J :=
  ⟨dagger P a.val,dag_mem P a (fun x => star_star x)⟩
def barStar (P : HiggsData J) (a : Hol J) : Bar J :=
  ⟨dagger P a.val,dag_mem P a (fun _ => rfl)⟩

theorem starFactor : starRingEnd ℂ higgsFactor = -higgsFactor := by
  simp [higgsFactor,show (2:ℂ) = 1+1 from one_add_one_eq_two.symm]

theorem chernMinus {i : ι} {f g : ℂ → L} {z : ℂ} {a b : L}
    (hf : ChernAt P i f z a) (hg : ChernAt P i g z b) :
    ChernAt P i (fun w => f w - g w) z (a - b) := by
  unfold ChernAt at hf hg ⊢
  simp only [map_sub]
  exact barMinus hf hg

theorem chernPlus {i : ι} {f g : ℂ → L} {z : ℂ} {a b : L}
    (hf : ChernAt P i f z a) (hg : ChernAt P i g z b) :
    ChernAt P i (fun w => f w + g w) z (a + b) := by
  unfold ChernAt at hf hg ⊢
  simp only [map_add]
  exact DbarAt.add hf hg

theorem chernUnique (P : HiggsData J) {i : ι} {f : ℂ → L} {z : ℂ} {a b : L}
    (ha : ChernAt P i f z a) (hb : ChernAt P i f z b) : a = b :=
  (P.dag i z).injective (dbarUnique P ha hb)

theorem starChern {i : ι} {f : ℂ → L} {z : ℂ} {a : L}
    (h : DbarAt f z a) :
    ChernAt P i (fun t => P.dag i t (f t)) z (P.dag i z a) := by
  unfold ChernAt
  simpa only [dag_square]

def velocity (w : semiharmonicTriples P) : OneForm J :=
  (higgsFactor • (w.val.2.1 - barStar P w.val.2.2 + moving P (curvePart w)),
   higgsFactor • (holStar P w.val.2.1 + w.val.2.2 - holStar P (moving P (curvePart w))))

/-- The first-order equations in a holomorphic principal frame.
p is the covariant derivative of the Hermitian reduction velocity s.
d and e are the two curvature derivatives. The two bracket terms are
the derivative of [q,q*]. The initially zero opposite-type entries of
q and q* contribute only at second order to this bracket. -/
structure ReductionVariation (w : semiharmonicTriples P) where
  s : Sec J
  p : Hol J
  hermitian : ∀ i z, P.dag i z (s.val i z) = s.val i z
  metric : ∀ i z, z ∈ (j.e i).target → ChernAt P i (s.val i) z (p.val i z)
  curvature : ∀ i z, z ∈ (j.e i).target → ∃ d e : L,
    ChernAt P i (fun t => higgsFactor • w.val.2.1.val i t) z d ∧
    DbarAt (fun t => higgsFactor • P.dag i t (w.val.2.1.val i t) + p.val i t) z e ∧
    d - e + ⁅higgsFactor • w.val.2.2.val i z,adjointPart P i z⁆ +
      ⁅higgsPart P i z,P.dag i z (higgsFactor • w.val.2.2.val i z) + ⁅adjointPart P i z,s.val i z⁆⁆ = 0

theorem gaugeBar (w : semiharmonicTriples P) (i : ι) (z : ℂ) (hz : z ∈ (j.e i).target) :
    DbarAt (fun t => P.dag i t (w.val.2.1.val i t)) z
      ⁅P.dag i z (w.val.2.2.val i z),higgsPart P i z⁆ := by
  have h := (recoverSemiharmonic w).gauge i z hz
  unfold ChernAt at h
  rw [dag_bracket P i z hz,adjointPart,dag_square] at h
  exact h

private theorem curvatureTerms (a b c d x y : L) :
    higgsFactor • ⁅a,b⁆ - x + ⁅higgsFactor • b,a⁆ +
        ⁅c,(-higgsFactor) • d + ⁅a,y⁆⁆ = 0 ↔
      x - higgsFactor • ⁅d,c⁆ = ⁅c,⁅a,y⁆⁆ := by
  rw [lie_add,smul_lie,lie_smul,neg_smul,← lie_skew b a,← lie_skew c d,smul_neg,smul_neg]
  constructor <;> intro h
  · rw [← sub_eq_zero]
    exact (show x - higgsFactor • ⁅d,c⁆ - ⁅c,⁅a,y⁆⁆ = -(higgsFactor • ⁅a,b⁆ - x + -(higgsFactor • ⁅a,b⁆) + (- -(higgsFactor • ⁅d,c⁆) + ⁅c,⁅a,y⁆⁆)) from by abel).trans (by rw [h,neg_zero])
  · rw [sub_eq_iff_eq_add.mp h]
    abel

/-- Every semiharmonic representative lifts through the linearized
Hitchin equations with the given reduction kept fixed. -/
def fixedReduction (w : semiharmonicTriples P) : ReductionVariation w where
  s := 0
  p := 0
  hermitian i z := map_zero _
  metric i z _ := by
    change ChernAt P i (fun _ => (0:L)) z 0
    unfold ChernAt
    simp only [map_zero]
    exact DbarAt.zero z
  curvature i z hz := by
    have h := ChernAt.scale ((recoverSemiharmonic w).gauge i z hz) higgsFactor
    have k := DbarAt.scale (gaugeBar w i z hz) higgsFactor
    refine ⟨_,_,h, DbarAt.add k (DbarAt.zero z),?_⟩
    change _ - (_ + (0:L)) + _ + ⁅_,_ + ⁅_,(0:L)⁆⁆ = 0
    rw [map_smulₛₗ,starFactor,curvatureTerms,lie_zero,lie_zero,add_zero,sub_self]

theorem reductionInvisible [T2Space X] [CompactSpace X]
    {w : semiharmonicTriples P} (R : ReductionVariation w) (i : ι) (z : ℂ) (hz : z ∈ (j.e i).target) :
    R.p.val i z = 0 ∧ ⁅adjointPart P i z,R.s.val i z⁆ = 0 := by
  have hv : ∀ i z, z ∈ (j.e i).target →
      dagger P R.p.val i z = 0 ∧ ⁅higgsPart P i z,R.s.val i z⁆ = 0 := by
    apply energy P R.s R.p (dagger P R.p.val)
    intro k t ht
    have h := R.metric k t ht
    unfold ChernAt at h
    simp only [R.hermitian] at h
    refine ⟨h,(dag_square P k t _).symm,?_⟩
    obtain ⟨d,e,hd,he,hcur⟩ := R.curvature k t ht
    rw [chernUnique P hd (ChernAt.scale ((recoverSemiharmonic w).gauge k t ht) higgsFactor),
      map_smulₛₗ,starFactor,curvatureTerms] at hcur
    have hb := barMinus he (DbarAt.scale (gaugeBar w k t ht) higgsFactor)
    simp only [add_sub_cancel_left,hcur] at hb
    rw [dag_bracket P k t ht,R.hermitian,← lie_skew (R.s.val k t),lie_neg,neg_neg]
    exact hb
  obtain ⟨ha,hb⟩ := hv i z hz
  have hc := congrArg (P.dag i z) hb
  rw [dag_bracket P i z hz,R.hermitian,map_zero,← lie_skew] at hc
  exact ⟨(P.dag i z).injective (ha.trans (map_zero _).symm),neg_eq_zero.mp hc⟩

/-- First variation of the associated connection A + q + q* in the fixed
marking. The variable y is the bar part of the full variation of Φ.
The first equation is the linearized type condition for Φ. -/
def FirstVariation (w : semiharmonicTriples P) (a : OneForm J) : Prop :=
  ∃ R : ReductionVariation w, ∀ i z, z ∈ (j.e i).target → ∃ y : L,
    (-Complex.I) • y + (curvePart w).v i z • fullHiggs P i z = Complex.I • y ∧
    a.1.val i z = higgsFactor • w.val.2.1.val i z + higgsFactor • y +
      P.dag i z (higgsFactor • w.val.2.2.val i z) + ⁅adjointPart P i z,R.s.val i z⁆ ∧
    a.2.val i z = -(P.dag i z (higgsFactor • w.val.2.1.val i z)) + R.p.val i z +
      higgsFactor • w.val.2.2.val i z + P.dag i z (higgsFactor • y)

theorem form_ext {a b : OneForm J} (h : ∀ i z, z ∈ (j.e i).target →
    a.1.val i z = b.1.val i z ∧ a.2.val i z = b.2.val i z) : a = b := by
  apply Prod.ext
  · apply Subtype.ext
    funext i z
    by_cases hz : z ∈ (j.e i).target
    · exact (h i z hz).1
    · rw [a.1.property.1 i z hz,b.1.property.1 i z hz]
  · apply Subtype.ext
    funext i z
    by_cases hz : z ∈ (j.e i).target
    · exact (h i z hz).2
    · rw [a.2.property.1 i z hz,b.2.property.1 i z hz]

theorem velBar (w : semiharmonicTriples P) (i : ι) (z : ℂ) :
    (velocity w).1.val i z = higgsFactor • (w.val.2.1.val i z - P.dag i z (w.val.2.2.val i z) +
      beltramiHiggs P (curvePart w) i z) := rfl
theorem velHol (w : semiharmonicTriples P) (i : ι) (z : ℂ) :
    (velocity w).2.val i z = higgsFactor • (P.dag i z (w.val.2.1.val i z) + w.val.2.2.val i z -
      P.dag i z (beltramiHiggs P (curvePart w) i z)) := rfl

theorem fixed_first (w : semiharmonicTriples P) : FirstVariation w (velocity w) := by
  refine ⟨fixedReduction w, ?_⟩
  intro i z hz
  refine ⟨_,(type_variation_iff P (curvePart w) i z _).mpr rfl,?_,?_⟩
  · rw [velBar,map_smulₛₗ,starFactor,neg_smul,smul_add,smul_sub]
    change _ = _ + ⁅_,(0:L)⁆
    rw [lie_zero]
    abel
  · rw [velHol,map_smulₛₗ,map_smulₛₗ,starFactor,neg_smul,neg_smul,smul_sub,smul_add]
    change _ = _ + (0:L) + _ + _
    abel

/-- No choice of a differentiable family or of reduction velocity is
required. The relation of first variations is single-valued and total. -/
theorem first_iff [T2Space X] [CompactSpace X] (w : semiharmonicTriples P) (a : OneForm J) :
    FirstVariation w a ↔ a = velocity w := by
  constructor
  · rintro ⟨R,h⟩
    apply form_ext
    intro i z hz
    obtain ⟨y,hy,hb,ha⟩ := h i z hz
    obtain ⟨hp,hs⟩ := reductionInvisible R i z hz
    rw [(type_variation_iff P (curvePart w) i z _).mp hy] at hb ha
    rw [hb,ha,velBar,velHol,hs,hp]
    simp only [map_smulₛₗ,starFactor,neg_smul,smul_sub,smul_add]
    constructor <;> abel
  · rintro rfl
    exact fixed_first w

end ComplexFiberBundle.Geometry.HodgeVariation.LinearizedHodge
end
