import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import ComplexFiberBundle.Geometry.HodgeVariation.SemiharmonicChernSection

/-! Semiharmonic lift with a prescribed Beltrami representative.
Changing the base representative by ∂̄V adds D′(ι_V q) to the
adjoint components. The mixed derivative equation is the curvature
identity in the holomorphic frames of the Hitchin connection. -/

noncomputable section
open Complex LieAlgebra Filter
open scoped ContDiff ComplexConjugate Topology
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open NzLean.VariationNonabelianHodgeStructure.HarmonicAdjointSwap
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift.HiggsData
open ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault

namespace ComplexFiberBundle.Geometry.HodgeVariation.LinearizedHodge
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {X ι : Type*} [TopologicalSpace X] {j : CurveAtlas X ι}
  {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
  {J : AdjointFrames j L} {P : HiggsData J} {D₀ : PrincipalJet J}

private lemma barred_iff {f : ℂ → ℂ} {z a : ℂ} {D : ℂ →L[ℝ] ℂ}
    (h : HasFDerivAt f D z) :
    ScalarBar (fun w => conj (f w)) z (conj a) ↔ D I = -I * (D 1 - 2*a) := by
  have hc := Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp z h
  constructor
  · rintro ⟨B,hB,e⟩
    rw [hB.unique hc] at e
    change conj (D I) = I * (conj (D 1) - 2 * conj a) at e
    simpa only [map_mul,map_sub,map_ofNat,conj_I,starRingEnd_self_apply] using
      congrArg (starRingEnd ℂ) e
  · intro e
    refine ⟨_,hc,?_⟩
    change conj (D I) = I * (conj (D 1) - 2 * conj a)
    rw [e, map_mul,map_neg,conj_I,neg_neg,map_sub,map_mul,map_ofNat]

private lemma directional_values {f : ℂ → ℂ} {z a b : ℂ}
    (ha : ScalarBar f z a) (hb : ScalarBar (fun w => conj (f w)) z (conj b)) :
    fderiv ℝ f z 1 = b + a ∧ fderiv ℝ f z I = I * (b - a) := by
  obtain ⟨D,hD,hd⟩ := ha
  have h := (barred_iff hD).mp hb
  have h' : D 1 = b + a := by
    apply mul_left_cancel₀ I_ne_zero
    have eq := hd.symm.trans h
    linear_combination eq / 2
  rw [hD.fderiv,hd,h']
  exact ⟨rfl,by ring⟩

/-- Symmetry of the real Hessian identifies the two orders of the
ordinary Dolbeault derivatives. -/
private lemma commute_scalar {f g h : ℂ → ℂ} {z a : ℂ}
    (hf : ContDiffAt ℝ ∞ f z) (hg : DifferentiableAt ℝ g z)
    (h₁ : ∀ᶠ w in 𝓝 z, ScalarBar f w (g w))
    (h₂ : ∀ᶠ w in 𝓝 z, ScalarBar (fun x => conj (f x)) w (conj (h w)))
    (h₃ : ScalarBar h z a) :
    ScalarBar (fun w => conj (g w)) z (conj a) := by
  let D := fderiv ℝ (fderiv ℝ f) z
  have H : HasFDerivAt (fderiv ℝ f) D z :=
    ((hf.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero).hasFDerivAt
  have H' (v : ℂ) : HasFDerivAt (fun w => fderiv ℝ f w v)
      ((ContinuousLinearMap.apply ℝ ℂ v).comp D) z :=
    (ContinuousLinearMap.apply ℝ ℂ v).hasFDerivAt.comp z H
  obtain ⟨A,hA,e⟩ := h₃
  have hg' := hg.hasFDerivAt
  have hx : D I 1 = A I + fderiv ℝ g z I := by
    have hu := (H' 1).unique ((hA.add hg').congr_of_eventuallyEq (by
      filter_upwards [h₁,h₂] with w hw hw'
      exact (directional_values hw hw').1))
    exact congrArg (fun B : ℂ →L[ℝ] ℂ => B I) hu
  have hy : D 1 I = I * (A 1 - fderiv ℝ g z 1) := by
    have hu := (H' I).unique (((hA.sub hg').const_mul I).congr_of_eventuallyEq (by
      filter_upwards [h₁,h₂] with w hw hw'
      exact (directional_values hw hw').2))
    exact congrArg (fun B : ℂ →L[ℝ] ℂ => B 1) hu
  have hs : D I 1 = D 1 I := (hf.isSymmSndFDerivAt (by simp)).eq I 1
  rw [hx,hy,e] at hs
  apply (barred_iff hg').mpr
  linear_combination hs

omit [FiniteDimensional ℂ L] in
private lemma sum_bar {κ : Type*} (s : Finset κ) (f : κ → ℂ → L) (z : ℂ)
    (d : κ → L) (h : ∀ k, DbarAt (f k) z (d k)) :
    DbarAt (fun w => ∑ k ∈ s, f k w) z (∑ k ∈ s, d k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (DbarAt.zero (L := L) z)
  | @insert k s hk ih =>
    simp only [Finset.sum_insert hk]
    exact DbarAt.add (h k) ih

private lemma exists_bar {f : ℂ → L} {z : ℂ}
    (hf : ∀ l : L →ₗ[ℂ] ℂ, ContDiffAt ℝ ∞ (fun w => l (f w)) z) :
    ∃ a, DbarAt f z a := by
  let e := Module.finBasis ℂ L
  let g k w := e.coord k (f w)
  have hex (k) : ∃ a, ScalarBar (g k) z a := by
    let D := fderiv ℝ (g k) z
    refine ⟨(D 1 + I * D I)/2,D,((hf (e.coord k)).differentiableAt (by simp)).hasFDerivAt,?_⟩
    linear_combination (D I)*I_mul_I
  choose d hd using hex
  have hk (k) : DbarAt (fun w => g k w • e k) z (d k • e k) := by
    have hc : DbarAt (fun _ => e k) z 0 := by
      intro l
      rw [map_zero]
      exact ScalarBar.fixed _ _
    simpa only [smul_zero,add_zero] using barTimesVector (hd k) hc
  have hu := sum_bar Finset.univ (fun k w => g k w • e k) z (fun k => d k • e k) hk
  rw [show (fun w => ∑ k, g k w • e k) = f from funext fun w => e.sum_repr (f w)] at hu
  exact ⟨_,hu⟩

private lemma derivative_bracket {f g : ℂ → L} {z : ℂ} {a b : L}
    (hf : DbarAt f z a) (hg : DbarAt g z b) :
    DbarAt (fun w => ⁅f w,g w⁆) z (⁅a,g z⁆ + ⁅f z,b⁆) := by
  let e := Module.finBasis ℂ L
  have hk (k) : DbarAt (fun w => e.coord k (g w) • ⁅f w,e k⁆) z
      (e.coord k b • ⁅f z,e k⁆ + e.coord k (g z) • ⁅a,e k⁆) :=
    barTimesVector (hg (e.coord k)) (fun l => hf (l.comp ((bracketLin L).flip (e k))))
  have hu := sum_bar Finset.univ (fun k w => e.coord k (g w) • ⁅f w,e k⁆) z
    (fun k => e.coord k b • ⁅f z,e k⁆ + e.coord k (g z) • ⁅a,e k⁆) hk
  have repr (v : L) : (∑ i, e.coord i v • e i) = v := e.sum_repr v
  simp only [Finset.sum_add_distrib,← lie_smul,← lie_sum,repr] at hu
  rwa [add_comm] at hu

private lemma commute_chern (C : HitchinConnection P D₀) (u : Sec J)
    (p : Hol J) (hp : ∀ i z, z ∈ (j.e i).target → ChernAt P i (u.val i) z (p.val i z))
    (g : Bar J) (hg : ∀ i z, z ∈ (j.e i).target → DbarAt (u.val i) z (g.val i z))
    (i : ι) (z : ℂ) (hz : z ∈ (j.e i).target) :
    ∃ d : L, ChernAt P i (g.val i) z d ∧
      DbarAt (p.val i) z (⁅⁅higgsPart P i z,adjointPart P i z⁆,u.val i z⁆ + d) := by
  obtain ⟨a,ha⟩ := exists_bar (p.property.2.1 i z hz)
  let κ := ⁅⁅higgsPart P i z,adjointPart P i z⁆,u.val i z⁆
  refine ⟨a-κ,?_,by rw [add_sub_cancel]; exact ha⟩
  apply (chern_in_frame C i z hz _ _).mpr
  have hr := barMinus ha (derivative_bracket (C.curvature i z hz) (hg i z hz))
  rw [sub_add_eq_sub_sub] at hr
  have hnear : ∀ᶠ w in 𝓝 z, w ∈ (j.e i).target := (j.e i).open_target.mem_nhds hz
  intro l
  exact commute_scalar (f := fun w => l (u.val i w)) (g := fun w => l (g.val i w))
    (h := fun w => l (p.val i w - ⁅C.A i w,u.val i w⁆))
    (u.property.2.1 i z hz l) ((g.property.2.1 i z hz l).differentiableAt (by simp))
    (hnear.mono fun w hw => hg i w hw l)
    (hnear.mono fun w hw => (chern_in_frame C i w hw _ _).mp (hp i w hw) l)
    (hr l)

/-- The component [q*,u] of D′u in degree (0,1). -/
private def correctionBar (P : HiggsData J) (u : Sec J) : Bar J :=
  barStar P (⟨fun i z => ⁅(adjSec P u).val i z,higgsPart P i z⁆,
    mixedBracket (adjSec P u) ⟨higgsPart P,q_form P⟩⟩ : Hol J)

private lemma correctionBar_apply (P : HiggsData J) (u : Sec J) (i : ι) (z : ℂ)
    (hz : z ∈ (j.e i).target) :
    (correctionBar P u).val i z = ⁅adjointPart P i z,u.val i z⁆ := by
  change P.dag i z ⁅P.dag i z (u.val i z),higgsPart P i z⁆ = _
  rw [dag_bracket P i z hz,dag_square]; rfl

private lemma correction_gauge (P : HiggsData J) (u : Sec J) (p : Hol J)
    (i : ι) (z : ℂ) (hz : z ∈ (j.e i).target)
    (hp : ChernAt P i (u.val i) z (p.val i z)) :
    ChernAt P i ((correctionBar P u).val i) z ⁅adjointPart P i z,p.val i z⁆ := by
  unfold ChernAt
  change DbarAt (fun w => P.dag i w (P.dag i w ⁅P.dag i w (u.val i w),higgsPart P i w⁆)) z _
  simp only [dag_square,dag_bracket P i z hz,adjointPart]
  exact barBracketHol P i z hz hp

private lemma representative_field {m μ : BeltramiRep j} (h : classOf m = classOf μ) :
    ∃ V : TangentField j, ∀ i z, z ∈ (j.e i).target →
      ScalarBar (V.v i) z (μ.v i z - m.v i z) := by
  have eq : (baseChanges j).mkQ (baseForm m) = (baseChanges j).mkQ (baseForm μ) :=
    congrArg (baseEquiv j) h
  have e : baseForm μ - baseForm m ∈ LinearMap.ker (baseChanges j).mkQ := by
    rw [LinearMap.mem_ker,map_sub,eq,sub_self]
  rw [Submodule.ker_mkQ] at e
  exact e

private lemma contraction_derivative (C : HitchinConnection P D₀) {m μ : BeltramiRep j}
    {V : TangentField j}
    (hV : ∀ i z, z ∈ (j.e i).target → ScalarBar (V.v i) z (μ.v i z - m.v i z))
    (i : ι) (z : ℂ) (hz : z ∈ (j.e i).target) :
    DbarAt ((contraction P V).val i) z ((moving P μ - moving P m).val i z) := by
  have h := barTimesVector (hV i z hz) (C.holomorphic i z hz)
  rw [smul_zero,add_zero,sub_smul] at h
  exact h

private lemma shifted_semiharmonic (C : HitchinConnection P D₀)
    {m μ : BeltramiRep j} {β : Bar J} {ψ : Hol J} (ha : Semiharmonic P m β ψ)
    {V : TangentField j}
    (hV : ∀ i z, z ∈ (j.e i).target → ScalarBar (V.v i) z (μ.v i z - m.v i z))
    (p : Hol J) (hp : ∀ i z, z ∈ (j.e i).target →
      ChernAt P i ((contraction P V).val i) z (p.val i z)) :
    Semiharmonic P μ (β + correctionBar P (contraction P V)) (ψ + p) := by
  let u := contraction P V
  let b := correctionBar P u
  constructor
  · intro i z hz
    obtain ⟨a,he,ha'⟩ := ha.closed i z hz
    obtain ⟨d,hg,hd⟩ := commute_chern C u p hp (moving P μ - moving P m)
      (contraction_derivative C hV) i z hz
    have hm : ChernAt P i (beltramiHiggs P μ i) z (d+a) := by
      have k := chernPlus hg he
      change ChernAt P i (fun w => beltramiHiggs P μ i w - beltramiHiggs P m i w +
          beltramiHiggs P m i w) z (d+a) at k
      simpa only [sub_add_cancel] using k
    refine ⟨d+a,hm,?_⟩
    have h0 : ⁅higgsPart P i z,u.val i z⁆ = 0 := by
      change ⁅higgsPart P i z,V.v i z • higgsPart P i z⁆ = 0
      rw [lie_smul,lie_self,smul_zero]
    rw [lie_lie,h0,lie_zero,sub_zero,← correctionBar_apply P u i z hz] at hd
    change DbarAt (fun w => ψ.val i w + p.val i w) z
      (⁅higgsPart P i z,β.val i z + b.val i z⁆ + (d+a))
    rw [lie_add]
    convert DbarAt.add ha' hd using 1
    dsimp only [b]
    abel
  · intro i z hz
    change ChernAt P i (fun w => β.val i w + b.val i w) z
      ⁅adjointPart P i z,ψ.val i z + p.val i z⁆
    rw [lie_add]
    exact chernPlus (ha.gauge i z hz) (correction_gauge P u p i z hz (hp i z hz))

private lemma shifted_class (C : HitchinConnection P D₀)
    {m μ : BeltramiRep j} {β : Bar J} {ψ : Hol J} (ha : Semiharmonic P m β ψ)
    {V : TangentField j}
    (hV : ∀ i z, z ∈ (j.e i).target → ScalarBar (V.v i) z (μ.v i z - m.v i z))
    (p : Hol J) (hp : ∀ i z, z ∈ (j.e i).target →
      ChernAt P i ((contraction P V).val i) z (p.val i z)) :
    tangentClass C (representative (shifted_semiharmonic C ha hV p hp)) =
      tangentClass C (representative ha) := by
  let ha' := shifted_semiharmonic C ha hV p hp
  apply sliceCoordinates_injective C
  rw [sliceCoordinates_class,sliceCoordinates_class]
  apply (sameClass_iff P (fromSemiharmonic P (representative ha'))
    (fromSemiharmonic P (representative ha))).mpr
  refine ⟨V,0,?_⟩
  intro i z hz
  refine ⟨hV i z hz,?_,?_⟩
  · change DbarAt (fun _ => (0 : L)) z
      (β.val i z + (correctionBar P (contraction P V)).val i z - β.val i z -
        ⁅adjointPart P i z,(contraction P V).val i z⁆)
    rw [add_sub_cancel_left,correctionBar_apply _ _ _ _ hz,sub_self]
    exact DbarAt.zero z
  · change ChernAt P i ((contraction P V).val i) z
      (ψ.val i z + p.val i z - ψ.val i z - ⁅higgsPart P i z,0⁆)
    rw [add_sub_cancel_left,lie_zero,sub_zero]
    exact hp i z hz

/-- Any representative of the projected real tangent class can be
prescribed as the base component of a semiharmonic triple. -/
theorem prescribedBeltrami (C : HitchinConnection P D₀) (x : SemiharmonicTangent C)
    (μ : BeltramiRep j) (h : forgetCurve C x = classOf μ) :
    ∃ (β : Bar J) (ψ : Hol J) (hs : Semiharmonic P μ β ψ),
      tangentClass C (representative hs) = x := by
  obtain ⟨a,rfl⟩ := tangentClass_surjective C x
  rw [forgetCurve_class] at h
  obtain ⟨V,hV⟩ := representative_field h
  obtain ⟨p,hp⟩ := chernSection P (contraction P V)
  have ha := recoverSemiharmonic a
  exact ⟨_,_,shifted_semiharmonic C ha hV p hp,shifted_class C ha hV p hp⟩

end ComplexFiberBundle.Geometry.HodgeVariation.LinearizedHodge
end
