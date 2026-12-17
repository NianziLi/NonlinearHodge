import ComplexFiberBundle.Geometry.HodgeVariation.SignedStationaryRotation
import ComplexFiberBundle.Geometry.HodgeVariation.FlatGermMonodromy
noncomputable section
open Complex LieAlgebra
open scoped Manifold ContDiff Topology ComplexConjugate
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open NzLean.VariationNonabelianHodgeStructure.HarmonicAdjointSwap
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift.HiggsData
open ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault
open ComplexFiberBundle.Geometry.HodgeVariation.RotatedVerticalRepresentative
open ComplexFiberBundle.Geometry.HodgeVariation.FiberRotationOnHarmonicClasses
open ComplexFiberBundle.Geometry.HodgeVariation.LinearizedHodge
open ComplexFiberBundle.Geometry.Energy.VerticalHarmonic

namespace ComplexFiberBundle.Geometry.HodgeVariation.SectionResidue
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {X ι : Type*} [TopologicalSpace X] {j : CurveAtlas X ι}
  {L : Type*} [LieRing L] [LieAlgebra ℂ L] {J : AdjointFrames j L}
  [FiniteDimensional ℂ L] {P : HiggsData J} {D : PrincipalJet J}


private theorem velocity_real (w : semiharmonicTriples P) (r : ℝ) :
    velocity ((r:ℂ) • w) = (r:ℂ) • velocity w := by
  apply form_ext
  intro i z _
  have hm : beltramiHiggs P (curvePart ((r:ℂ) • w)) i z =
      (r:ℂ) • beltramiHiggs P (curvePart w) i z :=
    mul_smul (r:ℂ) _ _
  change _ = (r:ℂ) • (velocity w).1.val i z ∧ _ = (r:ℂ) • (velocity w).2.val i z
  rw [velBar,velBar,velHol,velHol,hm]
  simp only [Submodule.coe_smul_of_tower,Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,
    map_smulₛₗ,Complex.conj_ofReal,smul_sub,smul_add,smul_comm higgsFactor (r:ℂ),and_self]

variable [T2Space X] [CompactSpace X]

theorem signedClass_sub (M : HitchinConnection P D) (x y : SemiharmonicTangent M) :
    signedClass M (x-y) = signedClass M x - signedClass M y := by
  obtain ⟨u,rfl⟩ := tangentClass_surjective M x
  obtain ⟨v,rfl⟩ := tangentClass_surjective M y
  rw [← map_sub,signedClass_rep,signedClass_rep,signedClass_rep,velocitySub]
  change (exactForms (oppositeData P)).mkQ (compactFormEquiv P (velocity u - velocity v)) = _
  rw [map_sub,map_sub]
  rfl

/-- Real derivative on the full semiharmonic tangent with the signed
flat quotient as target. -/
def signedDifferential (M : HitchinConnection P D) :
    SemiharmonicTangent M →ₗ[ℝ] FlatQuotient (oppositeData P) where
  toFun := signedClass M
  map_add' x y := by
    have h := signedClass_sub M (x+y) y
    rw [add_sub_cancel_right] at h
    exact (eq_sub_iff_add_eq.mp h).symm
  map_smul' r x := by
    obtain ⟨u,rfl⟩ := tangentClass_surjective M x
    change signedClass M (r • tangentClass M u) = r • signedClass M (tangentClass M u)
    have he : r • tangentClass M u = (r : ℂ) • tangentClass M u :=
      (IsScalarTower.algebraMap_smul ℂ r (tangentClass M u)).symm
    rw [he,← Complex.coe_smul,← map_smul,signedClass_rep,signedClass_rep,
      velocity_real]
    change (exactForms (oppositeData P)).mkQ (compactFormEquiv P ((r:ℂ) • velocity u)) = _
    rw [map_smulₛₗ,Complex.conj_ofReal,map_smul]
    rfl

/-- Recording the base velocity and the signed character differential
is faithful. The zero-base case follows from the rotation formula
by comparison with two zero lifts. -/
theorem signed_pair_injective (M : HitchinConnection P D) :
    Function.Injective (fun x => (tangentProjection M x,signedDifferential M x)) := by
  intro x y he
  obtain ⟨hp,hs⟩ := Prod.mk.inj he
  have hp' : tangentProjection M (x-y) = 0 := by rw [map_sub,hp,sub_self]
  have hs' : signedClass M (x-y) = 0 := by
    change signedDifferential M (x-y) = 0
    rw [map_sub,hs,sub_self]
  have h₀ : signedClass M 0 = 0 := map_zero (signedDifferential M)
  have h₁ : tangentProjection M 0 = I • (0 : BaseTangent j) := by simp
  obtain ⟨h,hx⟩ := (signed_stationary_rotation M 0 (x-y) 0 hp' h₁ hs' h₀).1
  obtain ⟨_,hy⟩ := (signed_stationary_rotation M 0 0 0 (map_zero _) h₁ h₀ h₀).1
  have eq := (sliceCoordinates_injective M) (hx.trans hy.symm)
  simp only [smul_zero,add_zero] at eq
  exact sub_eq_zero.mp ((smul_eq_zero.mp eq).resolve_left (by norm_num))

end ComplexFiberBundle.Geometry.HodgeVariation.SectionResidue
end


noncomputable section
open Complex LieAlgebra
open scoped Manifold ContDiff Topology ComplexConjugate
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open NzLean.VariationNonabelianHodgeStructure.HarmonicAdjointSwap
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift.HiggsData
open ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault
open ComplexFiberBundle.Geometry.HodgeVariation.RotatedVerticalRepresentative
open ComplexFiberBundle.Geometry.HodgeVariation.FiberRotationOnHarmonicClasses
open ComplexFiberBundle.Geometry.HodgeVariation.LinearizedHodge
open ComplexFiberBundle.Geometry.Energy.VerticalHarmonic


open ComplexFiberBundle.Geometry.HodgeVariation.SectionResidue
open ComplexFiberBundle.Geometry.HodgeVariation

namespace ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation.Connection.Product
open HiggsJets

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {X ι : Type*} [TopologicalSpace X] {j : CurveAtlas X ι}
  {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
  [T2Space X] [CompactSpace X]
  {G Y : Type*} [TopologicalSpace G] [Group G] [IsTopologicalGroup G] [TopologicalSpace Y]
  {n : ℕ} {g₀ : GroupFrame G L n} {Q : Principal g₀ j Y}
  {P : HiggsData Q.adjoint} {D : PrincipalJet Q.adjoint}

theorem signed_vertical (c : HitchinConnection P D) (u : V P) :
    signedDifferential c (verticalMap c u).val =
      (exactForms (oppositeData P)).mkQ (signedRate P u) := by
  have hs := (semiharmonic_at_zero P _ _).mpr (harmonic_pair u)
  have h : verticalRate P u = velocity (RotateSemiharmonicLift.representative hs) := by
    apply form_ext
    intro i z _
    rw [velBar,velHol,curvePart_representative]
    have hM : beltramiHiggs P (zeroBase j) i z = 0 := zero_smul ℂ _
    rw [hM,add_zero,map_zero,sub_zero,add_comm (P.dag i z _)]
    exact ⟨rfl,rfl⟩
  rw [← compact_vertical,h]
  exact signedClass_rep c (RotateSemiharmonicLift.representative hs)

theorem signed_fiber_complex (c : HitchinConnection P D) (u : V P) :
    signedDifferential c (verticalMap c (A P u)).val =
      I • signedDifferential c (verticalMap c u).val := by
  rw [signed_vertical,signed_vertical]
  exact (signed_rotation c u).2

end ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation.Connection.Product
end


noncomputable section
open Set Filter
open scoped Topology
open NonlinearHodge.PaperGeometry.FlatCharts
open ComplexFiberBundle.Geometry.HodgeVariation.ParallelConnectionVariation

namespace ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.GermContinuation

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {G X : Type*} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
  [TopologicalSpace X] {L : LieCharts G}

/-- Parallel transport in the pointwise frames of the horizontal
germs. Composition is by left multiplication on the right torsors. -/
def actualTransport (a : Connection L X) : Transport X G where
  go γ := transport a (.mk γ)
  stationary x := transport_refl a x
  reverse γ := transport_inv a (.mk γ)
  concat γ δ := transport_trans a (.mk γ) (.mk δ)
  homotopy _ _ h := congrArg (transport a) (Quotient.sound h)

theorem character_of_gauge (p : X) (a b : Connection L X) (h : Gauge L X a b) :
    markedCharacter p (actualTransport a) = markedCharacter p (actualTransport b) := by
  obtain ⟨k,hk⟩ := h
  apply Quotient.sound
  refine ⟨(k p)⁻¹,fun γ => ?_⟩
  change transport b (.mk γ) = _ * transport a (.mk γ) * _
  rw [inv_inv,← carry_gauge a k hk (.mk γ),mul_inv_cancel_right]

/-- The actual character read by the marked holonomy differential,
defined on the full quotient by gauge changes of horizontal frames. -/
def markedFlat (p : X) (q : FlatClass L X) : Quotient (characterRelation p G) :=
  Quot.lift (fun a => markedCharacter p (actualTransport a)) (character_of_gauge p) q

theorem markedFlat_at (p : X) (a : Connection L X) :
    markedFlat p (Quot.mk (Gauge L X) a) = markedCharacter p (actualTransport a) := rfl

theorem markedFlat_injective [PathConnectedSpace X] [LocallyPathConnectedSpace X] (p : X) :
    Function.Injective (markedFlat (L := L) p) := by
  intro q r
  induction q using Quot.inductionOn with
  | h a =>
    induction r using Quot.inductionOn with
    | h b =>
      intro e
      have h : markedCharacter p (actualTransport a) = markedCharacter p (actualTransport b) := e
      obtain ⟨k,hk⟩ := Quotient.exact h
      apply Quot.sound
      apply (gauge_iff a b p).mpr
      refine ⟨k⁻¹,fun γ => ?_⟩
      change transport b γ.asHom * k⁻¹ = k⁻¹ * transport a γ.asHom
      generalize γ.asHom = g
      obtain ⟨δ⟩ := g
      change (actualTransport b).go δ * k⁻¹ = k⁻¹ * (actualTransport a).go δ
      rw [hk δ,mul_inv_cancel_right]

end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.GermContinuation
end

noncomputable section
open Complex LieAlgebra
open scoped Manifold ContDiff Topology ComplexConjugate
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open NzLean.VariationNonabelianHodgeStructure.HarmonicAdjointSwap
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift.HiggsData
open ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault
open ComplexFiberBundle.Geometry.HodgeVariation.RotatedVerticalRepresentative
open ComplexFiberBundle.Geometry.HodgeVariation.FiberRotationOnHarmonicClasses
open ComplexFiberBundle.Geometry.HodgeVariation.LinearizedHodge
open ComplexFiberBundle.Geometry.Energy.VerticalHarmonic

namespace ComplexFiberBundle.Geometry.HodgeVariation.SectionResidue
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {X ι : Type*} [TopologicalSpace X] {j : CurveAtlas X ι}
  {L : Type*} [LieRing L] [LieAlgebra ℂ L] {J : AdjointFrames j L}
  [FiniteDimensional ℂ L] {P : HiggsData J} {D : PrincipalJet J}


/-- The opposite Higgs solution carries the full semiharmonic
variation, including its moving curve coefficient. -/
theorem flip_joint {m : BeltramiRep j} {β : Bar J} {ψ : Hol J}
    (h : Semiharmonic P m β ψ) :
    Semiharmonic (oppositeData P) m β (-ψ) := by
  constructor
  · intro i z hz
    obtain ⟨d,hd,hp⟩ := h.closed i z hz
    refine ⟨-d,?_,?_⟩
    · have he : beltramiHiggs (oppositeData P) m i =
          fun w => -beltramiHiggs P m i w := by
        funext w
        rw [beltramiHiggs,beltramiHiggs,higgs_negative,smul_neg]
      rw [he]
      simpa only [neg_one_smul] using! hd.scale (-1)
    · rw [higgs_negative,neg_lie,← neg_add]
      simpa only [neg_one_smul] using! hp.scale (-1)
  · intro i z hz
    change ChernAt (oppositeData P) i (β.val i) z
      ⁅adjointPart (oppositeData P) i z,-ψ.val i z⁆
    rw [dagger_negative,neg_lie,lie_neg,neg_neg]
    exact h.gauge i z hz

def oppositeTriple (w : semiharmonicTriples P) : semiharmonicTriples (oppositeData P) := by
  refine ⟨(w.val.1,w.val.2.1,-w.val.2.2),?_⟩
  obtain ⟨m,b,p,h,hw⟩ := w.property
  rw [hw]
  exact ⟨m,b,-p,flip_joint h,rfl⟩

theorem opposite_velocity (w : semiharmonicTriples P) :
    conjugateForm P (velocity w) = velocity (oppositeTriple w) := by
  apply form_ext
  intro i z _
  change -P.dag i z ((velocity w).2.val i z) = _ ∧ -P.dag i z ((velocity w).1.val i z) = _
  rw [velHol,velBar,velBar,velHol]
  have hm : beltramiHiggs (oppositeData P) (curvePart (oppositeTriple w)) i z =
      -beltramiHiggs P (curvePart w) i z := by
    rw [beltramiHiggs,beltramiHiggs,higgs_negative,smul_neg]
    rfl
  rw [hm]
  change _ = higgsFactor • (w.val.2.1.val i z - P.dag i z (-w.val.2.2.val i z) +
      -beltramiHiggs P (curvePart w) i z) ∧
    _ = higgsFactor • (P.dag i z (w.val.2.1.val i z) + -w.val.2.2.val i z -
      P.dag i z (-beltramiHiggs P (curvePart w) i z))
  simp only [map_smulₛₗ,starFactor,neg_smul,map_add,map_sub,map_neg,neg_neg,dag_square]
  constructor <;> congr 1 <;> abel

theorem signed_variation [T2Space X] [CompactSpace X] (M : HitchinConnection P D)
    (w : semiharmonicTriples P) :
    signedDifferential M (tangentClass M w) =
      (exactForms (oppositeData P)).mkQ (velocity (oppositeTriple w)) := by
  rw [← opposite_velocity]
  exact signedClass_rep M w

end ComplexFiberBundle.Geometry.HodgeVariation.SectionResidue
end


noncomputable section
open Complex LieAlgebra
open scoped Manifold ContDiff Topology ComplexConjugate
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open NzLean.VariationNonabelianHodgeStructure.HarmonicAdjointSwap
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift.HiggsData
open ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault
open ComplexFiberBundle.Geometry.HodgeVariation.RotatedVerticalRepresentative
open ComplexFiberBundle.Geometry.HodgeVariation.FiberRotationOnHarmonicClasses
open ComplexFiberBundle.Geometry.HodgeVariation.LinearizedHodge
open ComplexFiberBundle.Geometry.Energy.VerticalHarmonic

namespace ComplexFiberBundle.Geometry.HodgeVariation.SectionResidue
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {X ι : Type*} [TopologicalSpace X] {j : CurveAtlas X ι}
  {L : Type*} [LieRing L] [LieAlgebra ℂ L] {J : AdjointFrames j L}
  [FiniteDimensional ℂ L] {P : HiggsData J} {D : PrincipalJet J}

open ComplexFiberBundle.Geometry.HodgeVariation.MarkedHolonomyTangent
open ComplexFiberBundle.Geometry.HodgeVariation.ParallelConnectionVariation
open ComplexFiberBundle.Geometry.HodgeVariation.SemiharmonicLiftFlatClass
open ComplexFiberBundle.Geometry.HodgeVariation.SemiharmonicLiftFlatClass.ReducedSurface
open ComplexFiberBundle.Geometry.HodgeVariation.ChernFrameTransfer
open ComplexFiberBundle.Geometry.HodgeVariation.ChernFrameTransfer.MovingReduction
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.GermContinuation
open Filter

variable {p : X} {κ : Type*} {A : ParallelCover X p κ}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V] [FiniteDimensional ℝ V]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [ChartedSpace V G] [LieGroup 𝓘(ℂ,V) ∞ G]
  {K : CompactForm V G} {M : HitchinConnection P D}
  {F : ℝ → Transport X G}

open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts

/-- Test an actual solution path in the comparison with the opposite
Higgs field. Its transport is given in pointwise frames of a connection
representing one fixed class on the marked curve. -/
def InFlatClass {l : LieCharts G} (q : FlatClass l X) (U : Set ℝ)
    (F : ℝ → Transport X G) : Prop :=
  ∀ t ∈ U, ∃ a : Connection l X, Quot.mk (Gauge l X) a = q ∧ actualTransport a = F t

theorem character_constant {l : LieCharts G} {q : FlatClass l X} {U : Set ℝ}
    (hm : InFlatClass q U F) (p : X) (t : ℝ) (ht : t ∈ U) :
    markedCharacter p (F t) = markedFlat p q := by
  obtain ⟨a,hq,hf⟩ := hm t ht
  rw [← hf,← hq]
  rfl

theorem signed_flat_family [IsSemisimple ℂ L] [ConnectedSpace G]
    [T2Space X] [CompactSpace X] [ConnectedSpace X]
    {l : LieCharts G} {q : FlatClass l X}
    (E : Frames V A (F 0) (ofHitchin (oppositeConnection M)))
    (W : HiggsCurve V A F) {R : ReducedSurface V A (F 0) K} (T : JointTriple R)
    (hc : W.HitchinThrough R)
    (U : Set ℝ) (hu : U ∈ 𝓝 (0:ℝ))
    (hreg : ∀ γ : Path p p, ∀ t ∈ U, ContinuousAt (fun r => (F r).go γ) t ∧
      ContDiffAt ℝ ∞ (fun r => chartAt V ((F t).go γ) ((F r).go γ)) t)
    (hF : InFlatClass q U F)
    (ht : R.Semiharmonic T.fields) (he : R.orbit T = R.centerCurve.jointClass W.components) :
    jointProjection W hc = R.lift T.nu.tangent ∧
    (∃ Z : AutomorphismField V A (F 0), W.Moves Z T.fields W.components) ∧
    ∀ Z : AutomorphismField V A (F 0), W.Moves Z T.fields W.components →
      ∀ (H : MetricJet.Germ (oppositeData P)) (w : semiharmonicTriples P),
        MetricJet.Matched E W T Z H (oppositeTriple w) →
          signedDifferential M (tangentClass M w) = 0 := by
  have hf : ∀ t ∈ U, markedCharacter p (F t) = markedCharacter p (F 0) :=
    fun t h => (character_constant hF p t h).trans
      (character_constant hF p 0 (mem_of_mem_nhds hu)).symm
  obtain ⟨h,hy,hh⟩ := constant_family_flat E W T hc U hu hreg hf ht he
  refine ⟨h,hy,fun Z hZ H w hw => ?_⟩
  rw [signed_variation M]
  exact hh Z hZ H (oppositeTriple w) hw

end ComplexFiberBundle.Geometry.HodgeVariation.SectionResidue
end
