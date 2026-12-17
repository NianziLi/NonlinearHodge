import ComplexFiberBundle.Geometry.HodgeVariation.VerticalKillingDensity
import ComplexFiberBundle.Geometry.HodgeVariation.VerticalSymplecticReflection

noncomputable section

open Complex LieAlgebra Filter Set
open scoped ContDiff Topology ComplexConjugate
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open NzLean.VariationNonabelianHodgeStructure.HarmonicAdjointSwap
open ComplexFiberBundle.Geometry.HodgeVariation
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault
open ComplexFiberBundle.Geometry.HodgeVariation.RotatedVerticalRepresentative
open ComplexFiberBundle.Geometry.HodgeVariation.FiberRotationOnHarmonicClasses
open ComplexFiberBundle.Geometry.HodgeVariation.PlanarDolbeault
open ComplexFiberBundle.Geometry.HodgeVariation.CurveStokes
open ComplexFiberBundle.Geometry.Energy.VerticalHarmonic

namespace ComplexFiberBundle.Geometry.HodgeVariation.SignedFiber
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {X ι : Type*} [TopologicalSpace X] {j : CurveAtlas X ι}
  {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
  {J : AdjointFrames j L} {P : HiggsData J} {D : PrincipalJet J}

open LinearizedHodge
open RotateSemiharmonicLift.HiggsData

/-- The two coordinates of an infinitesimal complex gauge change are
a vertical cycle, in the normalization q = Φ/(2i). -/
theorem gauge_from_section (P : HiggsData J) (s : Sec J) :
    ∃ d : cycles P.H, d ∈ gauges P.H ∧
      ∀ i z, z ∈ (j.e i).target → DbarAt (s.val i) z (d.val.1 i z) ∧
        d.val.2 i z = ⁅higgsPart P i z,s.val i z⁆ := by
  obtain ⟨b,hb⟩ := dbarSection s
  let p : Hol J := -⟨_,mixedBracket s ⟨_,q_form P⟩⟩
  have hp (i : ι) (z : ℂ) : p.val i z = ⁅higgsPart P i z,s.val i z⁆ :=
    lie_skew _ _
  have hd : (b.val,p.val) ∈ cycles P.H := by
    refine ⟨b.property,p.property,?_⟩
    intro i z hz
    have h := (barBracketHol P i z hz (hb i z hz)).scale (-1:ℂ)
    change DbarAt (fun w => -⁅s.val i w,higgsPart P i w⁆) z
      (higgsFactor • ⁅P.H.a i z,b.val i z⁆)
    rw [← smul_lie,← lie_skew]
    simpa only [neg_one_smul,higgsPart] using h
  refine ⟨⟨_,hd⟩,⟨s.val,s.property,hb,?_⟩,fun i z hz => ⟨hb i z hz,hp i z⟩⟩
  intro i z
  change p.val i z = _
  rw [hp,higgsPart,smul_lie]

variable (P : HiggsData J) (α : ι → ℂ → L → L)

/-- Change of adjoint frame on a vertical tangent vector, allowing
the infinitesimal gauge correction that returns to a chosen slice. -/
def VerticalReading (u v : Fields ι L) : Prop :=
  ∃ s : Sec J, ∀ i z, z ∈ (j.e i).target →
    DbarAt (s.val i) z (v.1 i z - α i z (u.1 i z)) ∧
    v.2 i z - α i z (u.2 i z) = ⁅higgsPart P i z,s.val i z⁆

theorem vertical_read_cycle (u v : V P) (h : VerticalReading P α u.val v.val) :
    ∃ a : cycles P.H, toCycle P v - a ∈ gauges P.H ∧
      ∀ i z, z ∈ (j.e i).target →
        a.val.1 i z = α i z (u.val.1 i z) ∧ a.val.2 i z = α i z (u.val.2 i z) := by
  obtain ⟨s,hs⟩ := h
  obtain ⟨d,hd,he⟩ := gauge_from_section P s
  refine ⟨toCycle P v - d,by rwa [sub_sub_cancel],?_⟩
  intro i z hz
  obtain ⟨ha,hb⟩ := hs i z hz
  obtain ⟨hc,hf⟩ := he i z hz
  change v.val.1 i z - d.val.1 i z = _ ∧ v.val.2 i z - d.val.2 i z = _
  rw [dbarUnique P hc ha,sub_sub_cancel,hf,← hb,sub_sub_cancel]
  exact ⟨rfl,rfl⟩

theorem vertical_preserved
    (hα : ∀ i z, z ∈ (j.e i).target → ∀ x y,
      P.reduction.pair (α i z x) (α i z y) = P.reduction.pair x y)
    {u v a b : V P} (hu : VerticalReading P α u.val a.val)
    (hv : VerticalReading P α v.val b.val) :
    verticalForm P a b = verticalForm P u v := by
  obtain ⟨A,hA,ha⟩ := vertical_read_cycle P α u a hu
  obtain ⟨B,hB,hb⟩ := vertical_read_cycle P α v b hv
  refine (trace_gauge P hA hB).trans ?_
  change traceClass P A.val B.val = traceClass P u.val v.val
  rw [traceClass,traceClass,← sub_eq_zero,← map_sub,← LinearMap.mem_ker,Submodule.ker_mkQ]
  let ζ : ScalarOneForm j := ⟨0,fun _ _ _ => rfl,fun _ _ _ => contDiffAt_const,
    fun _ _ _ _ _ => (mul_zero _).symm⟩
  refine ⟨ζ,?_⟩
  intro i z hz
  obtain ⟨ha₁,ha₂⟩ := ha i z hz
  obtain ⟨hb₁,hb₂⟩ := hb i z hz
  change traceDensity P A.val B.val i z - traceDensity P u.val v.val i z =
    dbar (fun _ => (0:ℂ)) z
  simp only [traceDensity,ha₁,ha₂,hb₁,hb₂,hα i z hz,sub_self,
    dbar_hol (differentiableAt_const (0:ℂ))]

variable {P} [CompactSpace X] [T2Space X] (M : HitchinConnection P D)

def coefficients (u : semiharmonicTriples P) : Fields ι L :=
  (u.val.2.1.val,u.val.2.2.val)

/-- A representative over the zero Beltrami differential is the actual
vertical harmonic representative. This uses the injective comparison
to the principal tangent, with no uniqueness assumption on a slice. -/
theorem vertical_coordinates (u : V P) (b : semiharmonicTriples P)
    (h : tangentClass M b = (intoKernel M u).val) (hz : b.val.1 = 0) :
    coefficients b = u.val := by
  have hs : Semiharmonic P (zeroBase j) b.val.2.1 b.val.2.2 := by
    obtain ⟨⟨m,hm,hl⟩,p,q,h',he⟩ := b.property
    have em : m = 0 := (congrArg Prod.fst he).symm.trans hz
    subst m
    rw [he]
    exact h'
  have hmem : coefficients b ∈ space P :=
    verticalHarmonic_of_harmonicPair P _ _ ((semiharmonic_at_zero P _ _).mp hs)
  let v : V P := ⟨_,hmem⟩
  have he : v = u := by
    apply (intoKernel M).injective
    apply Subtype.ext
    rw [← h]
    have he' : b = representative hs := by
      apply Subtype.ext
      exact Prod.ext hz rfl
    exact congrArg (tangentClass M) he'.symm
  exact congrArg Subtype.val he

omit [CompactSpace X] [T2Space X] in
/-- A stabilizer over the marked curve has identity base derivative.
Only the equality of the raw Beltrami coefficients is needed. -/
theorem projection_fixed (g : Module.End ℂ (SemiharmonicTangent M))
    (β : SemiharmonicTangent M → semiharmonicTriples P)
    (he : ∀ x, tangentClass M (β x) = x)
    (hb : ∀ x, (β (g x)).val.1 = (β x).val.1) (x : SemiharmonicTangent M) :
    tangentProjection M (g x) = tangentProjection M x := by
  have eq : basePart P (fromSemiharmonic P (β (g x))) =
      basePart P (fromSemiharmonic P (β x)) := Subtype.ext (hb x)
  have h := congrArg (baseChanges j).mkQ eq
  change tangentProjection M (tangentClass M (β (g x))) =
    tangentProjection M (tangentClass M (β x)) at h
  rwa [he,he] at h

/-- The induced action on the actual vertical harmonic representatives. -/
def verticalAction (g : Module.End ℂ (SemiharmonicTangent M))
    (hg : ∀ x, tangentProjection M (g x) = tangentProjection M x) : Module.End ℂ (V P) :=
  let j := (LinearMap.ker (tangentProjection M)).subtype.comp (intoKernel M).toLinearMap
  let h := (g.comp j).codRestrict (LinearMap.ker (tangentProjection M))
    (fun v => (hg (intoKernel M v).val).trans (intoKernel M v).property)
  (intoKernel M).symm.toLinearMap.comp h

theorem vertical_action_eq (g : Module.End ℂ (SemiharmonicTangent M))
    (hg : ∀ x, tangentProjection M (g x) = tangentProjection M x) (v : V P) :
    g (intoKernel M v).val = (intoKernel M (verticalAction M g hg v)).val := by
  unfold verticalAction
  simp only [LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.apply_symm_apply]
  rfl

/-- Reading the stabilizer on normalized representatives determines its
entire vertical action, even when the gauge correction varies with the vector. -/
theorem vertical_action_form (g : Module.End ℂ (SemiharmonicTangent M))
    (hg : ∀ x, tangentProjection M (g x) = tangentProjection M x)
    (β : SemiharmonicTangent M → semiharmonicTriples P)
    (he : ∀ x, tangentClass M (β x) = x)
    (hn : ∀ x, tangentProjection M x = 0 → (β x).val.1 = 0)
    (hα : ∀ i z, z ∈ (j.e i).target → ∀ x y,
      P.reduction.pair (α i z x) (α i z y) = P.reduction.pair x y)
    (hr : ∀ x, (β x).val.1 = 0 →
      VerticalReading P α (coefficients (β x)) (coefficients (β (g x)))) (u v : V P) :
    verticalForm P (verticalAction M g hg u) (verticalAction M g hg v) =
      verticalForm P u v := by
  have h (w : V P) : VerticalReading P α w.val (verticalAction M g hg w).val := by
    let x := (intoKernel M w).val
    have hx : tangentProjection M x = 0 := (intoKernel M w).property
    have h₁ := vertical_coordinates M w (β x) (he x) (hn x hx)
    have h₂ := vertical_coordinates M (verticalAction M g hg w) (β (g x))
      ((he (g x)).trans (vertical_action_eq M g hg w)) (hn _ ((hg x).trans hx))
    exact h₁ ▸ h₂ ▸ hr x (hn x hx)
  exact vertical_preserved P α hα (h u) (h v)

/-- The action read on the semiharmonic quotient has no complex reflections. -/
theorem tangent_no_reflection (g : Module.End ℂ (SemiharmonicTangent M))
    (hperiod : ∃ n : ℕ, 0 < n ∧ ∀ x, g^[n] x = x)
    (β : SemiharmonicTangent M → semiharmonicTriples P)
    (he : ∀ x, tangentClass M (β x) = x)
    (hn : ∀ x, tangentProjection M x = 0 → (β x).val.1 = 0)
    (hb : ∀ x, (β (g x)).val.1 = (β x).val.1)
    (hα : ∀ i z, z ∈ (j.e i).target → ∀ x y,
      P.reduction.pair (α i z x) (α i z y) = P.reduction.pair x y)
    (hr : ∀ x, (β x).val.1 = 0 →
      VerticalReading P α (coefficients (β x)) (coefficients (β (g x)))) :
    ∀ x, g x - x ≠ 0 → ∃ y, g y - y ∉ Submodule.span ℂ {g x - x} := by
  have hg := projection_fixed M g β he hb
  exact no_reflection M g hperiod hg (verticalAction M g hg)
    (vertical_action_eq M g hg) (verticalForm P) (vertical_injective P)
    (vertical_alternating P) (vertical_action_form α M g hg β he hn hα hr)

end ComplexFiberBundle.Geometry.HodgeVariation.SignedFiber
end
