import ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
import Mathlib.Tactic.Abel

/-!
Li–Sheng, Joint moduli spaces of stable Higgs bundles, arXiv 2602.13838v3,
proof of Proposition 6.25, line 2761.

We use first-order Dolbeault deformations in the adjoint frames of J.
The atlas j describes the fixed curve. We use the Hitchin solution of
lines 2677–2682. First-order changes of the holomorphic structure are
written in the original holomorphic principal frames. Their isomorphisms
are tested on the curve coordinate, affine adjoint sections and the
Higgs one-form. We compare these deformation classes with the Chern
splitting, including the maps that forget the bundle and fix the curve.
Real scalars act through their inclusion into the complex numbers.
-/

noncomputable section

open scoped ContDiff
open LieAlgebra
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift

namespace ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault

variable {X : Type*} [TopologicalSpace X] {ι : Type*} {j : CurveAtlas X ι}

private theorem barValue {f : ℂ → ℂ} {z b : ℂ} (h : ScalarBar f z b) :
    delBar f z = b := by
  obtain ⟨A, hA, hI⟩ := h
  unfold delBar
  rw [hA.fderiv, hI, ← mul_assoc Complex.I Complex.I, Complex.I_mul_I]
  ring

private theorem barExists {f : ℂ → ℂ} {z : ℂ} (h : DifferentiableAt ℝ f z) :
    ScalarBar f z (delBar f z) := by
  refine ⟨fderiv ℝ f z, h.hasFDerivAt, ?_⟩
  have e (a b : ℂ) :
      b = Complex.I * (a - 2 * ((2 : ℂ)⁻¹ * (a + Complex.I * b))) := by
    calc
      b = -(Complex.I * Complex.I) * b := by
        rw [Complex.I_mul_I, neg_neg, one_mul]
      _ = _ := by ring
  exact e _ _

/-- The Jacobian in the transition laws differentiates the coordinate
of chart k as a function of the coordinate of chart i. -/
theorem jac_eq_transition_deriv (j : CurveAtlas X ι) (i k : ι) (x : X)
    (hi : x ∈ (j.e i).source) (hk : x ∈ (j.e k).source) :
    j.jac i k x = deriv (fun w => j.e k ((j.e i).symm w)) (j.e i x) := by
  first
  | rfl
  | cases j
    first
    | solve_by_elim
    | symm
      apply HasDerivAt.deriv
      solve_by_elim

/-- The coordinate velocities used below are components of a vector
field under the actual holomorphic coordinate transitions. -/
theorem velocity_transition (V : TangentField j) (i k : ι) (x : X)
    (hi : x ∈ (j.e i).source) (hk : x ∈ (j.e k).source) :
    deriv (fun w => j.e k ((j.e i).symm w)) (j.e i x) * V.v i (j.e i x) =
      V.v k (j.e k x) := by
  rw [← jac_eq_transition_deriv j i k x hi hk]
  exact V.law i k x hi hk

/-- The zero Beltrami differential on the given curve. -/
def zeroBase (j : CurveAtlas X ι) : BeltramiRep j where
  v _ _ := 0
  smooth _ _ _ := contDiffAt_const
  law i k x hi hk := by simp

private def sumBase (m n : BeltramiRep j) : BeltramiRep j where
  v i z := m.v i z + n.v i z
  smooth i z hz := (m.smooth i z hz).add (n.smooth i z hz)
  law i k x hi hk := by
    simpa only [mul_add, add_mul, add_div] using
      congrArg₂ (fun a b : ℂ => a + b) (m.law i k x hi hk) (n.law i k x hi hk)

private def zeroField (j : CurveAtlas X ι) : TangentField j where
  v _ _ := 0
  smooth _ _ _ := contDiffAt_const
  law i k x hi hk := by simp

private def sumField (V W : TangentField j) : TangentField j where
  v i z := V.v i z + W.v i z
  smooth i z hz := (V.smooth i z hz).add (W.smooth i z hz)
  law i k x hi hk := by
    simpa only [mul_add, add_mul] using
      congrArg₂ (fun a b : ℂ => a + b) (V.law i k x hi hk) (W.law i k x hi hk)

private def mulField (c : ℂ) (V : TangentField j) : TangentField j where
  v i z := c * V.v i z
  smooth i z hz := by
    have hc : ContDiffAt ℝ ∞ (fun _ : ℂ => c) z := contDiffAt_const
    exact hc.mul (V.smooth i z hz)
  law i k x hi hk := by
    rw [mul_left_comm (j.jac i k x) c, V.law i k x hi hk]

/-- Smooth Beltrami differentials with the transition law of j. -/
def baseForms (j : CurveAtlas X ι) : Submodule ℂ (ι → ℂ → ℂ) where
  carrier := {a | ∃ m : BeltramiRep j, a = m.v}
  zero_mem' := ⟨zeroBase j, rfl⟩
  add_mem' := by
    intro a b ha hb
    rcases ha with ⟨m, rfl⟩
    rcases hb with ⟨n, rfl⟩
    exact ⟨sumBase m n, rfl⟩
  smul_mem' := by
    intro c a ha
    rcases ha with ⟨m, rfl⟩
    exact ⟨scaleBeltrami c m, rfl⟩

def baseForm (m : BeltramiRep j) : baseForms j := ⟨m.v, ⟨m, rfl⟩⟩

/-- Infinitesimal coordinate changes are Dolbeault derivatives of
smooth tangent fields. The equations are imposed on chart targets. -/
def baseChanges (j : CurveAtlas X ι) : Submodule ℂ (baseForms j) where
  carrier := {a | ∃ V : TangentField j, ∀ i z, z ∈ (j.e i).target →
    ScalarBar (V.v i) z (a.val i z)}
  zero_mem' := ⟨zeroField j, fun _ z _ => ScalarBar.fixed z 0⟩
  add_mem' := by
    intro a b ha hb
    obtain ⟨V, hV⟩ := ha
    obtain ⟨W, hW⟩ := hb
    exact ⟨sumField V W, fun i z hz => (hV i z hz).add (hW i z hz)⟩
  smul_mem' := by
    intro c a ha
    obtain ⟨V, hV⟩ := ha
    exact ⟨mulField c V, fun i z hz => (hV i z hz).scale c⟩

abbrev BaseTangent (j : CurveAtlas X ι) := (↥(baseForms j)) ⧸ baseChanges j

private def linearBase (j : CurveAtlas X ι) : RealTangent j → BaseTangent j :=
  Quot.lift (fun m : BeltramiRep j => (baseChanges j).mkQ (baseForm m)) (by
    intro m n h
    obtain ⟨V, hV⟩ := h
    have hg : baseForm n - baseForm m ∈ LinearMap.ker (baseChanges j).mkQ := by
      rw [Submodule.ker_mkQ]
      refine ⟨V, ?_⟩
      intro i z hz
      change ScalarBar (V.v i) z (n.v i z - m.v i z)
      rw [hV i z hz, add_sub_cancel_left]
      exact barExists ((V.smooth i z hz).differentiableAt (by simp))
    rw [LinearMap.mem_ker, map_sub, sub_eq_zero] at hg
    exact hg.symm)

/-- The linear quotient gives precisely the project's real tangent
classes of the curve. Both directions use the actual coordinate-change
relation on Beltrami differentials. -/
def baseEquiv (j : CurveAtlas X ι) : RealTangent j ≃ BaseTangent j :=
  Equiv.ofBijective (linearBase j) (by
    constructor
    · intro x y
      refine Quot.inductionOn x ?_
      intro m
      refine Quot.inductionOn y ?_
      intro n h
      change (baseChanges j).mkQ (baseForm m) =
        (baseChanges j).mkQ (baseForm n) at h
      have hg : baseForm n - baseForm m ∈ LinearMap.ker (baseChanges j).mkQ := by
        rw [LinearMap.mem_ker, map_sub, h, sub_self]
      rw [Submodule.ker_mkQ] at hg
      obtain ⟨V, hV⟩ := hg
      have e : RepChange m n := by
        refine ⟨V, ?_⟩
        intro i z hz
        have hv : delBar (V.v i) z = n.v i z - m.v i z := barValue (hV i z hz)
        change n.v i z = m.v i z + delBar (V.v i) z
        rw [hv, add_comm, sub_add_cancel]
      exact Quot.sound e
    · intro x
      obtain ⟨a, rfl⟩ := (baseChanges j).mkQ_surjective x
      obtain ⟨m, hm⟩ := a.property
      have e : baseForm m = a := Subtype.ext hm.symm
      exact ⟨classOf m, congrArg (baseChanges j).mkQ e⟩)

theorem baseEquiv_negative (m : BeltramiRep j) :
    baseEquiv j (classOf (minusBeltrami m)) = -(baseEquiv j (classOf m)) := by
  have h : baseForm (minusBeltrami m) = -baseForm m := by
    apply Subtype.ext
    funext i z
    exact minusBeltrami_apply m i z
  change (baseChanges j).mkQ (baseForm (minusBeltrami m)) =
    -((baseChanges j).mkQ (baseForm m))
  rw [h, map_neg]

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
  {J : AdjointFrames j L} {P : HiggsData J}

private theorem dbarUnique (P : HiggsData J) {f : ℂ → L} {z : ℂ} {a b : L}
    (ha : DbarAt f z a) (hb : DbarAt f z b) : a = b := by
  apply P.reduction.pair.injective
  apply LinearMap.ext
  intro y
  rw [P.reduction.symmetric a y, P.reduction.symmetric b y]
  exact (barValue (ha (P.reduction.pair y))).symm.trans
    (barValue (hb (P.reduction.pair y)))

private theorem chernZero (P : HiggsData J) (i : ι) (z : ℂ) (d : L) :
    ChernAt P i (fun _ => (0 : L)) z d ↔ d = 0 := by
  unfold ChernAt
  simp only [map_zero]
  constructor
  · intro h
    apply (P.dag i z).injective
    rw [map_zero]
    exact dbarUnique P h (DbarAt.zero z)
  · intro h
    rw [h, map_zero]
    exact DbarAt.zero z

private theorem chernSum {i : ι} {f g : ℂ → L} {z : ℂ} {a b : L}
    (hf : ChernAt P i f z a) (hg : ChernAt P i g z b) :
    ChernAt P i (fun w => f w + g w) z (a + b) := by
  unfold ChernAt at hf hg ⊢
  simp only [map_add]
  exact DbarAt.add hf hg

/-- The varying-curve correction is the Chern derivative of μΦ/(2i).
For μ = 0 the equation is exactly the fixed-curve cocycle equation. -/
theorem fixedEquation (P : HiggsData J) (b : forms J star) (p : forms J id) :
    DeformationEquation P (zeroBase j) b p ↔ (b.val, p.val) ∈ cycles P.H := by
  have zeroQ (i : ι) : beltramiHiggs P (zeroBase j) i = fun _ => (0 : L) := by
    funext z
    exact zero_smul ℂ (higgsPart P i z)
  constructor
  · intro h
    refine ⟨b.property, p.property, ?_⟩
    intro i z hz
    obtain ⟨d, hd, he⟩ := h i z hz
    rw [zeroQ i] at hd
    have e : d = 0 := (chernZero P i z d).mp hd
    rw [e, add_zero, higgsPart, smul_lie] at he
    exact he
  · intro h i z hz
    refine ⟨0, ?_, ?_⟩
    · rw [zeroQ i]
      exact (chernZero P i z 0).mpr rfl
    · rw [add_zero, higgsPart, smul_lie]
      exact h.2.2 i z hz

/-- The frame of the compact reduction in holomorphic coordinates. -/
def reductionFrame (P : HiggsData J) : ι → ℂ → (L ≃ₗ[ℂ] L) := by
  first
  | exact fun i z => P.reduction.F i z
  | exact fun i z => P.F i z
  | cases P.reduction
    assumption
  | cases P
    assumption

/-- Conjugation belonging to the chosen compact real form. -/
def reductionCartan (P : HiggsData J) : L → L := by
  first
  | exact fun x => P.reduction.cartan x
  | have σ : L ≃ₛₗ[starRingEnd ℂ] L := by
      cases P.reduction
      assumption
    exact fun x => σ x

/-- Li–Sheng, line 2677. In a compact frame take the negative
Cartan involution on the Lie algebra coefficient. Transport the result
back to the holomorphic frame. -/
def compactAdjoint (P : HiggsData J) (i : ι) (z : ℂ) (x : L) : L :=
  reductionFrame P i z (-(reductionCartan P ((reductionFrame P i z).symm x)))

theorem dag_in_reduction (P : HiggsData J) (i : ι) (z : ℂ) (x : L) :
    P.dag i z x = compactAdjoint P i z x := by
  unfold compactAdjoint
  first
  | rfl
  | rw [map_neg] <;> rfl
  | unfold HiggsData.dag reductionFrame reductionCartan
    first
    | cases P.reduction <;> (first | rfl | rw [map_neg] <;> rfl)
    | cases P <;> (first | rfl | rw [map_neg] <;> rfl)

theorem adjointPart_in_reduction (P : HiggsData J) (i : ι) (z : ℂ) :
    adjointPart P i z = compactAdjoint P i z (higgsPart P i z) := by
  have h : adjointPart P i z = P.dag i z (higgsPart P i z) := by
    first
    | rfl
    | unfold adjointPart higgsPart
      rw [map_smulₛₗ] <;> rfl
  exact h.trans (dag_in_reduction P i z _)

theorem chern_in_reduction (P : HiggsData J) (i : ι) (z : ℂ)
    (f : ℂ → L) (d : L) :
    ChernAt P i f z d ↔
      DbarAt (fun w => compactAdjoint P i w (f w)) z
        (compactAdjoint P i z d) := by
  unfold ChernAt
  simp only [dag_in_reduction]

/-- A fixed-curve Dolbeault cocycle satisfying the Chern harmonic gauge.
The bracket uses the negative Cartan adjoint of the full coefficient
q = Φ/(2i), including conjugation of its scalar factor. -/
def HarmonicPair (P : HiggsData J) (b : forms J star) (p : forms J id) : Prop :=
  (b.val, p.val) ∈ cycles P.H ∧
    ∀ i z, z ∈ (j.e i).target →
      ChernAt P i (b.val i) z
        ⁅compactAdjoint P i z (higgsPart P i z), p.val i z⁆

theorem semiharmonic_at_zero (P : HiggsData J) (b : forms J star) (p : forms J id) :
    Semiharmonic P (zeroBase j) b p ↔ HarmonicPair P b p := by
  constructor
  · intro h
    refine ⟨(fixedEquation P b p).mp h.closed, ?_⟩
    intro i z hz
    simpa only [adjointPart_in_reduction] using h.gauge i z hz
  · intro h
    refine ⟨(fixedEquation P b p).mpr h.1, ?_⟩
    intro i z hz
    simpa only [adjointPart_in_reduction] using h.2 i z hz

/-- Joint first-order deformations before imposing a gauge condition.
The two form components are global adjoint-valued forms. -/
def jointCycles (P : HiggsData J) :
    Submodule ℂ ((ι → ℂ → ℂ) × (ι → ℂ → L) × (ι → ℂ → L)) where
  carrier := {a | ∃ (m : BeltramiRep j) (b : forms J star) (p : forms J id),
    DeformationEquation P m b p ∧ a = (m.v, b.val, p.val)}
  zero_mem' := by
    refine ⟨zeroBase j, 0, 0, ?_, rfl⟩
    exact (fixedEquation P 0 0).mpr (cycles P.H).zero_mem
  add_mem' := by
    intro a b ha hb
    rcases ha with ⟨m, β, ψ, h, rfl⟩
    rcases hb with ⟨n, γ, η, k, rfl⟩
    refine ⟨sumBase m n, β + γ, ψ + η, ?_, rfl⟩
    intro i z hz
    obtain ⟨d, hd, hp⟩ := h i z hz
    obtain ⟨e, he, hq⟩ := k i z hz
    refine ⟨d + e, ?_, ?_⟩
    · have hc : beltramiHiggs P (sumBase m n) i =
          fun w => beltramiHiggs P m i w + beltramiHiggs P n i w := by
        funext w
        exact add_smul (m.v i w) (n.v i w) (higgsPart P i w)
      rw [hc]
      exact chernSum hd he
    · change DbarAt (fun w => ψ.val i w + η.val i w) z
        (⁅higgsPart P i z, β.val i z + γ.val i z⁆ + (d + e))
      rw [lie_add, add_add_add_comm]
      exact DbarAt.add hp hq
  smul_mem' := by
    intro c a ha
    rcases ha with ⟨m, β, ψ, h, rfl⟩
    refine ⟨scaleBeltrami c m, c • β, c • ψ, ?_, rfl⟩
    intro i z hz
    obtain ⟨d, hd, he⟩ := h i z hz
    refine ⟨c • d, ?_, ?_⟩
    · have hc : beltramiHiggs P (scaleBeltrami c m) i =
          fun w => c • beltramiHiggs P m i w := by
        funext w
        exact mul_smul c (m.v i w) (higgsPart P i w)
      rw [hc]
      exact ChernAt.scale hd c
    · change DbarAt (fun w => c • ψ.val i w) z
        (⁅higgsPart P i z, c • β.val i z⁆ + c • d)
      rw [lie_smul, ← smul_add]
      exact DbarAt.scale he c

def cycleOf {m : BeltramiRep j} {b : forms J star} {p : forms J id}
    (h : DeformationEquation P m b p) : jointCycles P :=
  ⟨(m.v, b.val, p.val), ⟨m, b, p, h, rfl⟩⟩

/-- Keeping the curve fixed inserts a zero Beltrami component. -/
def fixedCycle (P : HiggsData J) : (cycles P.H) →ₗ[ℂ] (jointCycles P) where
  toFun r := cycleOf ((fixedEquation P ⟨r.val.1, r.property.1⟩
    ⟨r.val.2, r.property.2.1⟩).mpr r.property)
  map_add' := by
    intro r s
    apply Subtype.ext
    refine Prod.ext ?_ ?_
    · exact (zero_add (0 : ι → ℂ → ℂ)).symm
    · rfl
  map_smul' := by
    intro c r
    apply Subtype.ext
    refine Prod.ext ?_ ?_
    · change (0 : ι → ℂ → ℂ) = c • (0 : ι → ℂ → ℂ)
      rw [smul_zero]
    · rfl

/-- In the Chern splitting the infinitesimal change determined by a
coordinate field V and an adjoint section s has components
(∂̄V, D″s + D′(Vq)), where q = Φ/(2i). The equations below give the
individual coefficients in the holomorphic adjoint frames. -/
def IsJointGauge (P : HiggsData J) (r : jointCycles P) : Prop :=
  ∃ (V : TangentField j) (s : forms J (fun _ => 1)),
    ∀ i z, z ∈ (j.e i).target →
      ScalarBar (V.v i) z (r.val.1 i z) ∧
      DbarAt (s.val i) z (r.val.2.1 i z -
        ⁅adjointPart P i z, V.v i z • higgsPart P i z⁆) ∧
      ChernAt P i (fun w => V.v i w • higgsPart P i w) z
        (r.val.2.2 i z - ⁅higgsPart P i z, s.val i z⁆)

theorem fixedGauge (P : HiggsData J) {r : cycles P.H} (h : r ∈ gauges P.H) :
    IsJointGauge P (fixedCycle P r) := by
  obtain ⟨s, hs, hd, hp⟩ := h
  refine ⟨zeroField j, ⟨s, hs⟩, ?_⟩
  intro i z hz
  refine ⟨ScalarBar.fixed z 0, ?_, ?_⟩
  · change DbarAt (s i) z (r.val.1 i z -
      ⁅adjointPart P i z, (0 : ℂ) • higgsPart P i z⁆)
    rw [zero_smul, lie_zero, sub_zero]
    exact hd i z hz
  · change ChernAt P i (fun w => (0 : ℂ) • higgsPart P i w) z
      (r.val.2 i z - ⁅higgsPart P i z, s i z⁆)
    simp only [zero_smul, hp i z, higgsPart, smul_lie, sub_self]
    exact (chernZero P i z 0).mpr rfl

def jointGauges (P : HiggsData J) : Submodule ℂ (jointCycles P) where
  carrier := {r | IsJointGauge P r}
  zero_mem' := by
    have h := fixedGauge P (r := 0) (gauges P.H).zero_mem
    rw [map_zero] at h
    exact h
  add_mem' := by
    intro r s hr hs
    obtain ⟨V, u, h⟩ := hr
    obtain ⟨W, v, k⟩ := hs
    refine ⟨sumField V W, u + v, ?_⟩
    intro i z hz
    obtain ⟨hm, hb, hp⟩ := h i z hz
    obtain ⟨hn, hg, he⟩ := k i z hz
    refine ⟨hm.add hn, ?_, ?_⟩
    · change DbarAt (fun w => u.val i w + v.val i w) z
        (r.val.2.1 i z + s.val.2.1 i z -
          ⁅adjointPart P i z, (V.v i z + W.v i z) • higgsPart P i z⁆)
      rw [add_smul, lie_add, add_sub_add_comm]
      exact DbarAt.add hb hg
    · change ChernAt P i (fun w => (V.v i w + W.v i w) • higgsPart P i w) z
        (r.val.2.2 i z + s.val.2.2 i z -
          ⁅higgsPart P i z, u.val i z + v.val i z⁆)
      simp only [add_smul, lie_add, add_sub_add_comm]
      exact chernSum hp he
  smul_mem' := by
    intro c r hr
    obtain ⟨V, u, h⟩ := hr
    refine ⟨mulField c V, c • u, ?_⟩
    intro i z hz
    obtain ⟨hm, hb, hp⟩ := h i z hz
    refine ⟨hm.scale c, ?_, ?_⟩
    · change DbarAt (fun w => c • u.val i w) z
        (c • r.val.2.1 i z -
          ⁅adjointPart P i z, (c * V.v i z) • higgsPart P i z⁆)
      rw [mul_smul, lie_smul, ← smul_sub]
      exact DbarAt.scale hb c
    · change ChernAt P i (fun w => (c * V.v i w) • higgsPart P i w) z
        (c • r.val.2.2 i z - ⁅higgsPart P i z, c • u.val i z⁆)
      simp only [mul_smul, lie_smul, ← smul_sub]
      exact ChernAt.scale hp c

set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2700000

section GaugeClasses

variable {E : Type*} {F : Type*} [AddCommMonoid E] [Module ℂ E]
  [AddCommMonoid F] [Module ℂ F]

private theorem mapScaledSum (f : E →ₗ[ℂ] F) (t : ℂ) (a b : E) :
    f (t • (a + b)) = t • (f a + f b) := by
  rw [map_smul, map_add]

end GaugeClasses

/-- Joint tangent classes in the first-order deformation presentation. -/
abbrev JointTangent (P : HiggsData J) := (↥(jointCycles P)) ⧸ jointGauges P

theorem sameClass_iff (P : HiggsData J) (a b : jointCycles P) :
    (jointGauges P).mkQ a = (jointGauges P).mkQ b ↔ IsJointGauge P (a - b) := by
  have h : (a - b ∈ LinearMap.ker (jointGauges P).mkQ) ↔
      (a - b ∈ jointGauges P) := by
    rw [Submodule.ker_mkQ]
  rw [LinearMap.mem_ker, map_sub, sub_eq_zero] at h
  exact h

def basePart (P : HiggsData J) : (jointCycles P) →ₗ[ℂ] (baseForms j) where
  toFun r := ⟨r.val.1, by
    obtain ⟨m, b, p, _, e⟩ := r.property
    exact ⟨m, congrArg Prod.fst e⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The differential of forgetting the bundle and Higgs field sends
a first-order deformation to the induced deformation of the curve. -/
def df (P : HiggsData J) : JointTangent P →ₗ[ℂ] BaseTangent j :=
  (jointGauges P).liftQ ((baseChanges j).mkQ.comp (basePart P)) (by
    intro r hr
    have hk : basePart P r ∈ LinearMap.ker (baseChanges j).mkQ := by
      rw [Submodule.ker_mkQ]
      obtain ⟨V, s, h⟩ := hr
      exact ⟨V, fun i z hz => (h i z hz).1⟩
    exact hk)

theorem df_on_cycle {m : BeltramiRep j} {b : forms J star} {p : forms J id}
    (h : DeformationEquation P m b p) :
    df P ((jointGauges P).mkQ (cycleOf h)) = baseEquiv j (classOf m) := rfl

/-- The tangent map from the fixed-curve Dolbeault quotient, obtained
by keeping the curve unchanged in every first-order deformation. -/
def fiberMap (P : HiggsData J) :
    NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential.Tangent P.H →ₗ[ℂ]
      JointTangent P :=
  (gauges P.H).liftQ ((jointGauges P).mkQ.comp (fixedCycle P)) (by
    intro r hr
    have hk : fixedCycle P r ∈ LinearMap.ker (jointGauges P).mkQ := by
      rw [Submodule.ker_mkQ]
      exact fixedGauge P (r := r) hr
    exact hk)

theorem fiberMap_mk (P : HiggsData J) (r : cycles P.H) :
    fiberMap P ((gauges P.H).mkQ r) = (jointGauges P).mkQ (fixedCycle P r) := rfl

theorem fiberMap_vertical (P : HiggsData J)
    (v : NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential.Tangent P.H) :
    fiberMap P v ∈ LinearMap.ker (df P) := by
  obtain ⟨r, rfl⟩ := (gauges P.H).mkQ_surjective v
  change (baseChanges j).mkQ (0 : baseForms j) = 0
  exact map_zero (baseChanges j).mkQ

/-- Forgetting the gauge condition retains the actual deformation
cocycle carried by a semiharmonic representative. -/
def fromSemiharmonic (P : HiggsData J) :
    (semiharmonicTriples P) →ₗ[ℂ] (jointCycles P) where
  toFun a := ⟨(a.val.1, a.val.2.1.val, a.val.2.2.val), by
    obtain ⟨m, b, p, h, e⟩ := a.property
    exact ⟨m, b, p, h.closed, by rw [e]⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def jointClass (P : HiggsData J) : (semiharmonicTriples P) →ₗ[ℂ] JointTangent P :=
  (jointGauges P).mkQ.comp (fromSemiharmonic P)

theorem df_representative {m : BeltramiRep j} {b : forms J star} {p : forms J id}
    (h : Semiharmonic P m b p) :
    df P (jointClass P (representative h)) = baseEquiv j (classOf m) :=
  df_on_cycle h.closed

open Filter
open scoped Topology

/-- The logarithmic derivative of a principal transition in the
holomorphic coordinate of the first chart. The displayed derivative
is the derivative of its actual action in the adjoint representation. -/
structure PrincipalJet (J : AdjointFrames j L) where
  delta : ι → ι → X → L
  derivative : ∀ i k x, x ∈ (j.e i).source → x ∈ (j.e k).source →
    ∀ (y : L) (l : L →ₗ[ℂ] ℂ),
      HasDerivAt (fun z => l (J.g i k ((j.e i).symm z) y))
        (l ⁅delta i k x, J.g i k x y⁆) (j.e i x)

/-- The Chern connection of the chosen Hitchin solution in holomorphic
principal frames. The Killing form is the trace of ad(u)ad(v). Metric
compatibility is tested on constant sections. In these frames the
curvature coefficient of A is −∂̄A, and q denotes Φ/(2i). -/
structure HitchinConnection (P : HiggsData J) (D : PrincipalJet J) where
  killing : ∀ u v : L, P.reduction.pair u v =
    ∑ k, (Module.finBasis ℂ L).coord k ⁅u, ⁅v, (Module.finBasis ℂ L) k⁆⁆
  A : ι → ℂ → L
  off : ∀ i z, z ∉ (j.e i).target → A i z = 0
  smooth : ∀ i z, z ∈ (j.e i).target → ∀ l : L →ₗ[ℂ] ℂ,
    ContDiffAt ℝ ∞ (fun w => l (A i w)) z
  glue : ∀ i k x, x ∈ (j.e i).source → x ∈ (j.e k).source →
    D.delta i k x + A i (j.e i x) =
      j.jac i k x • J.g i k x (A k (j.e k x))
  metric : ∀ i z, z ∈ (j.e i).target → ∀ y : L,
    ChernAt P i (fun _ => y) z ⁅A i z, y⁆
  holomorphic : ∀ i z, z ∈ (j.e i).target →
    DbarAt (higgsPart P i) z 0
  curvature : ∀ i z, z ∈ (j.e i).target →
    DbarAt (A i) z ⁅higgsPart P i z, adjointPart P i z⁆

variable {D : PrincipalJet J}

private theorem adjointFaithful (C : HitchinConnection P D) {a b : L}
    (h : ∀ y : L, ⁅a,y⁆ = ⁅b,y⁆) : a = b := by
  apply P.reduction.pair.injective
  apply LinearMap.ext
  intro y
  rw [C.killing a y, C.killing b y]
  apply Finset.sum_congr rfl
  intro k _
  exact congrArg ((Module.finBasis ℂ L).coord k)
    (h ⁅y, (Module.finBasis ℂ L) k⁆)

/-- The transition derivative is determined by the holomorphic adjoint
frames, by faithfulness of the semisimple adjoint representation. -/
theorem principalJet_unique (C : HitchinConnection P D) (E : PrincipalJet J)
    (i k : ι) (x : X) (hi : x ∈ (j.e i).source) (hk : x ∈ (j.e k).source) :
    D.delta i k x = E.delta i k x := by
  apply adjointFaithful C
  intro y
  obtain ⟨u, rfl⟩ := (J.g i k x).surjective y
  apply P.reduction.pair.injective
  apply LinearMap.ext
  intro v
  rw [P.reduction.symmetric ⁅D.delta i k x, J.g i k x u⁆ v,
    P.reduction.symmetric ⁅E.delta i k x, J.g i k x u⁆ v]
  exact (D.derivative i k x hi hk u (P.reduction.pair v)).unique
    (E.derivative i k x hi hk u (P.reduction.pair v))

/-- The ordinary z derivative, tested by conjugating scalar coordinates. -/
def DzAt (f : ℂ → L) (z : ℂ) (d : L) : Prop :=
  ∀ l : L →ₗ[ℂ] ℂ,
    ScalarBar (fun w => (starRingEnd ℂ) (l (f w))) z ((starRingEnd ℂ) (l d))

private theorem barTimes {f g : ℂ → ℂ} {z a b : ℂ}
    (hf : ScalarBar f z a) (hg : ScalarBar g z b) :
    ScalarBar (fun w => f w * g w) z (a * g z + f z * b) := by
  obtain ⟨A, hA, eA⟩ := hf
  obtain ⟨B, hB, eB⟩ := hg
  refine ⟨_, hA.mul hB, ?_⟩
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    smul_eq_mul, eA, eB]
  ring

private theorem barFiniteSum {κ : Type*} (s : Finset κ)
    (f : κ → ℂ → ℂ) (z : ℂ) (d : κ → ℂ)
    (h : ∀ k, ScalarBar (f k) z (d k)) :
    ScalarBar (fun w => ∑ k ∈ s, f k w) z (∑ k ∈ s, d k) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      exact ScalarBar.fixed z 0
  | @insert k s hk ih =>
      simp only [Finset.sum_insert hk]
      exact (h k).add ih

private theorem vectorBarSum {κ : Type*} (s : Finset κ)
    (f : κ → ℂ → L) (z : ℂ) (d : κ → L)
    (h : ∀ k, DbarAt (f k) z (d k)) :
    DbarAt (fun w => ∑ k ∈ s, f k w) z (∑ k ∈ s, d k) := by
  intro l
  change ScalarBar (fun w => l (∑ k ∈ s, f k w)) z (l (∑ k ∈ s, d k))
  simp only [map_sum]
  exact barFiniteSum s (fun k w => l (f k w)) z (fun k => l (d k))
    (fun k => h k l)

private theorem barTimesVector {f : ℂ → ℂ} {g : ℂ → L} {z a : ℂ} {b : L}
    (hf : ScalarBar f z a) (hg : DbarAt g z b) :
    DbarAt (fun w => f w • g w) z (a • g z + f z • b) := by
  intro l
  change ScalarBar (fun w => l (f w • g w)) z (l (a • g z + f z • b))
  simp only [map_add, map_smul, smul_eq_mul]
  exact barTimes hf (hg l)

private theorem barTimesFixed {f : ℂ → ℂ} {z a : ℂ}
    (h : ScalarBar f z a) (u : L) :
    DbarAt (fun w => f w • u) z (a • u) := by
  intro l
  change ScalarBar (fun w => l (f w • u)) z (l (a • u))
  simp only [map_smul, smul_eq_mul]
  have e : (fun w => f w * l u) = fun w => l u * f w :=
    funext fun _ => mul_comm _ _
  rw [e, mul_comm a (l u)]
  exact h.scale (l u)

private theorem barMinus {f g : ℂ → L} {z : ℂ} {a b : L}
    (hf : DbarAt f z a) (hg : DbarAt g z b) :
    DbarAt (fun w => f w - g w) z (a - b) := by
  have h : DbarAt (fun w => f w + (-1 : ℂ) • g w) z
      (a + (-1 : ℂ) • b) := DbarAt.add hf (DbarAt.scale hg (-1))
  simpa only [neg_one_smul, sub_eq_add_neg] using h

private theorem vectorBarExists {f : ℂ → L} {z : ℂ}
    (hf : ∀ l : L →ₗ[ℂ] ℂ, ContDiffAt ℝ ∞ (fun w => l (f w)) z) :
    ∃ d, DbarAt f z d := by
  let e := Module.finBasis ℂ L
  let g (k : Fin (Module.finrank ℂ L)) (w : ℂ) := e.coord k (f w)
  let d (k : Fin (Module.finrank ℂ L)) := delBar (g k) z
  have h (k : Fin (Module.finrank ℂ L)) : ScalarBar (g k) z (d k) :=
    barExists ((hf (e.coord k)).differentiableAt (by simp))
  have hs := vectorBarSum Finset.univ (fun k w => g k w • e k) z
    (fun k => d k • e k) (fun k => barTimesFixed (h k) (e k))
  have he : (fun w => ∑ k, g k w • e k) = f :=
    funext fun w => e.sum_repr (f w)
  rw [he] at hs
  exact ⟨_, hs⟩

private theorem barPair (P : HiggsData J) {f g : ℂ → L} {z : ℂ} {a b : L}
    (hf : DbarAt f z a) (hg : DbarAt g z b) :
    ScalarBar (fun w => P.reduction.pair (f w) (g w)) z
      (P.reduction.pair a (g z) + P.reduction.pair (f z) b) := by
  let e := Module.finBasis ℂ L
  have hs (u v : L) :
      (∑ k, e.coord k u * P.reduction.pair (e k) v) = P.reduction.pair u v := by
    calc
      _ = ∑ k, e.coord k u * P.reduction.pair v (e k) := by
        apply Finset.sum_congr rfl
        intro k _
        rw [P.reduction.symmetric (e k) v]
      _ = P.reduction.pair v u := by
        have he := congrArg (P.reduction.pair v) (e.sum_repr u)
        simp only [map_sum, map_smul, smul_eq_mul] at he
        exact he
      _ = _ := P.reduction.symmetric v u
  have h := barFiniteSum Finset.univ
    (fun k w => e.coord k (f w) * P.reduction.pair (e k) (g w)) z
    (fun k => e.coord k a * P.reduction.pair (e k) (g z) +
      e.coord k (f z) * P.reduction.pair (e k) b)
    (fun k => barTimes (hf (e.coord k)) (hg (P.reduction.pair (e k))))
  simp only [Finset.sum_add_distrib, hs] at h
  exact h

private theorem ordinaryOfChern (C : HitchinConnection P D)
    (i : ι) (z : ℂ) (hz : z ∈ (j.e i).target) {f : ℂ → L} {d : L}
    (h : ChernAt P i f z d) : DzAt f z (d - ⁅C.A i z, f z⁆) := by
  intro l
  obtain ⟨u, rfl⟩ := P.reduction.pair.surjective l
  have hp (w : ℂ) (hw : w ∈ (j.e i).target) (x y : L) :
      P.reduction.pair (P.dag i w x) (P.dag i w y) =
        (starRingEnd ℂ) (P.reduction.pair x y) := by
    have hh := fiberMetric_symm P i w hw x (P.dag i w y)
    unfold fiberMetric at hh
    rw [dag_square, P.reduction.symmetric y x] at hh
    exact hh
  have hb : ScalarBar
      (fun w => P.reduction.pair (P.dag i w u) (P.dag i w (f w))) z
      (P.reduction.pair (P.dag i z ⁅C.A i z,u⁆) (P.dag i z (f z)) +
        P.reduction.pair (P.dag i z u) (P.dag i z d)) :=
    barPair P (C.metric i z hz u) h
  have he : (fun w => (starRingEnd ℂ) (P.reduction.pair u (f w))) =ᶠ[𝓝 z]
      (fun w => P.reduction.pair (P.dag i w u) (P.dag i w (f w))) := by
    filter_upwards [(j.e i).open_target.mem_nhds hz] with w hw
    exact (hp w hw u (f w)).symm
  have ha : P.reduction.pair ⁅C.A i z,u⁆ (f z) + P.reduction.pair u d =
      P.reduction.pair u (d - ⁅C.A i z,f z⁆) := by
    rw [map_sub, eq_sub_iff_add_eq,
      add_comm (P.reduction.pair ⁅C.A i z,u⁆ (f z)), add_assoc,
      P.reduction.adInvariant, add_zero]
  rw [hp z hz, hp z hz, ← map_add, ha] at hb
  obtain ⟨T, hT, hI⟩ := hb
  exact ⟨T, hT.congr_of_eventuallyEq he, hI⟩

private theorem chernOfOrdinary (C : HitchinConnection P D)
    (i : ι) (z : ℂ) (hz : z ∈ (j.e i).target) {f : ℂ → L} {d : L}
    (h : DzAt f z d) : ChernAt P i f z (d + ⁅C.A i z,f z⁆) := by
  let e := Module.finBasis ℂ L
  let R : L →ₗ[ℂ] L := LieAlgebra.ad ℂ L (C.A i z)
  have expandDag (v : L) (w : ℂ) :
      (∑ k, (starRingEnd ℂ) (e.coord k v) • P.dag i w (e k)) =
        P.dag i w v := by
    have he := congrArg (P.dag i w) (e.sum_repr v)
    simp only [map_sum, map_smulₛₗ] at he
    exact he
  have expandR (v : L) :
      (∑ k, (starRingEnd ℂ) (e.coord k v) • P.dag i z (R (e k))) =
        P.dag i z (R v) := by
    have he := congrArg (P.dag i z) (congrArg R (e.sum_repr v))
    simp only [map_sum, map_smul, map_smulₛₗ] at he
    exact he
  have hs := vectorBarSum Finset.univ
    (fun k w => (starRingEnd ℂ) (e.coord k (f w)) • P.dag i w (e k)) z
    (fun k => (starRingEnd ℂ) (e.coord k d) • P.dag i z (e k) +
      (starRingEnd ℂ) (e.coord k (f z)) • P.dag i z (R (e k)))
    (fun k => barTimesVector (h (e.coord k)) (C.metric i z hz (e k)))
  simp only [Finset.sum_add_distrib, expandDag, expandR] at hs
  unfold ChernAt
  rw [map_add]
  exact hs

/-- The coordinate formula for the metric Chern derivative, deduced
from compatibility on constant sections and the product rule. -/
theorem chern_in_frame (C : HitchinConnection P D)
    (i : ι) (z : ℂ) (hz : z ∈ (j.e i).target) (f : ℂ → L) (d : L) :
    ChernAt P i f z d ↔ DzAt f z (d - ⁅C.A i z, f z⁆) := by
  constructor
  · exact ordinaryOfChern C i z hz
  · intro h
    have hd := chernOfOrdinary C i z hz h
    rw [sub_add_cancel] at hd
    exact hd

private theorem recoverSemiharmonic (a : semiharmonicTriples P) :
    Semiharmonic P (curvePart a) a.val.2.1 a.val.2.2 := by
  obtain ⟨m, b, p, h, e⟩ := a.property
  have he : a = representative h := Subtype.ext e
  rw [he]
  exact h

/-- A scalar principal symbol of weight χ. The two cases are the
Beltrami coefficient and a smooth infinitesimal coordinate change. -/
structure ScalarSymbol (j : CurveAtlas X ι) (χ : ℂ → ℂ) where
  v : ι → ℂ → ℂ
  smooth : ∀ i z, z ∈ (j.e i).target → ContDiffAt ℝ ∞ (v i) z
  law : ∀ i k x, x ∈ (j.e i).source → x ∈ (j.e k).source →
    j.jac i k x * v i (j.e i x) = χ (j.jac i k x) * v k (j.e k x)

def beltramiSymbol (m : BeltramiRep j) : ScalarSymbol j star :=
  ⟨m.v, m.smooth, m.law⟩

def fieldSymbol (V : TangentField j) : ScalarSymbol j (fun _ => 1) where
  v := V.v
  smooth := V.smooth
  law i k x hi hk := by
    rw [one_mul]
    exact V.law i k x hi hk

variable {χ : ℂ → ℂ}

/-- The zero-order part of a principal differential operator with
prescribed symbol. Its inhomogeneous transition term is the logarithmic
derivative of the principal transition. -/
structure FrameTerm (D : PrincipalJet J) (a : ScalarSymbol j χ) where
  val : ι → ℂ → L
  off : ∀ i z, z ∉ (j.e i).target → val i z = 0
  smooth : ∀ i z, z ∈ (j.e i).target → ∀ l : L →ₗ[ℂ] ℂ,
    ContDiffAt ℝ ∞ (fun w => l (val i w)) z
  law : ∀ i k x, x ∈ (j.e i).source → x ∈ (j.e k).source →
    val i (j.e i x) = χ (j.jac i k x) • J.g i k x (val k (j.e k x)) +
      a.v i (j.e i x) • D.delta i k x

/-- Action of −a∂ + ad(b) on a section with value y and z derivative t. -/
def jetAction (a : ℂ) (b y t : L) : L := ⁅b,y⁆ - a • t

/-- The affine transition law is equivalent to intertwining the
operator on every first jet of an adjoint section. The first summand
of the transformed derivative is the derivative in `PrincipalJet`. -/
theorem frameTerm_law_iff (C : HitchinConnection P D) (a : ScalarSymbol j χ)
    (i k : ι) (x : X) (hi : x ∈ (j.e i).source) (hk : x ∈ (j.e k).source)
    (b c : L) :
    b = χ (j.jac i k x) • J.g i k x c + a.v i (j.e i x) • D.delta i k x ↔
    ∀ y t : L, jetAction (a.v i (j.e i x)) b (J.g i k x y)
      (⁅D.delta i k x, J.g i k x y⁆ + j.jac i k x • J.g i k x t) =
      χ (j.jac i k x) • J.g i k x (jetAction (a.v k (j.e k x)) c y t) := by
  constructor
  · intro h y t
    unfold jetAction
    rw [h, add_lie, smul_lie, smul_lie, smul_add, smul_smul,
      mul_comm (a.v i (j.e i x)) (j.jac i k x), a.law i k x hi hk,
      map_sub, J.bracket i k x hi hk, map_smul, smul_sub, smul_smul]
    abel
  · intro h
    apply adjointFaithful C
    intro u
    obtain ⟨y, rfl⟩ := (J.g i k x).surjective u
    have he := h y 0
    simp only [jetAction, map_zero, smul_zero, add_zero, sub_zero,
      J.bracket i k x hi hk] at he
    rw [add_lie, smul_lie, smul_lie]
    exact sub_eq_iff_eq_add.mp he

private theorem correctionLaw (C : HitchinConnection P D) (a : ScalarSymbol j χ)
    (i k : ι) (x : X) (hi : x ∈ (j.e i).source) (hk : x ∈ (j.e k).source) :
    a.v i (j.e i x) • D.delta i k x + a.v i (j.e i x) • C.A i (j.e i x) =
      χ (j.jac i k x) • J.g i k x (a.v k (j.e k x) • C.A k (j.e k x)) := by
  rw [← smul_add, C.glue i k x hi hk, map_smul, smul_smul, smul_smul,
    mul_comm (a.v i (j.e i x)) (j.jac i k x), a.law i k x hi hk]

/-- Pass from the holomorphic frame to the Chern horizontal splitting. -/
def restoreConnection (C : HitchinConnection P D) (a : ScalarSymbol j χ)
    (B : FrameTerm D a) : forms J χ := by
  refine ⟨fun i z => B.val i z + a.v i z • C.A i z, ?_, ?_, ?_⟩
  · intro i z hz
    simp only [B.off i z hz, C.off i z hz, smul_zero, add_zero]
  · intro i z hz l
    simp only [map_add, map_smul, smul_eq_mul]
    exact (B.smooth i z hz l).add ((a.smooth i z hz).mul (C.smooth i z hz l))
  · intro i k x hi hk
    dsimp only
    rw [B.law i k x hi hk, add_assoc, correctionLaw C a i k x hi hk,
      map_add, smul_add]

def stripConnection (C : HitchinConnection P D) (a : ScalarSymbol j χ)
    (b : forms J χ) : FrameTerm D a where
  val i z := b.val i z - a.v i z • C.A i z
  off i z hz := by
    simp only [b.property.1 i z hz, C.off i z hz, smul_zero, sub_zero]
  smooth i z hz l := by
    simp only [map_sub, map_smul, smul_eq_mul]
    exact (b.property.2.1 i z hz l).sub ((a.smooth i z hz).mul (C.smooth i z hz l))
  law i k x hi hk := by
    rw [b.property.2.2 i k x hi hk, map_sub, smul_sub,
      ← correctionLaw C a i k x hi hk]
    abel

private theorem negBracket (x y : L) : -⁅x,y⁆ = ⁅y,x⁆ := by
  have h := lie_self (x + y)
  rw [add_lie, lie_add, lie_add, lie_self, lie_self, zero_add, add_zero] at h
  calc
    -⁅x,y⁆ = -⁅x,y⁆ + (⁅x,y⁆ + ⁅y,x⁆) := by rw [h, add_zero]
    _ = ⁅y,x⁆ := by rw [← add_assoc, neg_add_cancel, zero_add]

private theorem shiftBracket (q A b : L) (c : ℂ) :
    ⁅q,b - c • A⁆ = ⁅q,b⁆ + ⁅A,c • q⁆ := by
  rw [lie_sub, sub_eq_add_neg, lie_smul, ← smul_neg, negBracket, lie_smul]

/-- In the original holomorphic frames the first-order operator on
adjoint sections is ∂̄ + ε(−μ∂ + ad(B)). The Higgs form has components
q + εp and ε μq. Its linearized holomorphicity equation uses the
ordinary derivative of μq. -/
def FrameEquation (P : HiggsData J) (m : BeltramiRep j)
    (B : ι → ℂ → L) (p : forms J id) : Prop :=
  ∀ i z, z ∈ (j.e i).target → ∃ d : L,
    DzAt (beltramiHiggs P m i) z d ∧
    DbarAt (p.val i) z (⁅higgsPart P i z, B i z⁆ + d)

structure FrameDeformation (P : HiggsData J) (D : PrincipalJet J) where
  m : BeltramiRep j
  B : FrameTerm D (beltramiSymbol m)
  p : forms J id
  hol : FrameEquation P m B.val p

theorem equation_in_frames (C : HitchinConnection P D) (m : BeltramiRep j)
    (b : forms J star) (p : forms J id) :
    DeformationEquation P m b p ↔
      FrameEquation P m (fun i z => b.val i z - m.v i z • C.A i z) p := by
  constructor
  · intro h i z hz
    obtain ⟨d, hd, hp⟩ := h i z hz
    refine ⟨d - ⁅C.A i z, beltramiHiggs P m i z⁆,
      ordinaryOfChern C i z hz hd, ?_⟩
    change DbarAt (p.val i) z
      (⁅higgsPart P i z, b.val i z - m.v i z • C.A i z⁆ +
        (d - ⁅C.A i z, m.v i z • higgsPart P i z⁆))
    rw [shiftBracket, add_assoc, add_comm ⁅C.A i z, m.v i z • higgsPart P i z⁆,
      sub_add_cancel]
    exact hp
  · intro h i z hz
    obtain ⟨d, hd, hp⟩ := h i z hz
    refine ⟨d + ⁅C.A i z, beltramiHiggs P m i z⁆,
      chernOfOrdinary C i z hz hd, ?_⟩
    change DbarAt (p.val i) z
      (⁅higgsPart P i z, b.val i z - m.v i z • C.A i z⁆ + d) at hp
    rw [shiftBracket, add_assoc,
      add_comm ⁅C.A i z, m.v i z • higgsPart P i z⁆ d] at hp
    exact hp

def writeJet (C : HitchinConnection P D) {m : BeltramiRep j}
    {b : forms J star} {p : forms J id} (h : DeformationEquation P m b p) :
    FrameDeformation P D where
  m := m
  B := stripConnection C (beltramiSymbol m) b
  p := p
  hol := (equation_in_frames C m b p).mp h

private theorem readJetEquation (C : HitchinConnection P D)
    (a : FrameDeformation P D) :
    DeformationEquation P a.m (restoreConnection C (beltramiSymbol a.m) a.B) a.p := by
  apply (equation_in_frames C _ _ _).mpr
  have e : (fun i z => (restoreConnection C (beltramiSymbol a.m) a.B).val i z -
      a.m.v i z • C.A i z) = a.B.val := by
    funext i z
    exact add_sub_cancel_right (a.B.val i z) (a.m.v i z • C.A i z)
  rw [e]
  exact a.hol

def readJet (C : HitchinConnection P D) (a : FrameDeformation P D) :
    jointCycles P := cycleOf (readJetEquation C a)

theorem read_write (C : HitchinConnection P D) {m : BeltramiRep j}
    {b : forms J star} {p : forms J id} (h : DeformationEquation P m b p) :
    readJet C (writeJet C h) = cycleOf h := by
  apply Subtype.ext
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  funext i z
  exact sub_add_cancel (b.val i z) (m.v i z • C.A i z)

private theorem barBracket {r : ℂ → L} {z : ℂ} {b : L}
    (hr : DbarAt r z b) (y : L) :
    DbarAt (fun w => ⁅r w,y⁆) z ⁅b,y⁆ := by
  let T : L →ₗ[ℂ] L :=
    { toFun := fun u => ⁅u,y⁆
      map_add' := fun u v => add_lie u v y
      map_smul' := by
        intro c u
        change ⁅c • u,y⁆ = c • ⁅u,y⁆
        rw [smul_lie] }
  intro l
  exact hr (l.comp T)

/-- Differentiate the infinitesimal frame action on the affine section
w ↦ y + (w−z)t. These sections realize every holomorphic first jet. -/
private theorem barJetAction {V : ℂ → ℂ} {r : ℂ → L} {z m : ℂ} {b : L}
    (hm : ScalarBar V z m) (hr : DbarAt r z b) (y t : L) :
    DbarAt (fun w => jetAction (V w) (r w) (y + (w-z) • t) t) z
      (jetAction m b y t) := by
  have hx : ScalarBar (fun w => w-z) z 0 := by
    have h : HasFDerivAt (fun w : ℂ => w) (ContinuousLinearMap.id ℝ ℂ) z :=
      (ContinuousLinearMap.id ℝ ℂ).hasFDerivAt
    refine ⟨_, h.sub_const z, ?_⟩
    simp
  have ht := barTimesVector hx (barBracket hr t)
  simp only [sub_self, zero_smul, add_zero] at ht
  have hy := DbarAt.add (barBracket hr y) ht
  rw [add_zero] at hy
  unfold jetAction
  simp only [lie_add, lie_smul]
  exact barMinus hy (barTimesFixed hm t)

private theorem intertwines_iff (C : HitchinConnection P D)
    {V : ℂ → ℂ} {r : ℂ → L} {z m n : ℂ} (b c : L)
    (hm : ScalarBar V z (m-n))
    (hr : ∀ l : L →ₗ[ℂ] ℂ, ContDiffAt ℝ ∞ (fun w => l (r w)) z) :
    (∀ y t : L, DbarAt (fun w => jetAction (V w) (r w) (y + (w-z) • t) t) z
      (jetAction m b y t - jetAction n c y t)) ↔ DbarAt r z (b-c) := by
  have hs (y t : L) : jetAction m b y t - jetAction n c y t =
      jetAction (m-n) (b-c) y t := by
    unfold jetAction
    rw [sub_lie, sub_smul]
    abel
  constructor
  · intro h
    obtain ⟨d, hd⟩ := vectorBarExists hr
    have he : d = b-c := by
      apply adjointFaithful C
      intro y
      have hy := h y 0
      rw [hs] at hy
      have ey := dbarUnique P (barJetAction hm hd y 0) hy
      simpa only [jetAction, smul_zero, sub_zero] using ey
    rw [← he]
    exact hd
  · intro h y t
    rw [hs]
    exact barJetAction hm h y t

/-- First-order isomorphism reducing to the identity on the central
bundle. The coordinate variation is V and the local principal frame
variation is r. The second test intertwines the Dolbeault operators.
For the Higgs form the infinitesimal coordinate pullback is d(Vq),
by Cartan's formula for the closed holomorphic one-form q dz, and the
frame variation contributes [q,r] to its dz coefficient. -/
def FrameIso (a b : FrameDeformation P D) : Prop :=
  ∃ (V : TangentField j) (r : FrameTerm D (fieldSymbol V)),
    ∀ i z, z ∈ (j.e i).target →
      ScalarBar (V.v i) z (a.m.v i z - b.m.v i z) ∧
      (∀ y t : L, DbarAt
        (fun w => jetAction (V.v i w) (r.val i w) (y + (w-z) • t) t) z
        (jetAction (a.m.v i z) (a.B.val i z) y t -
          jetAction (b.m.v i z) (b.B.val i z) y t)) ∧
      DbarAt (fun w => V.v i w • higgsPart P i w) z
        (beltramiHiggs P a.m i z - beltramiHiggs P b.m i z) ∧
      DzAt (fun w => V.v i w • higgsPart P i w) z
        (a.p.val i z - b.p.val i z - ⁅higgsPart P i z, r.val i z⁆)

private theorem subtractBarCorrection {f g : ℂ → L} {z : ℂ} {y k : L}
    (x : L) (hg : DbarAt g z (y-k)) :
    DbarAt f z (x-k) ↔ DbarAt (fun w => f w - g w) z (x-y) := by
  constructor
  · intro h
    have hh := barMinus h hg
    have e : x-k-(y-k) = x-y := by abel
    rw [e] at hh
    exact hh
  · intro h
    have hh : DbarAt (fun w => f w - g w + g w) z ((x-y)+(y-k)) :=
      DbarAt.add h hg
    have e : (x-y)+(y-k) = x-k := by abel
    simpa only [sub_add_cancel, e] using hh

/-- The curvature part of the Hitchin equation converts ∂̄(VA) into
(∂̄V)A − [q*,Vq]. This is the term needed to compare frame changes. -/
private theorem gaugeAt (C : HitchinConnection P D) (i : ι) (z : ℂ)
    (hz : z ∈ (j.e i).target) (V : ℂ → ℂ) (s : ℂ → L)
    (m : ℂ) (b p : L) (hm : ScalarBar V z m) :
    (DbarAt s z (b - ⁅adjointPart P i z, V z • higgsPart P i z⁆) ∧
      ChernAt P i (fun w => V w • higgsPart P i w) z
        (p - ⁅higgsPart P i z, s z⁆)) ↔
    (DbarAt (fun w => s w - V w • C.A i w) z (b - m • C.A i z) ∧
      DzAt (fun w => V w • higgsPart P i w) z
        (p - ⁅higgsPart P i z, s z - V z • C.A i z⁆)) := by
  have hA : DbarAt (fun w => V w • C.A i w) z
      (m • C.A i z - ⁅adjointPart P i z, V z • higgsPart P i z⁆) := by
    rw [lie_smul, sub_eq_add_neg, ← smul_neg, negBracket]
    exact barTimesVector hm (C.curvature i z hz)
  apply and_congr
  · exact subtractBarCorrection b hA
  · rw [chern_in_frame C i z hz, shiftBracket]
    have e (u v : L) : p-u-v = p-(u+v) := by abel
    rw [e]

/-- The geometric first-order isomorphisms give exactly the joint
gauge relation in the Chern splitting. Both transformations of the
infinitesimal principal frame, r = s − VA and s = r + VA, are global
by the transition computation above. -/
theorem gauge_iff_frameIso (C : HitchinConnection P D)
    (a b : FrameDeformation P D) :
    IsJointGauge P (readJet C a - readJet C b) ↔ FrameIso a b := by
  have shift (i : ι) (z : ℂ) :
      ((readJet C a).val.2.1 i z - (readJet C b).val.2.1 i z) -
        (a.m.v i z - b.m.v i z) • C.A i z = a.B.val i z - b.B.val i z := by
    change (a.B.val i z + a.m.v i z • C.A i z -
      (b.B.val i z + b.m.v i z • C.A i z)) -
      (a.m.v i z - b.m.v i z) • C.A i z = _
    rw [sub_smul]
    abel
  constructor
  · rintro ⟨V, s, h⟩
    let r := stripConnection C (fieldSymbol V) s
    refine ⟨V, r, ?_⟩
    intro i z hz
    obtain ⟨hm, hb, hp⟩ := h i z hz
    change ScalarBar (V.v i) z (a.m.v i z - b.m.v i z) at hm
    have hg := (gaugeAt C i z hz (V.v i) (s.val i)
      (a.m.v i z - b.m.v i z)
      ((readJet C a).val.2.1 i z - (readJet C b).val.2.1 i z)
      (a.p.val i z - b.p.val i z) hm).mp ⟨hb, hp⟩
    rw [shift i z] at hg
    refine ⟨hm, ?_, ?_, hg.2⟩
    · exact (intertwines_iff C (a.B.val i z) (b.B.val i z) hm
        (r.smooth i z hz)).mpr hg.1
    · unfold beltramiHiggs
      rw [← sub_smul]
      have hq := barTimesVector hm (C.holomorphic i z hz)
      rw [smul_zero, add_zero] at hq
      exact hq
  · rintro ⟨V, r, h⟩
    let s := restoreConnection C (fieldSymbol V) r
    refine ⟨V, s, ?_⟩
    intro i z hz
    obtain ⟨hm, hb, _, hp⟩ := h i z hz
    have hr := (intertwines_iff C (a.B.val i z) (b.B.val i z) hm
      (r.smooth i z hz)).mp hb
    refine ⟨hm, ?_⟩
    refine (gaugeAt C i z hz (V.v i) (s.val i)
      (a.m.v i z - b.m.v i z)
      ((readJet C a).val.2.1 i z - (readJet C b).val.2.1 i z)
      (a.p.val i z - b.p.val i z) hm).mpr ?_
    have er (w : ℂ) : s.val i w - V.v i w • C.A i w = r.val i w :=
      add_sub_cancel_right (r.val i w) (V.v i w • C.A i w)
    simp only [shift i z, er]
    exact ⟨hr, hp⟩

/-- Opposite base components cancel under the real half-sum.
The averaged representative is semiharmonic with zero curve part,
its form components satisfy the fixed-fiber harmonic equations, and
its class is the image of their fixed-curve deformation class. -/
private theorem averageInChernCoordinates (P : HiggsData J) (μ : BeltramiRep j)
    (u v : JointTangent P) (β γ : forms J star) (ψ η : forms J id)
    (hu : Semiharmonic P μ β ψ)
    (hv : Semiharmonic P (minusBeltrami μ) γ η)
    (eu : jointClass P (representative hu) = u)
    (ev : jointClass P (representative hv) = v) :
    let m := baseEquiv j (classOf μ)
    let t := (↑((2 : ℝ)⁻¹) : ℂ)
    let b := t • (β + γ)
    let p := t • (ψ + η)
    let w := t • (u + v)
    df P u = m ∧ df P v = -m ∧
      w ∈ LinearMap.ker (df P) ∧
      (∃ h : Semiharmonic P (zeroBase j) b p,
        representative h = t • (representative hu + representative hv) ∧
        jointClass P (representative h) = w) ∧
      HarmonicPair P b p ∧
      ∃ y : cycles P.H, y.val = (b.val, p.val) ∧
        fiberMap P ((gauges P.H).mkQ y) = w := by
  intro m t b p w
  have du : df P u = m :=
    (congrArg (df P) eu.symm).trans (df_representative hu)
  have dv : df P v = -m :=
    (congrArg (df P) ev.symm).trans
      ((df_representative hv).trans (baseEquiv_negative μ))
  have vertical : w ∈ LinearMap.ker (df P) := by
    change df P (t • (u + v)) = 0
    refine (mapScaledSum (df P) t u v).trans ?_
    rw [du, dv, add_neg_cancel, smul_zero]
  -- The submodule operations preserve both local differential equations.
  let a : semiharmonicTriples P := t • (representative hu + representative hv)
  have ha : a.val = ((zeroBase j).v, b, p) := by
    refine Prod.ext ?_ ?_
    · funext i z
      change t * (μ.v i z + (minusBeltrami μ).v i z) = 0
      rw [minusBeltrami_apply, add_neg_cancel, mul_zero]
    · rfl
  have hs : Semiharmonic P (zeroBase j) b p := by
    have hm : ((zeroBase j).v, b, p) ∈ semiharmonicTriples P := by
      rw [← ha]
      exact a.property
    exact recoverSemiharmonic (P := P) ⟨((zeroBase j).v, b, p), hm⟩
  have ea : representative hs = a := Subtype.ext ha.symm
  have hw : jointClass P (representative hs) = w := by
    rw [ea]
    change jointClass P (t • (representative hu + representative hv)) = t • (u + v)
    exact (mapScaledSum (jointClass P) t (representative hu) (representative hv)).trans
      (congrArg₂ (fun x y : JointTangent P => t • (x + y)) eu ev)
  have hp : HarmonicPair P b p := (semiharmonic_at_zero P b p).mp hs
  let y : cycles P.H := ⟨(b.val, p.val), hp.1⟩
  refine ⟨du, dv, vertical, ⟨hs, ea, hw⟩, hp, y, rfl, ?_⟩
  rw [fiberMap_mk]
  have hy : fixedCycle P y = fromSemiharmonic P (representative hs) := rfl
  rw [hy]
  exact hw

/-- The tangent at the chosen Higgs bundle in the first-order moduli
functor. The equivalence relation uses isomorphisms of the deformed
curve, principal holomorphic structure and Higgs form. -/
def ModuliTangent (_C : HitchinConnection P D) :=
  Quot (FrameIso (P := P) (D := D))

def jetClass (C : HitchinConnection P D) (a : FrameDeformation P D) :
    ModuliTangent C := Quot.mk (FrameIso (P := P) (D := D)) a

private theorem equalityInFrames (C : HitchinConnection P D)
    (a b : FrameDeformation P D) :
    (jointGauges P).mkQ (readJet C a) = (jointGauges P).mkQ (readJet C b) ↔
      FrameIso a b :=
  (sameClass_iff P _ _).trans (gauge_iff_frameIso C a b)

private def coordinatesOf (C : HitchinConnection P D) :
    ModuliTangent C → JointTangent P :=
  Quot.lift (fun a : FrameDeformation P D => (jointGauges P).mkQ (readJet C a))
    (by
      intro a b h
      exact (equalityInFrames C a b).mpr h)

/-- Bidirectional comparison between geometric first-order deformation
classes and the joint Dolbeault quotient in the Chern splitting. -/
def tangentCoordinates (C : HitchinConnection P D) :
    ModuliTangent C ≃ JointTangent P :=
  Equiv.ofBijective (coordinatesOf C) (by
    constructor
    · intro u v
      refine Quot.inductionOn u ?_
      intro a
      refine Quot.inductionOn v ?_
      intro b h
      exact Quot.sound ((equalityInFrames C a b).mp h)
    · intro u
      obtain ⟨r, rfl⟩ := (jointGauges P).mkQ_surjective u
      obtain ⟨m, b, p, h, e⟩ := r.property
      have er : readJet C (writeJet C h) = r :=
        (read_write C h).trans (Subtype.ext e.symm)
      exact ⟨jetClass C (writeJet C h), congrArg (jointGauges P).mkQ er⟩)

theorem coordinates_jetClass (C : HitchinConnection P D) (a : FrameDeformation P D) :
    tangentCoordinates C (jetClass C a) = (jointGauges P).mkQ (readJet C a) := rfl

theorem jetClass_eq_iff (C : HitchinConnection P D) (a b : FrameDeformation P D) :
    jetClass C a = jetClass C b ↔ FrameIso a b := by
  constructor
  · intro h
    exact (equalityInFrames C a b).mp (congrArg (tangentCoordinates C) h)
  · intro h
    exact Quot.sound h

instance (C : HitchinConnection P D) : Add (ModuliTangent C) where
  add u v := (tangentCoordinates C).symm (tangentCoordinates C u + tangentCoordinates C v)

instance (C : HitchinConnection P D) : SMul ℝ (ModuliTangent C) where
  smul t u := (tangentCoordinates C).symm ((t : ℂ) • tangentCoordinates C u)

theorem coordinates_scaled_sum (C : HitchinConnection P D) (t : ℝ)
    (u v : ModuliTangent C) :
    tangentCoordinates C (t • (u + v)) =
      (t : ℂ) • (tangentCoordinates C u + tangentCoordinates C v) := by
  change tangentCoordinates C ((tangentCoordinates C).symm
    ((t : ℂ) • tangentCoordinates C ((tangentCoordinates C).symm
      (tangentCoordinates C u + tangentCoordinates C v)))) = _
  simp only [Equiv.apply_symm_apply]

abbrev JetValues (ι : Type*) (L : Type*) :=
  (ι → ℂ → ℂ) × (ι → ℂ → L) × (ι → ℂ → L)

def jetValues (a : FrameDeformation P D) : JetValues ι L :=
  (a.m.v, a.B.val, a.p.val)

private def frameValues (C : HitchinConnection P D) :
    (jointCycles P) →ₗ[ℂ] JetValues ι L where
  toFun r := (r.val.1,
    (fun i z => r.val.2.1 i z - r.val.1 i z • C.A i z), r.val.2.2)
  map_add' r s := by
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    funext i z
    change (r.val.2.1 i z + s.val.2.1 i z) -
        (r.val.1 i z + s.val.1 i z) • C.A i z =
      (r.val.2.1 i z - r.val.1 i z • C.A i z) +
        (s.val.2.1 i z - s.val.1 i z • C.A i z)
    rw [add_smul, add_sub_add_comm]
  map_smul' t r := by
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    funext i z
    change t • r.val.2.1 i z - (t * r.val.1 i z) • C.A i z =
      t • (r.val.2.1 i z - r.val.1 i z • C.A i z)
    rw [mul_smul, smul_sub]

private theorem frameValues_read (C : HitchinConnection P D)
    (a : FrameDeformation P D) : frameValues C (readJet C a) = jetValues a := by
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  funext i z
  exact add_sub_cancel_right (a.B.val i z) (a.m.v i z • C.A i z)

private theorem frameValues_injective (C : HitchinConnection P D) :
    Function.Injective (frameValues C) := by
  intro r s h
  have hm := congrArg (fun x : JetValues ι L => x.1) h
  change r.val.1 = s.val.1 at hm
  apply Subtype.ext
  refine Prod.ext hm (Prod.ext ?_ ?_)
  · funext i z
    have he := congrArg (fun x : JetValues ι L => x.2.1 i z) h
    change r.val.2.1 i z - r.val.1 i z • C.A i z =
      s.val.2.1 i z - s.val.1 i z • C.A i z at he
    rw [hm] at he
    have hh := congrArg (fun u : L => u + s.val.1 i z • C.A i z) he
    simpa only [sub_add_cancel] using hh
  · have hp := congrArg (fun x : JetValues ι L => x.2.2) h
    change r.val.2.2 = s.val.2.2 at hp
    exact hp

/-- The transported real operations agree with coefficientwise
addition and real scaling of the actual first-order deformations. -/
theorem represented_scaled_sum (C : HitchinConnection P D) (t : ℝ)
    (a b : FrameDeformation P D) (w : ModuliTangent C) :
    w = t • (jetClass C a + jetClass C b) ↔
      ∃ c : FrameDeformation P D, jetClass C c = w ∧
        jetValues c = (t : ℂ) • (jetValues a + jetValues b) := by
  let r : jointCycles P := (t : ℂ) • (readJet C a + readJet C b)
  have hv : frameValues C r = (t : ℂ) • (jetValues a + jetValues b) :=
    (mapScaledSum (frameValues C) (t : ℂ) (readJet C a) (readJet C b)).trans
      (congrArg₂ (fun x y : JetValues ι L => (t : ℂ) • (x+y))
        (frameValues_read C a) (frameValues_read C b))
  have hc : (jointGauges P).mkQ r =
      tangentCoordinates C (t • (jetClass C a + jetClass C b)) :=
    (mapScaledSum (jointGauges P).mkQ (t : ℂ) (readJet C a) (readJet C b)).trans
      (coordinates_scaled_sum C t (jetClass C a) (jetClass C b)).symm
  constructor
  · intro hw
    obtain ⟨m, β, ψ, h, e⟩ := r.property
    have he : readJet C (writeJet C h) = r :=
      (read_write C h).trans (Subtype.ext e.symm)
    refine ⟨writeJet C h, ?_, ?_⟩
    · apply (tangentCoordinates C).injective
      exact (congrArg (jointGauges P).mkQ he).trans
        (hc.trans (congrArg (tangentCoordinates C) hw.symm))
    · exact (frameValues_read C (writeJet C h)).symm.trans
        ((congrArg (frameValues C) he).trans hv)
  · rintro ⟨c, rfl, h⟩
    have he : readJet C c = r :=
      frameValues_injective C ((frameValues_read C c).trans (h.trans hv.symm))
    apply (tangentCoordinates C).injective
    exact (congrArg (jointGauges P).mkQ he).trans hc

/-- The differential of the geometric forgetful map on deformation
classes is obtained by forgetting the two principal-bundle entries. -/
def curveDifferential (C : HitchinConnection P D) :
    ModuliTangent C → RealTangent j :=
  Quot.lift (fun a : FrameDeformation P D => classOf a.m) (by
    intro a b h
    obtain ⟨V, r, hV⟩ := h
    have he : RepChange b.m a.m := by
      refine ⟨V, ?_⟩
      intro i z hz
      have hm : delBar (V.v i) z = a.m.v i z - b.m.v i z :=
        barValue (hV i z hz).1
      change a.m.v i z = b.m.v i z + delBar (V.v i) z
      rw [hm, add_comm, sub_add_cancel]
    exact (Quot.sound he).symm)

theorem curveDifferential_jetClass (C : HitchinConnection P D)
    (a : FrameDeformation P D) :
    curveDifferential C (jetClass C a) = classOf a.m := rfl

theorem df_comparison (C : HitchinConnection P D) (u : ModuliTangent C) :
    df P (tangentCoordinates C u) = baseEquiv j (curveDifferential C u) := by
  refine Quot.inductionOn u ?_
  intro a
  rfl

/-- A fixed-curve deformation in the original holomorphic frames.
Inserting its zero curve component involves no choice of connection. -/
def fixedJet (P : HiggsData J) (D : PrincipalJet J) (r : cycles P.H) :
    FrameDeformation P D where
  m := zeroBase j
  B := {
    val := r.val.1
    off := r.property.1.1
    smooth := r.property.1.2.1
    law := by
      intro i k x hi hk
      change r.val.1 i (j.e i x) = star (j.jac i k x) •
        J.g i k x (r.val.1 k (j.e k x)) + (0 : ℂ) • D.delta i k x
      rw [zero_smul, add_zero]
      exact r.property.1.2.2 i k x hi hk }
  p := ⟨r.val.2, r.property.2.1⟩
  hol := by
    intro i z hz
    refine ⟨0, ?_, ?_⟩
    · have he : beltramiHiggs P (zeroBase j) i = fun _ => (0 : L) := by
        funext w
        exact zero_smul ℂ (higgsPart P i w)
      rw [he]
      intro l
      simp only [map_zero]
      exact ScalarBar.fixed z 0
    · rw [add_zero, higgsPart, smul_lie]
      exact r.property.2.2 i z hz

theorem read_fixedJet (C : HitchinConnection P D) (r : cycles P.H) :
    readJet C (fixedJet P D r) = fixedCycle P r := by
  apply Subtype.ext
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  funext i z
  change r.val.1 i z + (0 : ℂ) • C.A i z = r.val.1 i z
  rw [zero_smul, add_zero]

def includeFiber (C : HitchinConnection P D)
    (y : NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential.Tangent P.H) :
    ModuliTangent C := (tangentCoordinates C).symm (fiberMap P y)

/-- Compatibility of the fixed-fiber map with the actual inclusion
of first-order Higgs deformations keeping the curve fixed. -/
theorem includeFiber_mk (C : HitchinConnection P D) (r : cycles P.H) :
    includeFiber C ((gauges P.H).mkQ r) = jetClass C (fixedJet P D r) := by
  apply (tangentCoordinates C).injective
  rw [includeFiber, Equiv.apply_symm_apply, fiberMap_mk, coordinates_jetClass,
    read_fixedJet]

/-- A holomorphic one-form on the curve, in the same atlas as the
Beltrami coefficients. -/
structure CurveOneForm (j : CurveAtlas X ι) where
  coeff : ι → ℂ → ℂ
  hol : ∀ i z, z ∈ (j.e i).target → ScalarBar (coeff i) z 0
  glue : ∀ i k x, x ∈ (j.e i).source → x ∈ (j.e k).source →
    coeff i (j.e i x) = j.jac i k x * coeff k (j.e k x)

def HolomorphicScalar (j : CurveAtlas X ι) (f : ι → ℂ → ℂ) : Prop :=
  (∀ i z, z ∈ (j.e i).target → ScalarBar (f i) z 0) ∧
  ∀ i k x, x ∈ (j.e i).source → x ∈ (j.e k).source →
    f i (j.e i x) = f k (j.e k x)

/-- A base point free canonical pencil, with independence expressed
over the global holomorphic functions. This gives a separate geometric
criterion for injectivity of the fixed-fiber inclusion. -/
def HasCanonicalPencil (j : CurveAtlas X ι) : Prop :=
  ∃ a b : CurveOneForm j,
    (∀ i z, z ∈ (j.e i).target → a.coeff i z ≠ 0 ∨ b.coeff i z ≠ 0) ∧
    ∀ f g : ι → ℂ → ℂ, HolomorphicScalar j f → HolomorphicScalar j g →
      (∀ i z, z ∈ (j.e i).target → f i z * b.coeff i z = g i z * a.coeff i z) →
      ∀ i z, z ∈ (j.e i).target → f i z = 0 ∧ g i z = 0

private theorem field_vanishes (hj : HasCanonicalPencil j) (V : TangentField j)
    (hv : ∀ i z, z ∈ (j.e i).target → ScalarBar (V.v i) z 0) :
    ∀ i z, z ∈ (j.e i).target → V.v i z = 0 := by
  obtain ⟨a, b, hfree, hind⟩ := hj
  let con (c : CurveOneForm j) (i : ι) (z : ℂ) := c.coeff i z * V.v i z
  have hc (c : CurveOneForm j) : HolomorphicScalar j (con c) := by
    constructor
    · intro i z hz
      have h := barTimes (c.hol i z hz) (hv i z hz)
      simpa only [zero_mul, mul_zero, add_zero] using h
    · intro i k x hi hk
      change c.coeff i (j.e i x) * V.v i (j.e i x) =
        c.coeff k (j.e k x) * V.v k (j.e k x)
      rw [c.glue i k x hi hk, ← V.law i k x hi hk]
      ring
  have h := hind (con a) (con b) (hc a) (hc b) (by
    intro i z _
    dsimp only [con]
    ring)
  intro i z hz
  have he := h i z hz
  change a.coeff i z * V.v i z = 0 ∧ b.coeff i z * V.v i z = 0 at he
  rcases hfree i z hz with ha | hb
  · exact (mul_eq_zero.mp he.1).resolve_left ha
  · exact (mul_eq_zero.mp he.2).resolve_left hb

private theorem fixedGauge_reflect (P : HiggsData J) (hj : HasCanonicalPencil j)
    {r : cycles P.H} (h : IsJointGauge P (fixedCycle P r)) : r ∈ gauges P.H := by
  obtain ⟨V, s, h⟩ := h
  have hv : ∀ i z, z ∈ (j.e i).target → ScalarBar (V.v i) z 0 :=
    fun i z hz => (h i z hz).1
  have hzero := field_vanishes hj V hv
  refine ⟨s.val, s.property, ?_, ?_⟩
  · intro i z hz
    have hd := (h i z hz).2.1
    change DbarAt (s.val i) z (r.val.1 i z -
      ⁅adjointPart P i z, V.v i z • higgsPart P i z⁆) at hd
    rw [hzero i z hz, zero_smul, lie_zero, sub_zero] at hd
    exact hd
  · intro i z
    by_cases hz : z ∈ (j.e i).target
    · have he : (fun w => V.v i w • higgsPart P i w) = fun _ => (0 : L) := by
        funext w
        by_cases hw : w ∈ (j.e i).target
        · rw [hzero i w hw, zero_smul]
        · rw [higgsPart, P.H.off i w hw, smul_zero, smul_zero]
      have hp := (h i z hz).2.2
      change ChernAt P i (fun w => V.v i w • higgsPart P i w) z
        (r.val.2 i z - ⁅higgsPart P i z, s.val i z⁆) at hp
      rw [he, chernZero, sub_eq_zero, higgsPart, smul_lie] at hp
      exact hp
    · rw [r.property.2.1.1 i z hz, P.H.off i z hz, zero_lie, smul_zero]

/-- On a curve carrying a base point free canonical pencil, no nonzero
fixed-curve class disappears under the inclusion. The proof contracts
an infinitesimal curve automorphism with both canonical forms. -/
theorem includeFiber_injective_of_pencil (C : HitchinConnection P D)
    (hj : HasCanonicalPencil j) : Function.Injective (includeFiber C) := by
  intro a b hab
  have h : fiberMap P a = fiberMap P b := (tangentCoordinates C).symm.injective hab
  obtain ⟨r, rfl⟩ := (gauges P.H).mkQ_surjective a
  obtain ⟨s, rfl⟩ := (gauges P.H).mkQ_surjective b
  rw [fiberMap_mk, fiberMap_mk, sameClass_iff, ← map_sub] at h
  have hk : r-s ∈ LinearMap.ker (gauges P.H).mkQ := by
    rw [Submodule.ker_mkQ]
    exact fixedGauge_reflect P hj h
  rw [LinearMap.mem_ker, map_sub, sub_eq_zero] at hk
  exact hk

theorem coordinates_representative (C : HitchinConnection P D)
    {m : BeltramiRep j} {b : forms J star} {p : forms J id}
    (h : Semiharmonic P m b p) :
    tangentCoordinates C (jetClass C (writeJet C h.closed)) =
      jointClass P (representative h) :=
  congrArg (jointGauges P).mkQ (read_write C h.closed)

/-- Li–Sheng, proof of Proposition 6.25, line 2761. For the stable
Higgs bundle use its chosen Hitchin connection C. Opposite Beltrami
components cancel in the real half-sum of the two tangent classes.
The displayed representative has zero curve component, satisfies
both fixed-fiber harmonic equations, and is the image of the indicated
fixed-curve deformation class. The calculation applies to all Hitchin
solutions for which the two representatives are given. -/
private theorem averageInFrames (P : HiggsData J) (C : HitchinConnection P D)
    (μ : BeltramiRep j) (u v : ModuliTangent C)
    (β γ : forms J star) (ψ η : forms J id)
    (hu : Semiharmonic P μ β ψ)
    (hv : Semiharmonic P (minusBeltrami μ) γ η)
    (eu : jetClass C (writeJet C hu.closed) = u)
    (ev : jetClass C (writeJet C hv.closed) = v) :
    let t := (2 : ℝ)⁻¹
    let b := (t : ℂ) • (β + γ)
    let p := (t : ℂ) • (ψ + η)
    let w := t • (u + v)
    curveDifferential C u = classOf μ ∧
    curveDifferential C v = classOf (minusBeltrami μ) ∧
    curveDifferential C w = classOf (zeroBase j) ∧
    tangentCoordinates C w ∈ LinearMap.ker (df P) ∧
    (∃ h : Semiharmonic P (zeroBase j) b p,
      representative h = (t : ℂ) • (representative hu + representative hv) ∧
      jetClass C (writeJet C h.closed) = w) ∧
    HarmonicPair P b p ∧
    ∃ y : cycles P.H, y.val = (b.val, p.val) ∧
      includeFiber C ((gauges P.H).mkQ y) = w := by
  intro t b p w
  have eu' : jointClass P (representative hu) = tangentCoordinates C u :=
    (coordinates_representative C hu).symm.trans (congrArg (tangentCoordinates C) eu)
  have ev' : jointClass P (representative hv) = tangentCoordinates C v :=
    (coordinates_representative C hv).symm.trans (congrArg (tangentCoordinates C) ev)
  obtain ⟨_, _, hker, ⟨h, he, hc⟩, hp, y, hy, hf⟩ :=
    averageInChernCoordinates P μ (tangentCoordinates C u) (tangentCoordinates C v)
      β γ ψ η hu hv eu' ev'
  have cw : tangentCoordinates C w =
      (t : ℂ) • (tangentCoordinates C u + tangentCoordinates C v) :=
    coordinates_scaled_sum C t u v
  have hw : jetClass C (writeJet C h.closed) = w :=
    (tangentCoordinates C).injective
      ((coordinates_representative C h).trans (hc.trans cw.symm))
  have du : curveDifferential C u = classOf μ :=
    (congrArg (curveDifferential C) eu.symm).trans
      (curveDifferential_jetClass C (writeJet C hu.closed))
  have dv : curveDifferential C v = classOf (minusBeltrami μ) :=
    (congrArg (curveDifferential C) ev.symm).trans
      (curveDifferential_jetClass C (writeJet C hv.closed))
  have dw : curveDifferential C w = classOf (zeroBase j) :=
    (congrArg (curveDifferential C) hw.symm).trans
      (curveDifferential_jetClass C (writeJet C h.closed))
  refine ⟨du, dv, dw, ?_, ⟨h, he, hw⟩, hp, y, hy, ?_⟩
  · rw [cw]
    exact hker
  · apply (tangentCoordinates C).injective
    exact ((tangentCoordinates C).apply_symm_apply
      (fiberMap P ((gauges P.H).mkQ y))).trans (hf.trans cw.symm)

/-!
Li–Sheng, lines 2674–2682, use the tangent description at a fixed
Hitchin representative of a smooth stable point. We now implement the
equivalence of semiharmonic triples directly by infinitesimal pullback
of the principal complex structure and the Higgs form.

In holomorphic principal coordinates a principal vector field has
coordinate velocity W and frame velocity r. The overlap equation for r
is the logarithmic derivative of the principal transition, as in
`frameTerm_law_iff`. Differentiating dF J₁ = J₂ dF on the antiholomorphic
coordinate gives the two equations in `PullsStructure`. Differentiating
Φ J = iΦ determines the antiholomorphic component of the variation.
The coordinate part of the pullback of Φ is d(ΦW), since Φ is a closed
holomorphic one-form in these frames. The infinitesimal inverse adjoint
action contributes [Φ,r]. These equations give a second description of
the equivalence relation, in the original real variation parameters.
-/

private def twiceI : ℂ := 2 * Complex.I

private theorem twiceI_ne : twiceI ≠ 0 :=
  mul_ne_zero two_ne_zero Complex.I_ne_zero

/-- Recover Φ from the normalized coefficient q used in D″. -/
def fullHiggs (P : HiggsData J) (i : ι) (z : ℂ) : L :=
  twiceI • higgsPart P i z

theorem fullHiggs_holomorphic (C : HitchinConnection P D) (i : ι) (z : ℂ)
    (hz : z ∈ (j.e i).target) : DbarAt (fullHiggs P i) z 0 := by
  have h := DbarAt.scale (C.holomorphic i z hz) twiceI
  rw [smul_zero] at h
  exact h

/-- Linearization of the type condition for the original Higgs form. -/
theorem type_variation_iff (P : HiggsData J) (m : BeltramiRep j)
    (i : ι) (z : ℂ) (y : L) :
    (-Complex.I) • y + m.v i z • fullHiggs P i z = Complex.I • y ↔
      y = beltramiHiggs P m i z := by
  have e : m.v i z • fullHiggs P i z = twiceI • beltramiHiggs P m i z := by
    change m.v i z • (twiceI • higgsPart P i z) =
      twiceI • (m.v i z • higgsPart P i z)
    rw [smul_smul, smul_smul, mul_comm]
  rw [e, neg_smul, add_comm, ← sub_eq_add_neg, sub_eq_iff_eq_add]
  have h2 : Complex.I • y + Complex.I • y = twiceI • y := by
    rw [twiceI, two_mul, add_smul]
  rw [h2]
  constructor
  · intro h
    have he := congrArg (fun v : L => twiceI⁻¹ • v) h
    simp only [smul_smul, inv_mul_cancel₀ twiceI_ne, one_smul] at he
    exact he.symm
  · intro h
    exact congrArg (fun v : L => twiceI • v) h.symm

/-- The horizontal and vertical entries of the first-order equation
intertwining the principal complex structures. -/
def PullsStructure (m n : ℂ) (b c : L) (u : ℂ) (v : L) : Prop :=
  m + (-Complex.I) * u = Complex.I * u + n ∧
    b + (-Complex.I) • v = Complex.I • v + c

private theorem moveVelocity {M : Type*} [AddCommGroup M] (x y s : M) :
    x + -s = s + y ↔ x - y = s + s := by
  rw [← sub_eq_add_neg, sub_eq_iff_eq_add, sub_eq_iff_eq_add,
    add_right_comm s y s]

private theorem pullsStructure_iff {m n u : ℂ} {b c v : L} :
    PullsStructure m n b c u v ↔
      m - n = twiceI * u ∧ b - c = twiceI • v := by
  simp only [PullsStructure, twiceI, neg_mul, neg_smul, moveVelocity,
    two_mul, add_mul, add_smul]

/-- Pullback of the two components of the Higgs variation. The first
two equations impose the type condition on the two variations. The
next two differentiate the contraction of Φ with the coordinate field. -/
def PullsHiggs (P : HiggsData J) (i : ι) (z : ℂ) (m n : BeltramiRep j)
    (W : ℂ → ℂ) (r p q : L) : Prop :=
  ∃ y y' a b : L,
    (-Complex.I) • y + m.v i z • fullHiggs P i z = Complex.I • y ∧
    (-Complex.I) • y' + n.v i z • fullHiggs P i z = Complex.I • y' ∧
    DbarAt (fun w => W w • fullHiggs P i w) z a ∧
    DzAt (fun w => W w • fullHiggs P i w) z b ∧
    y = a + y' ∧ p = b + ⁅fullHiggs P i z, r⁆ + q

private theorem pullsHiggs_iff {i : ι} {z : ℂ} {m n : BeltramiRep j}
    {W : ℂ → ℂ} {r p q : L} :
    PullsHiggs P i z m n W r p q ↔
      DbarAt (fun w => W w • fullHiggs P i w) z
        (beltramiHiggs P m i z - beltramiHiggs P n i z) ∧
      DzAt (fun w => W w • fullHiggs P i w) z
        (p - q - ⁅fullHiggs P i z, r⁆) := by
  constructor
  · rintro ⟨y, y', a, b, hy, hy', ha, hb, e, f⟩
    rw [← (type_variation_iff P m i z y).mp hy,
      ← (type_variation_iff P n i z y').mp hy', e, f]
    simpa only [add_sub_cancel_right] using And.intro ha hb
  · rintro ⟨ha, hb⟩
    refine ⟨beltramiHiggs P m i z, beltramiHiggs P n i z, _, _,
      (type_variation_iff P m i z _).mpr rfl,
      (type_variation_iff P n i z _).mpr rfl, ha, hb, ?_, ?_⟩
    · rw [sub_add_cancel]
    · rw [sub_add_cancel, sub_add_cancel]

private def scaleFrameField {W : TangentField j} (c : ℂ)
    (r : FrameTerm D (fieldSymbol W)) :
    FrameTerm D (fieldSymbol (mulField c W)) where
  val i z := c • r.val i z
  off i z hz := by rw [r.off i z hz, smul_zero]
  smooth i z hz l := by
    have hc : ContDiffAt ℝ ∞ (fun _ : ℂ => c) z := contDiffAt_const
    simp only [map_smul, smul_eq_mul]
    exact hc.mul (r.smooth i z hz l)
  law i k x hi hk := by
    change c • r.val i (j.e i x) = (1 : ℂ) •
      J.g i k x (c • r.val k (j.e k x)) +
        (c * W.v i (j.e i x)) • D.delta i k x
    rw [r.law i k x hi hk]
    simp only [fieldSymbol, one_smul, smul_add, map_smul, mul_smul]

/-- Infinitesimal isomorphism of the original pair (J,Φ), covering an
infinitesimal change of the marked curve. Both velocities are global
by their transition laws. -/
def PrincipalPullback (a b : FrameDeformation P D) : Prop :=
  ∃ (W : TangentField j) (r : FrameTerm D (fieldSymbol W)),
    ∀ i z, z ∈ (j.e i).target → ∃ (u : ℂ) (v : L),
      ScalarBar (W.v i) z u ∧ DbarAt (r.val i) z v ∧
      PullsStructure (a.m.v i z) (b.m.v i z) (a.B.val i z) (b.B.val i z) u v ∧
      PullsHiggs P i z a.m b.m (W.v i) (r.val i z) (a.p.val i z) (b.p.val i z)

/-- The real velocities W,r give the normalized operator parameters
2iW,2ir. Conversely every operator isomorphism yields these real
principal velocities after dividing by 2i. -/
theorem pullback_iff_frameIso (C : HitchinConnection P D)
    (a b : FrameDeformation P D) : PrincipalPullback a b ↔ FrameIso a b := by
  constructor
  · rintro ⟨W, r, h⟩
    let V := mulField twiceI W
    let s := scaleFrameField twiceI r
    refine ⟨V, s, ?_⟩
    intro i z hz
    obtain ⟨u, v, hu, hv, hJ, hΦ⟩ := h i z hz
    obtain ⟨em, eB⟩ := pullsStructure_iff.mp hJ
    have hm : ScalarBar (V.v i) z (a.m.v i z - b.m.v i z) := by
      rw [em]
      exact hu.scale twiceI
    have hs : DbarAt (s.val i) z (a.B.val i z - b.B.val i z) := by
      rw [eB]
      exact DbarAt.scale hv twiceI
    have ef : (fun w => V.v i w • higgsPart P i w) =
        fun w => W.v i w • fullHiggs P i w := by
      funext w
      change (twiceI * W.v i w) • higgsPart P i w =
        W.v i w • (twiceI • higgsPart P i w)
      rw [mul_comm twiceI, mul_smul]
    have ek : ⁅higgsPart P i z, s.val i z⁆ =
        ⁅fullHiggs P i z, r.val i z⁆ := by
      change ⁅higgsPart P i z, twiceI • r.val i z⁆ =
        ⁅twiceI • higgsPart P i z, r.val i z⁆
      rw [lie_smul, smul_lie]
    refine ⟨hm, (intertwines_iff C (a.B.val i z) (b.B.val i z) hm
      (s.smooth i z hz)).mpr hs, ?_⟩
    rw [ef, ek]
    exact pullsHiggs_iff.mp hΦ
  · rintro ⟨V, s, h⟩
    let W := mulField twiceI⁻¹ V
    let r := scaleFrameField twiceI⁻¹ s
    refine ⟨W, r, ?_⟩
    intro i z hz
    obtain ⟨hm, hsec, h0, h1⟩ := h i z hz
    have hs := (intertwines_iff C (a.B.val i z) (b.B.val i z) hm
      (s.smooth i z hz)).mp hsec
    refine ⟨twiceI⁻¹ * (a.m.v i z - b.m.v i z),
      twiceI⁻¹ • (a.B.val i z - b.B.val i z),
      hm.scale (twiceI⁻¹), DbarAt.scale hs (twiceI⁻¹), ?_, ?_⟩
    · apply pullsStructure_iff.mpr
      constructor
      · rw [← mul_assoc, mul_inv_cancel₀ twiceI_ne, one_mul]
      · rw [smul_smul, mul_inv_cancel₀ twiceI_ne, one_smul]
    · apply pullsHiggs_iff.mpr
      have ef : (fun w => W.v i w • fullHiggs P i w) =
          fun w => V.v i w • higgsPart P i w := by
        funext w
        change (twiceI⁻¹ * V.v i w) • (twiceI • higgsPart P i w) =
          V.v i w • higgsPart P i w
        rw [smul_smul, mul_comm (twiceI⁻¹), mul_assoc,
          inv_mul_cancel₀ twiceI_ne, mul_one]
      have ek : ⁅fullHiggs P i z, r.val i z⁆ =
          ⁅higgsPart P i z, s.val i z⁆ := by
        change ⁅twiceI • higgsPart P i z, twiceI⁻¹ • s.val i z⁆ =
          ⁅higgsPart P i z, s.val i z⁆
        rw [smul_lie, lie_smul, smul_smul, mul_inv_cancel₀ twiceI_ne, one_smul]
      rw [ef, ek]
      exact ⟨h0, h1⟩

/-- The first-order principal deformation of a semiharmonic triple. -/
def semiJet (C : HitchinConnection P D) (a : semiharmonicTriples P) :
    FrameDeformation P D := writeJet C (recoverSemiharmonic a).closed

theorem coordinates_semiJet (C : HitchinConnection P D)
    (a : semiharmonicTriples P) :
    tangentCoordinates C (jetClass C (semiJet C a)) = jointClass P a := by
  obtain ⟨m, b, p, h, e⟩ := a.property
  have he : a = representative h := Subtype.ext e
  rw [he]
  exact coordinates_representative C h

/-- The infinitesimal principal orbit on semiharmonic representatives
agrees exactly with the joint Dolbeault gauge relation. -/
theorem pullback_iff_joint (C : HitchinConnection P D)
    (a b : semiharmonicTriples P) :
    PrincipalPullback (semiJet C a) (semiJet C b) ↔
      jointClass P a = jointClass P b := by
  rw [pullback_iff_frameIso C, ← jetClass_eq_iff C,
    ← coordinates_semiJet C a, ← coordinates_semiJet C b]
  constructor
  · intro h
    exact congrArg (tangentCoordinates C) h
  · intro h
    exact (tangentCoordinates C).injective h

private theorem pullback_zero_iff (C : HitchinConnection P D)
    (a : semiharmonicTriples P) :
    PrincipalPullback (semiJet C a) (semiJet C 0) ↔ jointClass P a = 0 := by
  rw [pullback_iff_joint, map_zero]

/-- Semiharmonic infinitesimal variations induced by principal
coordinate and frame changes of the fixed pair. -/
def orbitDirections (C : HitchinConnection P D) :
    Submodule ℂ (semiharmonicTriples P) where
  carrier := {a | PrincipalPullback (semiJet C a) (semiJet C 0)}
  zero_mem' := (pullback_iff_joint C 0 0).mpr rfl
  add_mem' := by
    intro a b ha hb
    apply (pullback_zero_iff C (a + b)).mpr
    rw [map_add, (pullback_zero_iff C a).mp ha,
      (pullback_zero_iff C b).mp hb, zero_add]
  smul_mem' := by
    intro c a ha
    apply (pullback_zero_iff C (c • a)).mpr
    rw [map_smul, (pullback_zero_iff C a).mp ha, smul_zero]

/-- Li–Sheng, line 2677. Realize the quotient of semiharmonic triples
by infinitesimal principal pullbacks as their image in the joint
Dolbeault quotient. The comparison `pullback_iff_joint` identifies
precisely the representatives with the same image. -/
def semiharmonicClasses (_C : HitchinConnection P D) :
    Submodule ℂ (JointTangent P) :=
  LinearMap.range (jointClass P)

abbrev SemiharmonicTangent (C : HitchinConnection P D) :=
  ↥(semiharmonicClasses C)

instance realSemiharmonicTangent (C : HitchinConnection P D) :
    Module ℝ (SemiharmonicTangent C) :=
  Module.compHom (SemiharmonicTangent C) (algebraMap ℝ ℂ)

def tangentClass (C : HitchinConnection P D) :
    (semiharmonicTriples P) →ₗ[ℂ] SemiharmonicTangent C :=
  (jointClass P).rangeRestrict

theorem tangentClass_surjective (C : HitchinConnection P D) :
    Function.Surjective (tangentClass C) := by
  intro u
  have hu : u.val ∈ LinearMap.range (jointClass P) := u.property
  obtain ⟨a, ha⟩ := LinearMap.mem_range.mp hu
  exact ⟨a, Subtype.ext ha⟩

/-- Equality of tangent classes is precisely infinitesimal pullback,
including the action on the base curve. -/
theorem tangentClass_eq_iff (C : HitchinConnection P D)
    (a b : semiharmonicTriples P) :
    tangentClass C a = tangentClass C b ↔
      PrincipalPullback (semiJet C a) (semiJet C b) := by
  rw [pullback_iff_joint C a b]
  constructor
  · intro h
    exact congrArg (fun u : SemiharmonicTangent C => u.val) h
  · intro h
    exact Subtype.ext h

/-- The kernel of the surjective class map is exactly the
infinitesimal orbit of the original principal pair. -/
theorem tangentClass_ker (C : HitchinConnection P D) :
    LinearMap.ker (tangentClass C) = orbitDirections C := by
  apply SetLike.ext
  intro a
  change tangentClass C a = 0 ↔ PrincipalPullback (semiJet C a) (semiJet C 0)
  simpa only [map_zero] using tangentClass_eq_iff C a 0

def sliceCoordinates (C : HitchinConnection P D) :
    SemiharmonicTangent C →ₗ[ℂ] JointTangent P :=
  (semiharmonicClasses C).subtype

theorem sliceCoordinates_class (C : HitchinConnection P D)
    (a : semiharmonicTriples P) :
    sliceCoordinates C (tangentClass C a) = jointClass P a := rfl

theorem sliceCoordinates_injective (C : HitchinConnection P D) :
    Function.Injective (sliceCoordinates C) := by
  intro u v h
  exact Subtype.ext h

/-- Forget the harmonic gauge condition while retaining the geometric
first-order deformation class. -/
def inFrames (C : HitchinConnection P D) (u : SemiharmonicTangent C) :
    ModuliTangent C := (tangentCoordinates C).symm (sliceCoordinates C u)

theorem inFrames_class (C : HitchinConnection P D)
    (a : semiharmonicTriples P) :
    inFrames C (tangentClass C a) = jetClass C (semiJet C a) := by
  apply (tangentCoordinates C).injective
  rw [inFrames, Equiv.apply_symm_apply, sliceCoordinates_class C a,
    coordinates_semiJet C a]

theorem inFrames_rep (C : HitchinConnection P D)
    {m : BeltramiRep j} {b : forms J star} {p : forms J id}
    (h : Semiharmonic P m b p) :
    inFrames C (tangentClass C (representative h)) =
      jetClass C (writeJet C h.closed) :=
  inFrames_class C (representative h)

theorem inFrames_injective (C : HitchinConnection P D) :
    Function.Injective (inFrames C) := by
  intro u v h
  exact sliceCoordinates_injective C ((tangentCoordinates C).symm.injective h)

/-- The comparison covers exactly the frame classes admitting the
representatives specified in the tangent description. -/
theorem inFrames_range (C : HitchinConnection P D) (x : ModuliTangent C) :
    (∃ u : SemiharmonicTangent C, inFrames C u = x) ↔
      ∃ (m : BeltramiRep j) (b : forms J star) (p : forms J id)
        (h : Semiharmonic P m b p), jetClass C (writeJet C h.closed) = x := by
  constructor
  · rintro ⟨u, rfl⟩
    obtain ⟨a, rfl⟩ := tangentClass_surjective C u
    exact ⟨curvePart a, a.val.2.1, a.val.2.2, recoverSemiharmonic a,
      (inFrames_class C a).symm⟩
  · rintro ⟨m, b, p, h, rfl⟩
    exact ⟨tangentClass C (representative h), inFrames_rep C h⟩

theorem inFrames_scaled_sum (C : HitchinConnection P D) (t : ℝ)
    (u v : SemiharmonicTangent C) :
    inFrames C (t • (u + v)) = t • (inFrames C u + inFrames C v) := by
  change inFrames C ((t : ℂ) • (u + v)) = _
  apply (tangentCoordinates C).injective
  rw [coordinates_scaled_sum]
  simpa only [inFrames, Equiv.apply_symm_apply] using
    (mapScaledSum (sliceCoordinates C) (t : ℂ) u v)

/-- The differential of the projection sends a class to the induced
first-order deformation of its marked curve. -/
def forgetCurve (C : HitchinConnection P D) (u : SemiharmonicTangent C) :
    RealTangent j := curveDifferential C (inFrames C u)

def tangentProjection (C : HitchinConnection P D) :
    SemiharmonicTangent C →ₗ[ℂ] BaseTangent j :=
  (df P).comp (sliceCoordinates C)

theorem forgetCurve_class (C : HitchinConnection P D)
    (a : semiharmonicTriples P) :
    forgetCurve C (tangentClass C a) = classOf (curvePart a) :=
  (congrArg (curveDifferential C) (inFrames_class C a)).trans
    (curveDifferential_jetClass C (semiJet C a))

theorem tangentProjection_comparison (C : HitchinConnection P D)
    (u : SemiharmonicTangent C) :
    tangentProjection C u = baseEquiv j (forgetCurve C u) := by
  have h := df_comparison C (inFrames C u)
  rw [inFrames, Equiv.apply_symm_apply] at h
  exact h

/-- Li–Sheng, Joint moduli spaces of stable Higgs bundles, proof of
Proposition 6.25, line 2761. At the fixed Hitchin representative of
the smooth stable point, take two real tangent classes with opposite
Beltrami components. Their real half-sum is vertical. Its displayed
representative is semiharmonic and its two form components satisfy
both fixed-curve harmonic equations. The fixed-curve deformation class
maps to precisely this average. -/
theorem oppositeBaseHarmonicAverage (P : HiggsData J) (C : HitchinConnection P D)
    (μ : BeltramiRep j) (u v : SemiharmonicTangent C)
    (β γ : forms J star) (ψ η : forms J id)
    (hu : Semiharmonic P μ β ψ)
    (hv : Semiharmonic P (minusBeltrami μ) γ η)
    (eu : tangentClass C (representative hu) = u)
    (ev : tangentClass C (representative hv) = v) :
    let t := (2 : ℝ)⁻¹
    let b := (t : ℂ) • (β + γ)
    let p := (t : ℂ) • (ψ + η)
    let w := t • (u + v)
    forgetCurve C u = classOf μ ∧
    forgetCurve C v = classOf (minusBeltrami μ) ∧
    forgetCurve C w = classOf (zeroBase j) ∧
    w ∈ LinearMap.ker (tangentProjection C) ∧
    inFrames C w = t • (inFrames C u + inFrames C v) ∧
    (∃ h : Semiharmonic P (zeroBase j) b p,
      representative h = (t : ℂ) • (representative hu + representative hv) ∧
      tangentClass C (representative h) = w ∧
      jetClass C (writeJet C h.closed) = inFrames C w) ∧
    HarmonicPair P b p ∧
    ∃ y : cycles P.H, y.val = (b.val, p.val) ∧
      includeFiber C ((gauges P.H).mkQ y) = inFrames C w := by
  intro t b p w
  have eu' : jetClass C (writeJet C hu.closed) = inFrames C u :=
    (inFrames_rep C hu).symm.trans (congrArg (inFrames C) eu)
  have ev' : jetClass C (writeJet C hv.closed) = inFrames C v :=
    (inFrames_rep C hv).symm.trans (congrArg (inFrames C) ev)
  have ew : inFrames C w = t • (inFrames C u + inFrames C v) :=
    inFrames_scaled_sum C t u v
  obtain ⟨du, dv, dw, _, ⟨h, he, hw⟩, hp, y, hy, hf⟩ :=
    averageInFrames P C μ (inFrames C u) (inFrames C v) β γ ψ η hu hv eu' ev'
  have hframe : jetClass C (writeJet C h.closed) = inFrames C w :=
    hw.trans ew.symm
  have ht : tangentClass C (representative h) = w :=
    inFrames_injective C ((inFrames_rep C h).trans hframe)
  have dw' : forgetCurve C w = classOf (zeroBase j) :=
    (congrArg (curveDifferential C) ew).trans dw
  have hz : baseEquiv j (classOf (zeroBase j)) = 0 := by
    change (baseChanges j).mkQ (0 : baseForms j) = 0
    exact map_zero _
  have hk : w ∈ LinearMap.ker (tangentProjection C) :=
    LinearMap.mem_ker.mpr ((tangentProjection_comparison C w).trans
      ((congrArg (baseEquiv j) dw').trans hz))
  exact ⟨du, dv, dw', hk, ew, ⟨h, he, ht, hframe⟩, hp, y, hy, hf.trans ew.symm⟩

end ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault

end
