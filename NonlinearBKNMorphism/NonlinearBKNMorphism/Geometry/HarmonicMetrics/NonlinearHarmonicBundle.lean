import NonlinearBKNMorphism.Geometry.HarmonicMetrics.UnitaryReconstruction

noncomputable section

open NonlinearHodge.PaperGeometry TopologicalSpace
open scoped Manifold Topology ContDiff BigOperators

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000

namespace ComplexFiberBundle.Geometry.HarmonicMetrics

/-!
Li–Sheng, arXiv:2602.13838v3, Definition 6.33, lines 2863–2865.

Section 5 (line 1892) fixes a compatible unitary atlas class and its
real symmetry space. We use one representative of that class throughout.
Section 6.1 (line 2267) fixes two reference Dolbeault operators, here
represented by real splittings. These are the conventions of the two
branches of the Simpson mechanism.

The compatibility proposition quantifies over the effective twist,
its inverse and the common fiber metric. In the twisted branch the
symplectic almost connection is chosen for this metric (lines 2283–2285).
Both directions use the same lift, norm and references (line 2327).
The ordinary branch uses the same descended real symmetry bundle for
the Chern coefficients and Higgs conjugation. No independence under
replacement by inequivalent atlases or different references is assumed.

The parent Theorem 1.16 (= 6.32) additionally needs the moduli spaces,
the comparison and the geometric input for arbitrary curve families.
This file supplies the definition used to state that geometric result.
-/

universe u

namespace Simpson

section Calculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

private theorem twistedAlgebra (b j : E → E) (dA dB conjugate p c t : E)
    (k : ℝ) (hn : (k : ℂ) ≠ 0) (lb : realLinear b) (lj : realLinear j)
    (leftD : j (b dA) = dA) (leftP : j (b (p - c)) = p - c)
    (rightD : b (j (dB + conjugate)) = dB + conjugate)
    (rightT : b (j t) = t) :
    (dB = b dA - conjugate ∧ t = (k : ℂ)⁻¹ • b (p - c)) ↔
      dA = j (dB + conjugate) ∧ p = c + (k : ℂ) • j t := by
  constructor
  · rintro ⟨hD, ht⟩
    have he : (k : ℂ) • t = b (p - c) := by
      rw [ht, smul_smul, mul_inv_cancel₀ hn, one_smul]
    constructor
    · rw [eq_sub_iff_add_eq.mp hD, leftD]
    · rw [← lj.2 k t, he, leftP, add_comm c, sub_add_cancel]
  · rintro ⟨hD, hp⟩
    constructor
    · apply eq_sub_iff_add_eq.mpr
      rw [hD, rightD]
    · have hpc : p - c = (k : ℂ) • j t :=
        sub_eq_iff_eq_add.mpr (hp.trans (add_comm _ _))
      rw [hpc, lb.2 k (j t), rightT, smul_smul, inv_mul_cancel₀ hn, one_smul]

end Calculus

/-! Twisted Simpson mechanism, §6.1, lines 2267–2327. -/

/-- The nonnegative bounds for the vertical operator norm of J_A − J_B
with respect to g at x. The least such bound gives the pointwise norm. -/
def metricBounds (X S : ComplexManifold.{u}) (f : X.carrier → S.carrier)
    (J : Family X X) (g : Tensor2 X) (x : X.carrier) : Set ℝ :=
  {c : ℝ | 0 ≤ c ∧ ∀ v : X.model, Vertical X S f x v →
    g x (Complex.I • v - J x v) (Complex.I • v - J x v) ≤ c ^ 2 * g x v v}

/-- The operator norm is positive and smooth as required at line 2283. -/
def PositiveSmoothNorm (X S : ComplexManifold.{u}) (f : X.carrier → S.carrier)
    (J : Family X X) (g : Tensor2 X) (r : X.carrier → ℝ) : Prop :=
  (∀ x, 0 < r x) ∧
  (∀ x, scalarSmoothAt (fun z => r (unchart X x z)) (center X x)) ∧
  ∀ x, IsLeast (metricBounds X S f J g x) (r x)

/-- The norm appearing in the two reconstruction formulas is forced. -/
theorem norm_unique (X S : ComplexManifold.{u}) (f : X.carrier → S.carrier)
    (J : Family X X) (g : Tensor2 X) (r q : X.carrier → ℝ)
    (hr : PositiveSmoothNorm X S f J g r) (hq : PositiveSmoothNorm X S f J g q) :
    r = q := by
  funext x
  have a := hr.2.2 x
  have b := hq.2.2 x
  exact le_antisymm (a.2 b.1) (b.2 a.1)

theorem norm_of_constant_stretch (X S : ComplexManifold.{u})
    (f : X.carrier → S.carrier) (J : Family X X) (g : Tensor2 X)
    (x : X.carrier) (q : ℝ) (hq : 0 ≤ q)
    (hne : ∃ v, Vertical X S f x v ∧ 0 < g x v v)
    (hs : ∀ v, Vertical X S f x v →
      g x (Complex.I • v - J x v) (Complex.I • v - J x v) = q ^ 2 * g x v v) :
    IsLeast (metricBounds X S f J g x) q := by
  refine ⟨⟨hq, fun v hv => (hs v hv).le⟩, ?_⟩
  intro c hc
  obtain ⟨v, hv, hp⟩ := hne
  have hb : q ^ 2 * g x v v ≤ c ^ 2 * g x v v :=
    (hs v hv).symm.le.trans (hc.2 v hv)
  exact (sq_le_sq₀ hq hc.1).mp (le_of_mul_le_mul_right hb hp)

/-- The B-conjugate of t has complexified coordinates (t + i J_B t)/2.
Applying i J_A and projecting to the B holomorphic tangent gives the
following real-coordinate expression. -/
def twistedConjugate (X : ComplexManifold.{u}) (J : Family X X)
    (x : X.carrier) (t : X.model) : X.model :=
  (2 : ℂ)⁻¹ • (J x (Complex.I • t) - Complex.I • J x t)

/-- Choices for a single application of both twisted reconstruction
formulas. The symplectic condition on the lift uses the common metric. -/
structure TwistedContext (X S : ComplexManifold.{u})
    (f : X.carrier → S.carrier) where
  reference : ReferencePair X S f
  lift : ComplexFamily X S

/-- The two reconstruction formulas from the flat connection. -/
def FromFlat (X S : ComplexManifold.{u}) (f : X.carrier → S.carrier)
    (R : ReferencePair X S f) (H C : ComplexFamily X S)
    (J : Family X X) (theta : Family X S) (beta : Family X X)
    (r : X.carrier → ℝ) : Prop :=
  ∀ x v,
    dbarDifference X S J R.B x v =
      beta x (dbarDifference X S (complexA X) R.A x v) -
        twistedConjugate X J x (theta x v) ∧
    theta x v = ((2 * r x : ℝ) : ℂ)⁻¹ • beta x (H x v - C x v)

/-- The two reconstruction formulas from the Higgs structure. -/
def FromHiggs (X S : ComplexManifold.{u}) (f : X.carrier → S.carrier)
    (R : ReferencePair X S f) (H C : ComplexFamily X S)
    (J : Family X X) (theta : Family X S) (inverse : Family X X)
    (r : X.carrier → ℝ) : Prop :=
  ∀ x v,
    dbarDifference X S (complexA X) R.A x v =
      inverse x (dbarDifference X S J R.B x v + twistedConjugate X J x (theta x v)) ∧
    H x v = C x v + ((2 * r x : ℝ) : ℂ) • inverse x (theta x v)

/-- Once the A reference class and twist are fixed, the forward
Dolbeault equation forces the B reference class. In particular the
second reference operator cannot be discarded from the criterion. -/
theorem referenceB_forced (X S : ComplexManifold.{u})
    (f : X.carrier → S.carrier) (R R' : ReferencePair X S f)
    (H C : ComplexFamily X S) (J : Family X X) (theta : Family X S)
    (beta : Family X X) (r : X.carrier → ℝ)
    (ha : antiComponent X S (complexA X) R.A = antiComponent X S (complexA X) R'.A)
    (hf : FromFlat X S f R H C J theta beta r)
    (hf' : FromFlat X S f R' H C J theta beta r) :
    antiComponent X S J R.B = antiComponent X S J R'.B := by
  funext x v
  have hp := (hf x v).1
  have hq := (hf' x v).1
  unfold dbarDifference at hp hq
  rw [ha] at hp
  have hn := hp.trans hq.symm
  simpa only [neg_neg] using congrArg (fun z : X.model => -z) hn

/-- The reverse equation forces the symplectic lift for a given
inverse twisting isomorphism and norm. -/
theorem twisted_lift_forced (X S : ComplexManifold.{u})
    (f : X.carrier → S.carrier) (R : ReferencePair X S f)
    (H C : ComplexFamily X S) (J : Family X X) (theta : Family X S)
    (inverse : Family X X) (r : X.carrier → ℝ)
    (h : FromHiggs X S f R H C J theta inverse r) (x : X.carrier) (v : S.model) :
    C x v = H x v - ((2 * r x : ℝ) : ℂ) • inverse x (theta x v) :=
  eq_sub_iff_add_eq.mpr (h x v).2.symm

/-- Both directions hold for precisely the same auxiliary choices.
The inverse identities are applied only to vertical vectors. -/
theorem fixed_reconstruction_iff (X S : ComplexManifold.{u})
    (f : X.carrier → S.carrier) (R : ReferencePair X S f)
    (H C : ComplexFamily X S) (J : Family X X) (theta : Family X S)
    (g : Tensor2 X) (beta inverse : Family X X) (r : X.carrier → ℝ)
    (hH : FlatHolomorphic X S f H) (hT : HolomorphicHiggs X S f J theta)
    (hi : IsometricTwist X S f H J g beta inverse)
    (hA : VerticalZeroOne X S f (complexA X) (antiComponent X S (complexA X) R.A))
    (hB : VerticalZeroOne X S f J (antiComponent X S J R.B))
    (hC : SymplecticLift X S f g C) (hr : PositiveSmoothNorm X S f J g r) :
    FromFlat X S f R H C J theta beta r ↔ FromHiggs X S f R H C J theta inverse r := by
  unfold FromFlat FromHiggs
  refine forall_congr' fun x => ?_
  refine forall_congr' fun v => ?_
  have va : Vertical X S f x (dbarDifference X S (complexA X) R.A x v) := by
    have hv : dHol X S f x (antiComponent X S (complexA X) R.A x v) = 0 :=
      hA.2.2.1 x v
    unfold Vertical dbarDifference
    rw [map_neg, hv, neg_zero]
  have vb : Vertical X S f x
      (dbarDifference X S J R.B x v + twistedConjugate X J x (theta x v)) := by
    have hv : dHol X S f x (antiComponent X S J R.B x v) = 0 := hB.2.2.1 x v
    unfold Vertical dbarDifference twistedConjugate
    simp only [map_add, map_neg, hv, neg_zero, zero_add, map_smul, map_sub,
      hT.projects, sub_self, smul_zero]
  have vp : Vertical X S f x (H x v - C x v) := by
    have hh : dHol X S f x (H x v) = v := hH.lift.2.2 x v
    have hc : dHol X S f x (C x v) = v := hC.1.2.2 x v
    unfold Vertical
    rw [map_sub, hh, hc, sub_self]
  have hn : ((2 * r x : ℝ) : ℂ) ≠ 0 := by
    intro he
    have hz : 2 * r x = 0 := congrArg Complex.re he
    exact (ne_of_gt (mul_pos zero_lt_two (hr.1 x))) hz
  exact twistedAlgebra (beta x) (inverse x)
    (dbarDifference X S (complexA X) R.A x v) (dbarDifference X S J R.B x v)
    (twistedConjugate X J x (theta x v)) (H x v) (C x v) (theta x v)
    (2 * r x) hn (hi.linear x) (hi.inverseLinear x)
    (hi.leftInv x _ va) (hi.leftInv x _ vp) (hi.rightInv x _ vb)
    (hi.rightInv x _ (hT.vertical x v))

/-- Twisted harmonicity relative to the fixed reference operators and
fixed symplectic almost connection. The same norm, metric and inverse
pair occur in the two directions of line 2327. -/
def TwistedSimpson (X S : ComplexManifold.{u}) (f : X.carrier → S.carrier)
    (R : ReferencePair X S f) (H C : ComplexFamily X S)
    (J : Family X X) (theta : Family X S) (g : Tensor2 X)
    (beta inverse : Family X X) : Prop :=
  VerticalZeroOne X S f (complexA X) (antiComponent X S (complexA X) R.A) ∧
  VerticalZeroOne X S f J (antiComponent X S J R.B) ∧
  SymplecticLift X S f g C ∧
  ∃ r : X.carrier → ℝ, PositiveSmoothNorm X S f J g r ∧
    FromFlat X S f R H C J theta beta r ∧
    FromHiggs X S f R H C J theta inverse r

theorem twistedSimpson_iff_fromFlat (X S : ComplexManifold.{u})
    (f : X.carrier → S.carrier) (R : ReferencePair X S f)
    (H C : ComplexFamily X S) (J : Family X X) (theta : Family X S)
    (g : Tensor2 X) (beta inverse : Family X X)
    (hH : FlatHolomorphic X S f H) (hT : HolomorphicHiggs X S f J theta)
    (hi : IsometricTwist X S f H J g beta inverse) :
    TwistedSimpson X S f R H C J theta g beta inverse ↔
      VerticalZeroOne X S f (complexA X) (antiComponent X S (complexA X) R.A) ∧
      VerticalZeroOne X S f J (antiComponent X S J R.B) ∧
      SymplecticLift X S f g C ∧
      ∃ r : X.carrier → ℝ, PositiveSmoothNorm X S f J g r ∧
        FromFlat X S f R H C J theta beta r := by
  constructor
  · rintro ⟨hA, hB, hC, r, hr, hf, _⟩
    exact ⟨hA, hB, hC, r, hr, hf⟩
  · rintro ⟨hA, hB, hC, r, hr, hf⟩
    refine ⟨hA, hB, hC, r, hr, hf, ?_⟩
    exact (fixed_reconstruction_iff X S f R H C J theta g beta inverse r
      hH hT hi hA hB hC hr).mp hf

/-- Changing representatives within the same two Dolbeault classes
preserves the relation. No equivalence for different reference classes
is used or asserted. -/
theorem twistedSimpson_congr (X S : ComplexManifold.{u})
    (f : X.carrier → S.carrier) (R R' : ReferencePair X S f)
    (H C : ComplexFamily X S) (J : Family X X) (theta : Family X S)
    (g : Tensor2 X) (beta inverse : Family X X)
    (ha : antiComponent X S (complexA X) R.A = antiComponent X S (complexA X) R'.A)
    (hb : antiComponent X S J R.B = antiComponent X S J R'.B) :
    TwistedSimpson X S f R H C J theta g beta inverse ↔
      TwistedSimpson X S f R' H C J theta g beta inverse := by
  unfold TwistedSimpson FromFlat FromHiggs dbarDifference
  rw [ha, hb]

/-! The reconstruction equations with all auxiliary choices specified. -/

abbrev Mechanism (X S : ComplexManifold.{u}) (f : X.carrier → S.carrier) :=
  Sum (OrdinaryContext X S f) (TwistedContext X S f)

/-- The remark following the twisted mechanism determines the branch.
When the vertical complex structures coincide the ordinary formulas
apply with the identity twist. -/
def Reconstructs (X S : ComplexManifold.{u}) (f : X.carrier → S.carrier)
    (M : Mechanism X S f) (H : ComplexFamily X S) (J : Family X X)
    (theta : Family X S) (g : Tensor2 X) (beta inverse : Family X X) : Prop :=
  match M with
  | Sum.inl A => SameVertical X S f J ∧ OrdinarySimpson X S f A H J theta g
  | Sum.inr A => (¬ SameVertical X S f J) ∧
      TwistedSimpson X S f A.reference H A.lift J theta g beta inverse

/-- At the prescribed background there must exist one effective twist,
its inverse and a common fiber metric. Both Kähler conditions and both
reconstruction directions concern these same witnesses. -/
def RelatedWith (X S : ComplexManifold.{u}) (f : X.carrier → S.carrier)
    (M : Mechanism X S f) (H : ComplexFamily X S)
    (J : Family X X) (theta : Family X S) : Prop :=
  ∃ (beta inverse : Family X X) (g : Tensor2 X),
    FiberMetric X S f H g ∧
    FiberKahler X S f H (complexA X) g ∧
    FiberKahler X S f H J g ∧
    IsometricTwist X S f H J g beta inverse ∧
    Effective X S f J beta ∧
    Reconstructs X S f M H J theta g beta inverse

theorem relatedWith_ordinary_iff (X S : ComplexManifold.{u})
    (f : X.carrier → S.carrier) (A : OrdinaryContext X S f)
    (H : ComplexFamily X S) (J : Family X X) (theta : Family X S) :
    RelatedWith X S f (Sum.inl A) H J theta ↔
      SameVertical X S f J ∧
      ∃ (beta inverse : Family X X) (g : Tensor2 X),
        FiberMetric X S f H g ∧
        FiberKahler X S f H (complexA X) g ∧
        FiberKahler X S f H J g ∧
        IsometricTwist X S f H J g beta inverse ∧
        (∀ x u, Vertical X S f x u → beta x u = u) ∧
        OrdinarySimpson X S f A H J theta g := by
  constructor
  · rintro ⟨b, j, g, hg, ha, hb, hi, he, hw⟩
    change SameVertical X S f J ∧ OrdinarySimpson X S f A H J theta g at hw
    rcases he with h | h
    · exact ⟨hw.1, b, j, g, hg, ha, hb, hi, h.2, hw.2⟩
    · exact (h.1 hw.1).elim
  · rintro ⟨hs, b, j, g, hg, ha, hb, hi, he, ho⟩
    refine ⟨b, j, g, hg, ha, hb, hi, Or.inl ⟨hs, he⟩, ?_⟩
    change SameVertical X S f J ∧ OrdinarySimpson X S f A H J theta g
    exact ⟨hs, ho⟩

/-- The full twisted criterion with the quantifier order exposed.
A.reference and A.lift remain fixed on both sides of the equivalence. -/
theorem relatedWith_twisted_iff (X S : ComplexManifold.{u})
    (f : X.carrier → S.carrier) (A : TwistedContext X S f)
    (H : ComplexFamily X S) (J : Family X X) (theta : Family X S)
    (hH : FlatHolomorphic X S f H) (hT : HolomorphicHiggs X S f J theta) :
    RelatedWith X S f (Sum.inr A) H J theta ↔
      ∃ (beta inverse : Family X X) (g : Tensor2 X),
        FiberMetric X S f H g ∧
        FiberKahler X S f H (complexA X) g ∧
        FiberKahler X S f H J g ∧
        IsometricTwist X S f H J g beta inverse ∧
        Effective X S f J beta ∧
        (¬ SameVertical X S f J) ∧
        VerticalZeroOne X S f (complexA X)
          (antiComponent X S (complexA X) A.reference.A) ∧
        VerticalZeroOne X S f J (antiComponent X S J A.reference.B) ∧
        SymplecticLift X S f g A.lift ∧
        ∃ r : X.carrier → ℝ, PositiveSmoothNorm X S f J g r ∧
          FromFlat X S f A.reference H A.lift J theta beta r := by
  unfold RelatedWith
  constructor
  · rintro ⟨b, j, g, hg, ha, hb, hi, he, hw⟩
    change (¬ SameVertical X S f J) ∧
      TwistedSimpson X S f A.reference H A.lift J theta g b j at hw
    exact ⟨b, j, g, hg, ha, hb, hi, he, hw.1,
      (twistedSimpson_iff_fromFlat X S f A.reference H A.lift J theta g b j
        hH hT hi).mp hw.2⟩
  · rintro ⟨b, j, g, hg, ha, hb, hi, he, hs, hf⟩
    refine ⟨b, j, g, hg, ha, hb, hi, he, ?_⟩
    change (¬ SameVertical X S f J) ∧
      TwistedSimpson X S f A.reference H A.lift J theta g b j
    exact ⟨hs, (twistedSimpson_iff_fromFlat X S f A.reference H A.lift J theta g b j
      hH hT hi).mpr hf⟩

/-! The fixed conventions and the choices made for a given metric. -/

/-- A representative of the compatible atlas class in Proposition 4.12.
The actual linear transition maps are determined on overlaps by the
push-forwards and are witnessed inside the compatibility proposition. -/
structure AtlasRepresentative (X S : ComplexManifold.{u})
    (f : X.carrier → S.carrier) where
  Y : ComplexManifold.{u}
  K : SymmetrySpace Y
  atlas : Set (FiberChart X S Y f)

abbrev AtlasRepresentative.TransitionMaps {X S : ComplexManifold.{u}}
    {f : X.carrier → S.carrier} (A : AtlasRepresentative X S f) :=
  FiberChart X S A.Y f → FiberChart X S A.Y f → S.carrier →
    (A.K.model.carrier ≃ₗ[ℝ] A.K.model.carrier)

def AtlasRepresentative.withTransitions {X S : ComplexManifold.{u}}
    {f : X.carrier → S.carrier} (A : AtlasRepresentative X S f)
    (T : A.TransitionMaps) : OrdinaryContext X S f :=
  ⟨A.Y, A.K, A.atlas, T⟩

/-- Section 5 fixes the atlas class and real form. Section 6.1 fixes
only the two reference operators before the metric is chosen. -/
abbrev Background (X S : ComplexManifold.{u}) (f : X.carrier → S.carrier) :=
  Sum (AtlasRepresentative X S f) (ReferencePair X S f)

/-- The ordinary branch uses the push-forwards of the prescribed charts.
In the twisted branch one symplectic lift for g must work simultaneously
in FromFlat and FromHiggs. -/
def ReconstructsAt (X S : ComplexManifold.{u}) (f : X.carrier → S.carrier)
    (M : Background X S f) (H : ComplexFamily X S) (J : Family X X)
    (theta : Family X S) (g : Tensor2 X) (beta inverse : Family X X) : Prop :=
  match M with
  | Sum.inl A => ∃ T : A.TransitionMaps,
      Reconstructs X S f (Sum.inl (A.withTransitions T)) H J theta g beta inverse
  | Sum.inr R => ∃ C : ComplexFamily X S,
      Reconstructs X S f (Sum.inr ⟨R, C⟩) H J theta g beta inverse

/-- The common metric and effective isometry are existential witnesses.
The reconstruction choices dependent on that metric are in ReconstructsAt. -/
def Related (X S : ComplexManifold.{u}) (f : X.carrier → S.carrier)
    (M : Background X S f) (H : ComplexFamily X S)
    (J : Family X X) (theta : Family X S) : Prop :=
  ∃ (beta inverse : Family X X) (g : Tensor2 X),
    FiberMetric X S f H g ∧
    FiberKahler X S f H (complexA X) g ∧
    FiberKahler X S f H J g ∧
    IsometricTwist X S f H J g beta inverse ∧
    Effective X S f J beta ∧
    ReconstructsAt X S f M H J theta g beta inverse

theorem related_ordinary (X S : ComplexManifold.{u})
    (f : X.carrier → S.carrier) (A : AtlasRepresentative X S f)
    (H : ComplexFamily X S) (J : Family X X) (theta : Family X S) :
    Related X S f (Sum.inl A) H J theta ↔
      ∃ T : A.TransitionMaps,
        RelatedWith X S f (Sum.inl (A.withTransitions T)) H J theta := by
  constructor
  · rintro ⟨b, j, g, hg, ha, hb, hi, he, hw⟩
    obtain ⟨T, ht⟩ := hw
    exact ⟨T, b, j, g, hg, ha, hb, hi, he, ht⟩
  · rintro ⟨T, b, j, g, hg, ha, hb, hi, he, ht⟩
    exact ⟨b, j, g, hg, ha, hb, hi, he, T, ht⟩

/-- The two references remain fixed while the lift is selected jointly
with the reconstruction witnesses. -/
theorem related_twisted (X S : ComplexManifold.{u})
    (f : X.carrier → S.carrier) (R : ReferencePair X S f)
    (H : ComplexFamily X S) (J : Family X X) (theta : Family X S) :
    Related X S f (Sum.inr R) H J theta ↔
      ∃ C : ComplexFamily X S,
        RelatedWith X S f (Sum.inr ⟨R, C⟩) H J theta := by
  constructor
  · rintro ⟨b, j, g, hg, ha, hb, hi, he, hw⟩
    obtain ⟨C, hc⟩ := hw
    exact ⟨C, b, j, g, hg, ha, hb, hi, he, hc⟩
  · rintro ⟨C, b, j, g, hg, ha, hb, hi, he, hc⟩
    exact ⟨b, j, g, hg, ha, hb, hi, he, C, hc⟩

/-- Once the metric and inverse twist have been selected, the reverse
formula forces the common lift. This uniqueness is internal to the
existence assertion for that particular metric and twist. -/
theorem reconstructsAt_twisted_iff_unique (X S : ComplexManifold.{u})
    (f : X.carrier → S.carrier) (R : ReferencePair X S f)
    (H : ComplexFamily X S) (J : Family X X) (theta : Family X S)
    (g : Tensor2 X) (beta inverse : Family X X) :
    ReconstructsAt X S f (Sum.inr R) H J theta g beta inverse ↔
      ∃! C : ComplexFamily X S, (¬ SameVertical X S f J) ∧
        TwistedSimpson X S f R H C J theta g beta inverse := by
  change (∃ C : ComplexFamily X S, (¬ SameVertical X S f J) ∧
    TwistedSimpson X S f R H C J theta g beta inverse) ↔ _
  constructor
  · rintro ⟨C, hC⟩
    refine ⟨C, hC, ?_⟩
    intro D hD
    obtain ⟨_, _, _, r, hr, _, hc⟩ := hC.2
    obtain ⟨_, _, _, q, hq, _, hd⟩ := hD.2
    have he : q = r := norm_unique X S f J g q r hq hr
    subst q
    funext x
    apply ContinuousLinearMap.ext
    intro v
    exact (twisted_lift_forced X S f R H D J theta inverse r hd x v).trans
      (twisted_lift_forced X S f R H C J theta inverse r hc x v).symm
  · rintro ⟨C, hC, _⟩
    exact ⟨C, hC⟩

/-- The existential relation depends on the two reference Dolbeault
classes through their antiholomorphic components. -/
theorem related_twisted_congr (X S : ComplexManifold.{u})
    (f : X.carrier → S.carrier) (R R' : ReferencePair X S f)
    (H : ComplexFamily X S) (J : Family X X) (theta : Family X S)
    (ha : antiComponent X S (complexA X) R.A = antiComponent X S (complexA X) R'.A)
    (hb : antiComponent X S J R.B = antiComponent X S J R'.B) :
    Related X S f (Sum.inr R) H J theta ↔
      Related X S f (Sum.inr R') H J theta := by
  unfold Related
  refine exists_congr fun b => ?_
  refine exists_congr fun j => ?_
  refine exists_congr fun g => ?_
  have hc (C : ComplexFamily X S) :
      Reconstructs X S f (Sum.inr ⟨R, C⟩) H J theta g b j ↔
        Reconstructs X S f (Sum.inr ⟨R', C⟩) H J theta g b j :=
    and_congr Iff.rfl (twistedSimpson_congr X S f R R' H C J theta g b j ha hb)
  have he : ReconstructsAt X S f (Sum.inr R) H J theta g b j ↔
      ReconstructsAt X S f (Sum.inr R') H J theta g b j := exists_congr hc
  rw [he]

end Simpson

/-- The two structures being compared on the same smooth projection.
X is the A realization. The integrable complex structure complexB
specifies the B realization and its canonical Dolbeault operator.
This structure can be formed before choosing a reconstruction background. -/
structure FlatHiggsPair (X S : ComplexManifold.{u})
    (f : X.carrier → S.carrier) where
  bundle : Simpson.SmoothFiberBundle X S f
  connection : Simpson.ComplexFamily X S
  flat : Simpson.FlatHolomorphic X S f connection
  complexB : Simpson.Family X X
  theta : Simpson.Family X S
  higgs : Simpson.HolomorphicHiggs X S f complexB theta

/-- Li–Sheng, Definition 6.33. A nonlinear harmonic bundle over S on
one smooth projection f, with the reference conventions of the
applicable Simpson mechanism.

The pair records the flat holomorphic structure and the holomorphic
Higgs structure. The background specifies the two reference operators
in §6.1 or one representative of the compatible atlas class in §5.
The final field is a proposition. The effective twist, its inverse,
the common harmonic metric and the associated symplectic lift are all
existential witnesses. Both reconstruction directions use those same
witnesses. -/
structure NonlinearHarmonicBundle (S : ComplexManifold.{u})
    {X : ComplexManifold.{u}} {f : X.carrier → S.carrier}
    (background : Simpson.Background X S f) where
  pair : FlatHiggsPair X S f
  related : Simpson.Related X S f background
    pair.connection pair.complexB pair.theta

namespace NonlinearHarmonicBundle

variable {S X : ComplexManifold.{u}} {f : X.carrier → S.carrier}

/-- Retain the common projection and both geometric structures,
forgetting the reconstruction conventions and compatibility proof. -/
def forget {M : Simpson.Background X S f} (B : NonlinearHarmonicBundle S M) :
    Σ Y : ComplexManifold.{u}, Σ p : Y.carrier → S.carrier, FlatHiggsPair Y S p :=
  ⟨X, f, B.pair⟩

/-- With the same reference operators or atlas, different choices of
twist, metric or symplectic lift on a pair give the same object. -/
theorem pair_injective (M : Simpson.Background X S f) :
    Function.Injective (fun B : NonlinearHarmonicBundle S M => B.pair) := by
  rintro ⟨P, hp⟩ ⟨Q, hq⟩ he
  change P = Q at he
  cases he
  rfl

/-- The existence assertion over a specified pair. ReconstructsAt
selects the reconstruction witnesses for the chosen common metric,
including the symplectic lift in the twisted case. -/
theorem overPair_iff (M : Simpson.Background X S f) (P : FlatHiggsPair X S f) :
    (∃ B : NonlinearHarmonicBundle S M, B.pair = P) ↔
      ∃ (beta inverse : Simpson.Family X X) (g : Simpson.Tensor2 X),
        Simpson.FiberMetric X S f P.connection g ∧
        Simpson.FiberKahler X S f P.connection (Simpson.complexA X) g ∧
        Simpson.FiberKahler X S f P.connection P.complexB g ∧
        Simpson.IsometricTwist X S f P.connection P.complexB g beta inverse ∧
        Simpson.Effective X S f P.complexB beta ∧
        Simpson.ReconstructsAt X S f M P.connection P.complexB P.theta g beta inverse := by
  constructor
  · rintro ⟨B, rfl⟩
    exact B.related
  · intro h
    exact ⟨⟨P, h⟩, rfl⟩

end NonlinearHarmonicBundle

end ComplexFiberBundle.Geometry.HarmonicMetrics

end
