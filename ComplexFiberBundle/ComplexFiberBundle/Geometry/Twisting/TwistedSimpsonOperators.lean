import ComplexFiberBundle.Geometry.Twisting.InverseCorrectionRegularity
import ComplexFiberBundle.Geometry.ComplexBundles.Splittings
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Abel

/-!
Li–Sheng, arXiv:2602.13838v3, §2 and §6.1, Definition 6.3.
We use real coordinates for both vertical complex structures on the
same smooth family. A pair (u,w) represents (u+i w)/2. The quotient
is by the vertical antiholomorphic graph. The Boolean index selects
the conjugate base tangent when true and the holomorphic tangent when
false. Smoothness is tested in the pullback frames of
InverseCorrectionRegularity.
-/

noncomputable section
open scoped Manifold ContDiff
open NzLean.VariationNonabelianHodgeStructure.Definition62
open NonlinearHodge.PaperGeometry

namespace ComplexFiberBundle.Geometry.Twisting.Simpson

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

universe u

section Base

variable (F : Type u) [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]

def baseI : F →L[ℝ] F where
  toFun v := Complex.I • v
  map_add' v w := smul_add _ _ _
  map_smul' := by
    intro r v
    change Complex.I • (r • v) = r • (Complex.I • v)
    have hr (w : F) : (r • (1 : ℂ)) • w = r • w := by
      rw [smul_assoc, one_smul]
    rw [← hr v, ← hr (Complex.I • v), smul_smul, smul_smul, mul_comm]
  cont := continuous_const.smul continuous_id

/-- The second component of the base pair is also the real coordinate
of multiplication by negative i in the selected base tangent. -/
def turn (c : Bool) : F →L[ℝ] F :=
  match c with
  | true => baseI F
  | false => -baseI F

theorem turn_turn (c : Bool) (v : F) : turn F c (turn F c v) = -v := by
  cases c
  · change -(Complex.I • (-(Complex.I • v))) = -v
    rw [smul_neg, neg_neg, smul_smul, Complex.I_mul_I, neg_one_smul]
  · change Complex.I • (Complex.I • v) = -v
    rw [smul_smul, Complex.I_mul_I, neg_one_smul]

end Base

variable {E F V X S Y : Type u}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V]
  [TopologicalSpace X] [ChartedSpace E X]
  [TopologicalSpace S] [ChartedSpace F S]
  [TopologicalSpace Y] [ChartedSpace V Y]
  [IsScalarTower ℝ ℂ F] [IsScalarTower ℝ ℂ V]
  [IsManifold 𝓘(ℝ,E) ∞ X] [IsManifold 𝓘(ℂ,F) ∞ S]
  [IsManifold 𝓘(ℝ,F) ∞ S] [IsManifold 𝓘(ℝ,V) ∞ Y]

abbrev projection (q : SmoothFamily E F V X S Y) (x : X) : E →L[ℝ] F :=
  mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) q.f x

abbrev Vert (q : SmoothFamily E F V X S Y) (x : X) :=
  ↥(NzLean.ComplexGeometry.Lemma22.vertical E F q.f x)

def inc (q : SmoothFamily E F V X S Y) (x : X) : Vert q x →L[ℝ] E where
  toLinearMap := (NzLean.ComplexGeometry.Lemma22.vertical E F q.f x).subtype
  cont := continuous_subtype_val

variable {q : SmoothFamily E F V X S Y}

/-- The graph of the vertical antiholomorphic tangent in TX complexified. -/
def antiGraph (A : FiberwiseComplexStructure q) (x : X) : Submodule ℝ (E × E) :=
  LinearMap.range ((inc q x).toLinearMap.prod
    ((inc q x).toLinearMap.comp (A.J x).toLinearMap))

abbrev Q (A : FiberwiseComplexStructure q) (x : X) :=
  (E × E) ⧸ antiGraph A x

/-- The inclusion of the positive vertical eigenspace in Q. -/
def injectVertical (A : FiberwiseComplexStructure q) (x : X) :
    Vert q x →ₗ[ℝ] Q A x :=
  (antiGraph A x).mkQ.comp ((inc q x).toLinearMap.prod
    (-((inc q x).toLinearMap.comp (A.J x).toLinearMap)))

theorem class_eq (A : FiberwiseComplexStructure q) (x : X) (p r : E × E) :
    (antiGraph A x).mkQ p = (antiGraph A x).mkQ r ↔
      ∃ a : Vert q x, (a.val, (A.J x a).val) = p - r := by
  change (Submodule.Quotient.mk p : Q A x) = Submodule.Quotient.mk r ↔
    p - r ∈ antiGraph A x
  rw [Submodule.Quotient.eq]

/-- Multiplication by negative i descends to the quotient. -/
theorem rotate_class (A : FiberwiseComplexStructure q) (x : X) (p r : E × E)
    (h : (antiGraph A x).mkQ p = (antiGraph A x).mkQ r) :
    (antiGraph A x).mkQ (p.2, -p.1) = (antiGraph A x).mkQ (r.2, -r.1) := by
  obtain ⟨a, ha⟩ := (class_eq A x p r).mp h
  apply (class_eq A x _ _).mpr
  refine ⟨A.J x a, ?_⟩
  rw [A.square]
  apply Prod.ext
  · exact congrArg Prod.snd ha
  · have he : a.val = p.1 - r.1 := congrArg Prod.fst ha
    change -a.val = -p.1 - -r.1
    rw [he]
    abel

/-- Real coordinate of projection to the positive eigenspace. -/
def positive (A : FiberwiseComplexStructure q) (x : X)
    (z : Vert q x × Vert q x) : Vert q x :=
  (2 : ℝ)⁻¹ • (z.1 + A.J x z.2)

private theorem anti_iff (A : FiberwiseComplexStructure q) (x : X)
    (a b : Vert q x) : b = A.J x a ↔ a + A.J x b = 0 := by
  constructor
  · intro h
    rw [h, A.square, add_neg_cancel]
  · intro h
    have he : A.J x (a + A.J x b) = 0 := by rw [h, map_zero]
    rw [map_add, A.square, ← sub_eq_add_neg] at he
    exact (sub_eq_zero.mp he).symm

private theorem positive_iff (A : FiberwiseComplexStructure q) (x : X)
    (a b d : Vert q x) :
    a = positive A x (b,d) ↔ -(A.J x a) - d = A.J x (a - b) := by
  have he : (a - b) + (a - A.J x d) = a + a - (b + A.J x d) := by abel
  rw [anti_iff A x (a - b) (-(A.J x a) - d), map_sub, map_neg,
    A.square, neg_neg, he, sub_eq_zero]
  change a = (2 : ℝ)⁻¹ • (b + A.J x d) ↔ a + a = b + A.J x d
  rw [← two_smul ℝ a]
  constructor
  · intro h
    rw [h, smul_smul, mul_inv_cancel₀ (two_ne_zero : (2 : ℝ) ≠ 0), one_smul]
  · intro h
    rw [← h, smul_smul, inv_mul_cancel₀ (two_ne_zero : (2 : ℝ) ≠ 0), one_smul]

theorem vertical_class (A : FiberwiseComplexStructure q) (x : X)
    (a b d : Vert q x) :
    injectVertical A x a = (antiGraph A x).mkQ (b.val,d.val) ↔
      a = positive A x (b,d) := by
  change (antiGraph A x).mkQ (a.val, -(A.J x a).val) =
    (antiGraph A x).mkQ (b.val,d.val) ↔ _
  rw [class_eq, positive_iff]
  constructor
  · rintro ⟨t, ht⟩
    have e : t = a - b := Subtype.ext (congrArg Prod.fst ht)
    rw [← e]
    exact Subtype.ext (congrArg Prod.snd ht).symm
  · intro h
    refine ⟨a - b, ?_⟩
    rw [← h]
    rfl

theorem vertical_injective (A : FiberwiseComplexStructure q) (x : X) :
    Function.Injective (injectVertical A x) := by
  intro a b h
  have ha := (vertical_class A x a b (-(A.J x b))).mp h
  have hb := (vertical_class A x b b (-(A.J x b))).mp rfl
  exact ha.trans hb.symm

abbrev Lift (q : SmoothFamily E F V X S Y) (x : X) :=
  {l : F →L[ℝ] E // ∀ v, projection q x (l v) = v}

abbrev LiftField (q : SmoothFamily E F V X S Y) := (x : X) → Lift q x

variable {x : X}

def asSplitting (l : Lift q x) : Splittings.Splitting (projection q x).toLinearMap :=
  ⟨l.val.toLinearMap, l.property⟩

/-- The first lift is the origin, in the convention of Splittings.difference. -/
def liftDelta (l k : Lift q x) : F →L[ℝ] Vert q x :=
  (k.val - l.val).codRestrict (NzLean.ComplexGeometry.Lemma22.vertical E F q.f x)
    (fun v => (Splittings.difference (asSplitting l) (asSplitting k) v).property)

def translateLift (l : Lift q x) (a : F →L[ℝ] Vert q x) : Lift q x :=
  ⟨(inc q x).comp a + l.val, by
    intro v
    have ha : projection q x (a v).val = 0 := (a v).property
    change projection q x ((a v).val + l.val v) = v
    rw [map_add, ha, l.property, zero_add]⟩

def liftPair (c : Bool) (l : Lift q x) : F →ₗ[ℝ] (E × E) :=
  l.val.toLinearMap.prod (l.val.toLinearMap.comp (turn F c).toLinearMap)

def liftClass (A : FiberwiseComplexStructure q) (c : Bool) (l : Lift q x) :
    F →ₗ[ℝ] Q A x :=
  (antiGraph A x).mkQ.comp (liftPair c l)

/-- A complex-linear lift of the selected base type is determined by its
real component. -/
theorem pair_of_linear_lift (c : Bool) (k : F →L[ℝ] (E × E))
    (hp : ∀ v, projection q x (k v).1 = v)
    (hi : ∀ v, k (turn F c v) = ((k v).2, -(k v).1)) :
    ∃ l : Lift q x, ∀ v, liftPair c l v = k v := by
  let l : Lift q x := ⟨(ContinuousLinearMap.fst ℝ E E).comp k, hp⟩
  refine ⟨l, ?_⟩
  intro v
  apply Prod.ext
  · rfl
  · exact congrArg Prod.fst (hi v)

/-- Projection and complex linearity hold on every representative. -/
theorem lift_spec (A : FiberwiseComplexStructure q) (c : Bool) (l : Lift q x)
    (v : F) (p : E × E) (hp : (antiGraph A x).mkQ p = liftClass A c l v) :
    projection q x p.1 = v ∧ projection q x p.2 = turn F c v ∧
      (antiGraph A x).mkQ (p.2, -p.1) = liftClass A c l (turn F c v) := by
  obtain ⟨a, ha⟩ := (class_eq A x p (liftPair c l v)).mp hp
  have he : a.val = p.1 - l.val v := congrArg Prod.fst ha
  have hi : (A.J x a).val = p.2 - l.val (turn F c v) := congrArg Prod.snd ha
  have h₁ : projection q x a.val = 0 := a.property
  have h₂ : projection q x (A.J x a).val = 0 := (A.J x a).property
  rw [he, map_sub, l.property] at h₁
  rw [hi, map_sub, l.property] at h₂
  refine ⟨sub_eq_zero.mp h₁, sub_eq_zero.mp h₂, ?_⟩
  have ht : liftPair c l (turn F c v) = ((liftPair c l v).2, -(liftPair c l v).1) := by
    change (l.val (turn F c v), l.val (turn F c (turn F c v))) =
      (l.val (turn F c v), -(l.val v))
    rw [turn_turn, map_neg]
  change (antiGraph A x).mkQ (p.2, -p.1) =
    (antiGraph A x).mkQ (liftPair c l (turn F c v))
  rw [ht]
  exact rotate_class A x p (liftPair c l v) hp

def coordinate (A : FiberwiseComplexStructure q) (c : Bool) (l k : Lift q x) :
    F →L[ℝ] Vert q x :=
  (2 : ℝ)⁻¹ • (liftDelta l k + (A.J x).comp ((liftDelta l k).comp (turn F c)))

theorem coordinate_law (A : FiberwiseComplexStructure q) (c : Bool)
    (l k : Lift q x) (v : F) :
    coordinate A c l k (turn F c v) = -(A.J x (coordinate A c l k v)) := by
  let d := liftDelta l k
  change (2 : ℝ)⁻¹ • (d (turn F c v) + A.J x (d (turn F c (turn F c v)))) =
    -(A.J x ((2 : ℝ)⁻¹ • (d v + A.J x (d (turn F c v)))))
  rw [turn_turn, map_neg d, map_neg (A.J x), map_smul (A.J x),
    map_add (A.J x), A.square, ← smul_neg]
  apply congrArg (fun t : Vert q x => (2 : ℝ)⁻¹ • t)
  abel

theorem coordinate_class (A : FiberwiseComplexStructure q) (c : Bool)
    (l k : Lift q x) (v : F) :
    injectVertical A x (coordinate A c l k v) = liftClass A c k v - liftClass A c l v := by
  change injectVertical A x (coordinate A c l k v) =
    (antiGraph A x).mkQ (liftPair c k v) - (antiGraph A x).mkQ (liftPair c l v)
  rw [← map_sub]
  exact (vertical_class A x (coordinate A c l k v) (liftDelta l k v)
    (liftDelta l k (turn F c v))).mpr rfl

/-- Tangent coordinates in the fixed chart centered at x. -/
abbrev frame (U : Type u) [NormedAddCommGroup U] [NormedSpace ℝ U]
    {M : Type u} [TopologicalSpace M] [ChartedSpace U M] (x y : M) : U →L[ℝ] U :=
  mfderiv 𝓘(ℝ,U) 𝓘(ℝ,U) (fun t : M => chartAt U x t) y

section Plots

variable {P : Type u} [NormedAddCommGroup P] [NormedSpace ℝ P]

def Framed (f : P → X) (p : P) (a : P → E) : Prop :=
  ContMDiffAt 𝓘(ℝ,P) 𝓘(ℝ,E) ∞ (fun t => frame E (f p) (f t) (a t)) p

def VerticalTest (q : SmoothFamily E F V X S Y) (f : P → X) (p : P)
    (a : (t : P) → Vert q (f t)) : Prop :=
  Framed f p (fun t => (a t).val)

private theorem normed_iff {u : P → E} {p : P} :
    ContMDiffAt 𝓘(ℝ,P) 𝓘(ℝ,E) ∞ u p ↔ ContDiffAt ℝ ∞ u p := by
  rw [contMDiffAt_iff]
  change (ContinuousAt u p ∧ ContDiffWithinAt ℝ ∞ u (Set.range (id : P → P)) p) ↔ _
  rw [Set.range_id, contDiffWithinAt_univ]
  exact ⟨fun h => h.2, fun h => ⟨h.continuousAt, h⟩⟩

variable {f : P → X} {p : P}

omit [IsManifold 𝓘(ℝ,E) ∞ X] in
private theorem framed_add {u v : P → E} (hu : Framed f p u) (hv : Framed f p v) :
    Framed f p (fun t => u t + v t) := by
  unfold Framed at hu hv ⊢
  simp only [map_add]
  exact normed_iff.mpr ((normed_iff.mp hu).add (normed_iff.mp hv))

omit [IsManifold 𝓘(ℝ,E) ∞ X] in
private theorem framed_sub {u v : P → E} (hu : Framed f p u) (hv : Framed f p v) :
    Framed f p (fun t => u t - v t) := by
  unfold Framed at hu hv ⊢
  simp only [map_sub]
  exact normed_iff.mpr ((normed_iff.mp hu).sub (normed_iff.mp hv))

variable {a b : (t : P) → Vert q (f t)}

theorem test_add (ha : VerticalTest q f p a) (hb : VerticalTest q f p b) :
    VerticalTest q f p (fun t => a t + b t) :=
  framed_add (u := fun t => (a t).val) (v := fun t => (b t).val) ha hb

theorem test_sub (ha : VerticalTest q f p a) (hb : VerticalTest q f p b) :
    VerticalTest q f p (fun t => a t - b t) :=
  framed_sub (u := fun t => (a t).val) (v := fun t => (b t).val) ha hb

theorem test_scale (r : ℝ) (ha : VerticalTest q f p a) :
    VerticalTest q f p (fun t => r • a t) := by
  change Framed f p (fun t => r • (a t).val)
  unfold VerticalTest Framed at ha
  unfold Framed
  simp only [map_smul]
  have hr : ContDiffAt ℝ ∞ (fun _ : P => r) p := contDiffAt_const
  exact normed_iff.mpr (hr.smul (normed_iff.mp ha))

theorem test_neg (ha : VerticalTest q f p a) :
    VerticalTest q f p (fun t => -a t) := by
  simpa only [neg_one_smul] using test_scale (-1) ha

theorem test_map {m : (x : X) → Vert q x → Vert q x}
    (hm : SmoothVerticalMap q m) (hf : ContMDiffAt 𝓘(ℝ,P) 𝓘(ℝ,E) ∞ f p)
    (ha : VerticalTest q f p a) :
    VerticalTest q f p (fun t => m (f t) (a t)) := by
  unfold VerticalTest Framed at ha ⊢
  apply hm <;> assumption

theorem test_mapOn {m : (x : X) → Vert q x → Vert q x}
    (hm : SmoothVerticalMapOn q Set.univ m)
    (hf : ContMDiffAt 𝓘(ℝ,P) 𝓘(ℝ,E) ∞ f p) (ha : VerticalTest q f p a) :
    VerticalTest q f p (fun t => m (f t) (a t)) := by
  have hp : f p ∈ (Set.univ : Set X) := Set.mem_univ _
  unfold VerticalTest Framed at ha ⊢
  apply hm <;> assumption

private theorem framed_vertical_add {v : P → E}
    (ha : VerticalTest q f p a) (hv : Framed f p v) :
    Framed f p (fun t => (a t).val + v t) :=
  framed_add (u := fun t => (a t).val) ha hv

abbrev baseArgument (q : SmoothFamily E F V X S Y)
    (f : P → X) (w : P → F) (p t : P) : F :=
  tangentInBaseFrame (q.f (f p)) (q.f (f t)) (w t)

end Plots

/-- Both complex types of vertical coefficients, in real coordinates. -/
structure VerticalForm (A : FiberwiseComplexStructure q) (c : Bool) where
  coeff : (x : X) → F →L[ℝ] Vert q x
  law : ∀ x v, coeff x (turn F c v) = -(A.J x (coeff x v))

variable {A : FiberwiseComplexStructure q} {c : Bool}

def VerticalForm.SmoothOn (a : VerticalForm A c) (U : Set X) : Prop :=
  ∀ (P : Type u) [NormedAddCommGroup P] [NormedSpace ℝ P]
      (f : P → X) (w : P → F) (p : P),
    f p ∈ U → ContMDiffAt 𝓘(ℝ,P) 𝓘(ℝ,E) ∞ f p → ContDiffAt ℝ ∞ w p →
      VerticalTest q f p (fun t => a.coeff (f t) (baseArgument q f w p t))

def LiftSmoothAt (c : Bool) (l : LiftField q) (x : X) : Prop :=
  ∀ (P : Type u) [NormedAddCommGroup P] [NormedSpace ℝ P]
      (f : P → X) (w : P → F) (p : P),
    f p = x → ContMDiffAt 𝓘(ℝ,P) 𝓘(ℝ,E) ∞ f p → ContDiffAt ℝ ∞ w p →
      Framed f p (fun t => (l (f t)).val (baseArgument q f w p t)) ∧
      Framed f p (fun t => (l (f t)).val (turn F c (baseArgument q f w p t)))

abbrev QMap (A : FiberwiseComplexStructure q) := (x : X) → F →ₗ[ℝ] Q A x

/-- Smoothness in the quotient is local existence of smooth representatives
of the indicated tangent type. Each chosen representative is tested only
at its center. Its values elsewhere need only represent the same classes. -/
def IsSmoothSplitting (A : FiberwiseComplexStructure q) (c : Bool) (s : QMap A) : Prop :=
  ∀ x : X, ∃ l : LiftField q, LiftSmoothAt c l x ∧
    ∀ y v, liftClass A c (l y) v = s y v

structure Operator (A : FiberwiseComplexStructure q) (c : Bool) where
  value : QMap A
  smooth : IsSmoothSplitting A c value

abbrev Dbar (A : FiberwiseComplexStructure q) := Operator A true
abbrev AlmostConnection (A : FiberwiseComplexStructure q) := Operator A false

def Operator.originLift (s : Operator A c) (x : X) : Lift q x :=
  (Classical.choose (s.smooth x)) x

theorem Operator.origin_eq (s : Operator A c) (x : X) (v : F) :
    liftClass A c (s.originLift x) v = s.value x v :=
  (Classical.choose_spec (s.smooth x)).2 x v

theorem Operator.spec (s : Operator A c) (x : X) (v : F) (z : E × E)
    (hz : (antiGraph A x).mkQ z = s.value x v) :
    projection q x z.1 = v ∧ projection q x z.2 = turn F c v ∧
      (antiGraph A x).mkQ (z.2, -z.1) = s.value x (turn F c v) := by
  have he := lift_spec A c (s.originLift x) v z (hz.trans (s.origin_eq x v).symm)
  exact ⟨he.1, he.2.1, he.2.2.trans (s.origin_eq x (turn F c v))⟩

def difference (s t : Operator A c) : VerticalForm A c where
  coeff x := coordinate A c (s.originLift x) (t.originLift x)
  law x v := coordinate_law A c (s.originLift x) (t.originLift x) v

theorem difference_class (s t : Operator A c) (x : X) (v : F) :
    injectVertical A x ((difference s t).coeff x v) = t.value x v - s.value x v := by
  change injectVertical A x (coordinate A c (s.originLift x) (t.originLift x) v) = _
  rw [coordinate_class, t.origin_eq, s.origin_eq]

/-- The quotient identity makes the vertical difference independent of
representatives. Smooth representatives may therefore be used locally. -/
theorem difference_smooth (s t : Operator A c) :
    (difference s t).SmoothOn Set.univ := by
  intro P _ _ f w p _ hf hw
  obtain ⟨l, hl, el⟩ := s.smooth (f p)
  obtain ⟨k, hk, ek⟩ := t.smooth (f p)
  have he (y : X) (v : F) :
      (difference s t).coeff y v = coordinate A c (l y) (k y) v := by
    apply vertical_injective A y
    rw [difference_class, coordinate_class, el, ek]
  have hu := hl P f w p rfl hf hw
  have hv := hk P f w p rfl hf hw
  let z := baseArgument q f w p
  have hd : VerticalTest q f p (fun r => liftDelta (l (f r)) (k (f r)) (z r)) :=
    framed_sub hv.1 hu.1
  have hi : VerticalTest q f p
      (fun r => liftDelta (l (f r)) (k (f r)) (turn F c (z r))) :=
    framed_sub hv.2 hu.2
  simp only [he]
  exact test_scale ((2 : ℝ)⁻¹) (test_add hd (test_map A.smooth hf hi))

/-- Addition takes place in the actual quotient bundle. -/
def shiftValue (s : Operator A c) (a : VerticalForm A c) : QMap A :=
  fun x => (injectVertical A x).comp (a.coeff x).toLinearMap + s.value x

theorem lift_shift (s : Operator A c) (a : VerticalForm A c) (l : Lift q x)
    (hl : ∀ v, liftClass A c l v = s.value x v) (v : F) :
    liftClass A c (translateLift l (a.coeff x)) v = shiftValue s a x v := by
  change (antiGraph A x).mkQ
    ((a.coeff x v).val + l.val v, (a.coeff x (turn F c v)).val + l.val (turn F c v)) =
      injectVertical A x (a.coeff x v) + s.value x v
  rw [a.law, ← hl v]
  exact map_add (antiGraph A x).mkQ
    ((a.coeff x v).val, -(A.J x (a.coeff x v)).val) (l.val v, l.val (turn F c v))

theorem shiftValue_splits (s : Operator A c) (a : VerticalForm A c) (x : X) :
    ∃ l : Lift q x, ∀ v, liftClass A c l v = shiftValue s a x v :=
  ⟨translateLift (s.originLift x) (a.coeff x),
    lift_shift s a (s.originLift x) (s.origin_eq x)⟩

theorem shiftValue_smooth (s : Operator A c) (a : VerticalForm A c)
    (ha : a.SmoothOn Set.univ) : IsSmoothSplitting A c (shiftValue s a) := by
  intro x
  obtain ⟨l, hl, he⟩ := s.smooth x
  refine ⟨fun y => translateLift (l y) (a.coeff y), ?_,
    fun y v => lift_shift s a (l y) (he y) v⟩
  intro P _ _ f w p e hf hw
  have hh := hl P f w p e hf hw
  have ht := ha P f w p (Set.mem_univ _) hf hw
  constructor
  · exact framed_vertical_add ht hh.1
  · change Framed f p (fun t =>
      (a.coeff (f t) (turn F c (baseArgument q f w p t))).val +
        (l (f t)).val (turn F c (baseArgument q f w p t)))
    simp only [a.law]
    exact framed_vertical_add (test_neg (test_map A.smooth hf ht)) hh.2

def translate (s : Operator A c) (a : VerticalForm A c)
    (ha : a.SmoothOn Set.univ) : Operator A c :=
  ⟨shiftValue s a, shiftValue_smooth s a ha⟩

end ComplexFiberBundle.Geometry.Twisting.Simpson
end

/-!
Li–Sheng, arXiv:2602.13838v3, §6.1, Definition 6.3, equations (6.1)–(6.5).
The two complex structures and the twisting isomorphism are those of
Definition 6.2. The metric, operator norm and smooth pullback homomorphisms
come from the relative Kähler and twisting constructions.

The introduction preceding Theorem 1.16 explicitly assumes smoothness of
the positive operator norm in the connection-to-Higgs direction. We expose
this condition for both smooth constructions. The inverse expressions
are also defined before imposing that condition, and the local regularity
criterion below records its necessity wherever the connection difference
is nonzero.

The parent application is Theorem 6.32 (= Theorem 1.16). The geometry of
arbitrary curve families, the moduli spaces and their nonabelian Hodge
comparison remain separate from the operator construction.
-/

noncomputable section
open scoped Manifold ContDiff
open NzLean.VariationNonabelianHodgeStructure.Definition62
open NzLean.RelativelyKahlerFibrations.Definition41
  (IsSmoothBundleProjection FiberwiseRiemannianMetric)

namespace ComplexFiberBundle.Geometry.Twisting

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

universe u

variable {E F V X S Y : Type u}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V]
  [TopologicalSpace X] [ChartedSpace E X]
  [TopologicalSpace S] [ChartedSpace F S]
  [TopologicalSpace Y] [ChartedSpace V Y]
  [IsScalarTower ℝ ℂ F] [IsScalarTower ℝ ℂ V]
  [IsManifold 𝓘(ℝ,E) ∞ X] [IsManifold 𝓘(ℂ,F) ∞ S]
  [IsManifold 𝓘(ℝ,F) ∞ S] [IsManifold 𝓘(ℝ,V) ∞ Y]
  {q : SmoothFamily E F V X S Y}
  {A B : FiberwiseComplexStructure q}

namespace Simpson

variable {c : Bool}

def addForms (a b : VerticalForm A c) : VerticalForm A c where
  coeff x := a.coeff x + b.coeff x
  law x v := by
    change a.coeff x (turn F c v) + b.coeff x (turn F c v) =
      -(A.J x (a.coeff x v + b.coeff x v))
    rw [a.law, b.law, map_add]
    abel

def subForms (a b : VerticalForm A c) : VerticalForm A c where
  coeff x := a.coeff x - b.coeff x
  law x v := by
    change a.coeff x (turn F c v) - b.coeff x (turn F c v) =
      -(A.J x (a.coeff x v - b.coeff x v))
    rw [a.law, b.law, map_sub]
    abel

theorem addForms_smooth (a b : VerticalForm A c) (ha : a.SmoothOn Set.univ)
    (hb : b.SmoothOn Set.univ) : (addForms a b).SmoothOn Set.univ := by
  intro P _ _ f w p hp hf hw
  exact test_add (ha P f w p hp hf hw) (hb P f w p hp hf hw)

theorem subForms_smooth (a b : VerticalForm A c) (ha : a.SmoothOn Set.univ)
    (hb : b.SmoothOn Set.univ) : (subForms a b).SmoothOn Set.univ := by
  intro P _ _ f w p hp hf hw
  exact test_sub (ha P f w p hp hf hw) (hb P f w p hp hf hw)

def reverseTwist (β : RelativeTwistingMap A B) : RelativeTwistingMap B A where
  toReal x := (β.toReal x).symm
  smooth := β.smoothInverse
  smoothInverse := β.smooth
  intertwines x v := by
    apply (β.toReal x).injective
    rw [(β.toReal x).apply_symm_apply, β.intertwines, (β.toReal x).apply_symm_apply]

def transport (β : RelativeTwistingMap A B) (a : VerticalForm A c) :
    VerticalForm B c where
  coeff x := (β.toReal x).toContinuousLinearMap.comp (a.coeff x)
  law x v := by
    change β.toReal x (a.coeff x (turn F c v)) = -(B.J x (β.toReal x (a.coeff x v)))
    rw [a.law, map_neg, β.intertwines]

theorem transport_smooth (β : RelativeTwistingMap A B) (a : VerticalForm A c)
    (ha : a.SmoothOn Set.univ) : (transport β a).SmoothOn Set.univ := by
  intro P _ _ f w p hp hf hw
  exact test_map β.smooth hf (ha P f w p hp hf hw)

/-- Smooth complex-linear maps from the pullback of the holomorphic base tangent. -/
abbrev AlmostHiggs (A : FiberwiseComplexStructure q) :=
  {D : PullbackVerticalHom A // D.SmoothOn Set.univ}

def formOfHom (D : PullbackVerticalHom A) : VerticalForm A false where
  coeff := D.toReal
  law x v := by
    change D.toReal x (-(Complex.I • v)) = -(A.J x (D.toReal x v))
    rw [map_neg, D.map_complex, Complex.I_re, Complex.I_im, zero_smul, one_smul, zero_add]

theorem formOfHom_smooth (D : PullbackVerticalHom A) (hD : D.SmoothOn Set.univ) :
    (formOfHom D).SmoothOn Set.univ := hD

theorem holomorphic_I (a : VerticalForm A false) (x : X) (v : F) :
    a.coeff x (Complex.I • v) = A.J x (a.coeff x v) := by
  have h := a.law x v
  change a.coeff x (-(Complex.I • v)) = -(A.J x (a.coeff x v)) at h
  rw [map_neg] at h
  simpa only [neg_neg] using congrArg (fun u : Vert q x => -u) h

def homOfForm (a : VerticalForm A false) : PullbackVerticalHom A where
  toReal := a.coeff
  map_complex x z v := by
    have hz : z.re • (1 : ℂ) + z.im • Complex.I = z := by
      rw [Algebra.smul_def, Algebra.smul_def, mul_one]
      exact Complex.re_add_im z
    have he : z • v = z.re • v + z.im • (Complex.I • v) := by
      calc
        z • v = (z.re • (1 : ℂ) + z.im • Complex.I) • v :=
          congrArg (fun t : ℂ => t • v) hz.symm
        _ = _ := by rw [add_smul, smul_assoc, one_smul, smul_assoc]
    change a.coeff x (z • v) = z.re • a.coeff x v + z.im • A.J x (a.coeff x v)
    rw [he, map_add, map_smul, map_smul, holomorphic_I]

theorem homOfForm_smooth (a : VerticalForm A false) (ha : a.SmoothOn Set.univ) :
    (homOfForm a).SmoothOn Set.univ := ha

/-- Conjugation sends the positive pair (u,-Ju) to (u,Ju). -/
def conjugatePair (B : FiberwiseComplexStructure q) (x : X) (v : Vert q x) :
    Vert q x × Vert q x := (v, B.J x v)

/-- The complex-linear extension of J followed by multiplication by i. -/
def iExtend (A : FiberwiseComplexStructure q) (x : X)
    (z : Vert q x × Vert q x) : Vert q x × Vert q x :=
  (-(A.J x z.2), A.J x z.1)

def conjugateBlock (A B : FiberwiseComplexStructure q) (x : X) :
    Vert q x →L[ℝ] Vert q x :=
  (2 : ℝ)⁻¹ • ((B.J x).comp (A.J x) - (A.J x).comp (B.J x))

theorem conjugateBlock_anti (A B : FiberwiseComplexStructure q)
    (x : X) (v : Vert q x) :
    conjugateBlock A B x (B.J x v) = -(B.J x (conjugateBlock A B x v)) := by
  change (2 : ℝ)⁻¹ • (B.J x (A.J x (B.J x v)) - A.J x (B.J x (B.J x v))) =
    -(B.J x ((2 : ℝ)⁻¹ • (B.J x (A.J x v) - A.J x (B.J x v))))
  rw [B.square x v, map_neg (A.J x), map_smul (B.J x), map_sub (B.J x),
    B.square x (A.J x v), ← smul_neg]
  apply congrArg (fun t : Vert q x => (2 : ℝ)⁻¹ • t)
  abel

/-- Equation (6.1), with conjugate base input represented by v. -/
def thetaBarJ (A : FiberwiseComplexStructure q) (θ : PullbackVerticalHom B) :
    VerticalForm B true where
  coeff x := (conjugateBlock A B x).comp (θ.toReal x)
  law x v := by
    change conjugateBlock A B x (θ.toReal x (Complex.I • v)) =
      -(B.J x (conjugateBlock A B x (θ.toReal x v)))
    rw [θ.map_complex x Complex.I v, Complex.I_re, Complex.I_im,
      zero_smul, one_smul, zero_add, conjugateBlock_anti]

theorem thetaBarJ_projection (A : FiberwiseComplexStructure q)
    (θ : PullbackVerticalHom B) (x : X) (v : F) :
    (thetaBarJ A θ).coeff x v =
      positive B x (iExtend A x (conjugatePair B x (θ.toReal x v))) := by
  let a := θ.toReal x v
  change (2 : ℝ)⁻¹ • (B.J x (A.J x a) - A.J x (B.J x a)) =
    (2 : ℝ)⁻¹ • (-(A.J x (B.J x a)) + B.J x (A.J x a))
  rw [sub_eq_add_neg, add_comm]

theorem thetaBarJ_smooth (A : FiberwiseComplexStructure q)
    (θ : PullbackVerticalHom B) (hθ : θ.SmoothOn Set.univ) :
    (thetaBarJ A θ).SmoothOn Set.univ := by
  intro P _ _ f w p hp hf hw
  have ht := formOfHom_smooth θ hθ P f w p hp hf hw
  have h₁ := test_map B.smooth hf (test_map A.smooth hf ht)
  have h₂ := test_map A.smooth hf (test_map B.smooth hf ht)
  exact test_scale ((2 : ℝ)⁻¹) (test_sub h₁ h₂)

/-- Equation (6.2). The new Dolbeault splitting is available before the
additional metric hypotheses for the almost connection are imposed. -/
def forwardDbar (β : RelativeTwistingMap A B) (dA₀ : Dbar A)
    (dB₀ dB : Dbar B) (θ : AlmostHiggs B) : Dbar A := by
  refine translate dA₀ (transport (reverseTwist β)
    (addForms (difference dB₀ dB) (thetaBarJ A θ.val))) ?_
  apply transport_smooth
  apply addForms_smooth
  · exact difference_smooth dB₀ dB
  · exact thetaBarJ_smooth A θ.val θ.property

/-- Equation (6.5) as a fiberwise quotient map. -/
def rawBar (β : RelativeTwistingMap A B) (dA₀ : Dbar A) (dB₀ : Dbar B)
    (dA : Dbar A) (θ : PullbackVerticalHom B) : QMap B :=
  shiftValue dB₀ (subForms (transport β (difference dA₀ dA)) (thetaBarJ A θ))

theorem rawBar_splits (β : RelativeTwistingMap A B) (dA₀ : Dbar A) (dB₀ : Dbar B)
    (dA : Dbar A) (θ : PullbackVerticalHom B) (x : X) :
    ∃ l : Lift q x, ∀ v, liftClass B true l v = rawBar β dA₀ dB₀ dA θ x v := by
  unfold rawBar
  exact shiftValue_splits dB₀ _ x

theorem rawBar_smooth (β : RelativeTwistingMap A B) (dA₀ : Dbar A) (dB₀ : Dbar B)
    (dA : Dbar A) (θ : PullbackVerticalHom B) (hθ : θ.SmoothOn Set.univ) :
    IsSmoothSplitting B true (rawBar β dA₀ dB₀ dA θ) := by
  unfold rawBar
  apply shiftValue_smooth
  apply subForms_smooth
  · apply transport_smooth
    exact difference_smooth dA₀ dA
  · exact thetaBarJ_smooth A θ hθ

abbrev ProjectionWitness (q : SmoothFamily E F V X S Y) :=
  IsSmoothBundleProjection (E := E) (B := F) (Y := Y) (V := V) q.f

abbrev FiberMetric (q : SmoothFamily E F V X S Y) (hp : ProjectionWitness q) :=
  FiberwiseRiemannianMetric q.f hp

variable {hp : ProjectionWitness q}

/-- The real bilinear tensor of the given fiberwise Riemannian metric. -/
def metricTensor (g : FiberMetric q hp) :
    (x : X) → Vert q x →ₗ[ℝ] Vert q x →ₗ[ℝ] ℝ := by
  cases g
  assumption

def TwistIsometry (β : RelativeTwistingMap A B) (g : FiberMetric q hp) : Prop :=
  ∀ x (u v : Vert q x),
    metricTensor g x (β.toReal x u) (β.toReal x v) = metricTensor g x u v

def omega (g : FiberMetric q hp) (A : FiberwiseComplexStructure q)
    (x : X) (u v : Vert q x) : ℝ := metricTensor g x (A.J x u) v

def vectorSmoothAt (U : Type u) [NormedAddCommGroup U] [NormedSpace ℝ U]
    {M : Type u} [TopologicalSpace M] [ChartedSpace U M] (x : M) (a : M → U) : Prop :=
  ContDiffAt ℝ ∞ (fun t : U => frame U x ((chartAt U x).symm t)
    (a ((chartAt U x).symm t))) (chartAt U x x)

def along {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (x : X) (v : E) (a : X → W) : W :=
  fderiv ℝ (fun t : E => a ((chartAt E x).symm t)) (chartAt E x x) (frame E x x v)

/-- Components of the Lie bracket in the chart centered at x. -/
def bracketInChart (x : X) (a b : X → E) : E :=
  along x (a x) (fun y => frame E x y (b y)) -
    along x (b x) (fun y => frame E x y (a y))

/-- Vanishing of the Lie derivative of the relative symplectic form
along every real horizontal lift. The bracket witnesses are vertical
vectors, compared in the same tangent chart. -/
def PreservesOmega (g : FiberMetric q hp) (A : FiberwiseComplexStructure q)
    (l : LiftField q) : Prop :=
  ∀ (x : X) (s : S → F), vectorSmoothAt F (q.f x) s →
    ∀ (a b : (y : X) → Vert q y),
      vectorSmoothAt E x (fun y => (a y).val) →
      vectorSmoothAt E x (fun y => (b y).val) →
      let H : X → E := fun y => (l y).val (s (q.f y))
      ∃ u v : Vert q x,
        frame E x x u.val = bracketInChart x H (fun y => (a y).val) ∧
        frame E x x v.val = bracketInChart x H (fun y => (b y).val) ∧
        along x (H x) (fun y => omega g A y (a y) (b y)) =
          omega g A x u (b x) + omega g A x (a x) v

theorem lift_conjugate {x : X} (l : Lift q x) (v : F) :
    liftPair true l v = ((liftPair false l v).1, -(liftPair false l v).2) := by
  change (l.val v, l.val (Complex.I • v)) =
    (l.val v, -(l.val (-(Complex.I • v))))
  rw [map_neg, neg_neg]

/-- A pure (1,0)-lift induces p by projection to Q and its conjugate
induces d. This is the induced almost connection convention of §2.
The final condition expresses symplecticity of the same lift. -/
def Associated (g : FiberMetric q hp) (d : Dbar A) (p : AlmostConnection A) : Prop :=
  ∃ l : LiftField q, (∀ x, LiftSmoothAt false l x) ∧
    (∀ x v, liftClass A true (l x) v = d.value x v) ∧
    (∀ x v, liftClass A false (l x) v = p.value x v) ∧
    PreservesOmega g A l

abbrev Origin (g : FiberMetric q hp) (d : Dbar A) :=
  {p : AlmostConnection A // Associated g d p}

variable [FiniteDimensional ℝ V]

/-- Smoothness of the actual pointwise metric operator norm.
Its least-upper-bound characterization and positivity follow from
scaledTwistingIsomorphism under the pointwise gap. -/
abbrev SmoothRadius (g : FiberMetric q hp) (A B : FiberwiseComplexStructure q) :=
  ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ (twistingRadius g A B) Set.univ

/-- The vertical summand in equation (6.3). -/
def connectionTerm (g : FiberMetric q hp) (β : RelativeTwistingMap A B)
    (θ : PullbackVerticalHom B) : PullbackVerticalHom A :=
  (θ.twist (reverseTwist β)).rescale (fun x => 2 * twistingRadius g A B x)

theorem connectionTerm_smooth (g : FiberMetric q hp) (β : RelativeTwistingMap A B)
    (gap : ∀ x, A.J x - B.J x ≠ 0) (hr : SmoothRadius g A B) (θ : AlmostHiggs B) :
    (formOfHom (connectionTerm g β θ.val)).SmoothOn Set.univ := by
  have hm := (scaledTwistingIsomorphism g gap β).2.2.2 Set.univ isOpen_univ hr
  intro P _ _ f w p hpf hf hw
  have ht := formOfHom_smooth θ.val θ.property P f w p hpf hf hw
  exact test_mapOn hm.1 hf ht

/-- Equation (6.4). This expression is defined pointwise for the newly
chosen metric before any regularity condition on its radius. -/
def inverseHiggs (g : FiberMetric q hp) (β : RelativeTwistingMap A B)
    (o p : AlmostConnection A) : PullbackVerticalHom B :=
  ((homOfForm (difference o p)).twist β).rescale
    (fun x => (2 * twistingRadius g A B x)⁻¹)

theorem inverseHiggs_smooth (g : FiberMetric q hp) (β : RelativeTwistingMap A B)
    (gap : ∀ x, A.J x - B.J x ≠ 0) (hr : SmoothRadius g A B)
    (o p : AlmostConnection A) : (inverseHiggs g β o p).SmoothOn Set.univ := by
  have hm := (scaledTwistingIsomorphism g gap β).2.2.2 Set.univ isOpen_univ hr
  change (formOfHom (inverseHiggs g β o p)).SmoothOn Set.univ
  intro P _ _ f w t ht hf hw
  exact test_mapOn hm.2 hf (difference_smooth o p P f w t ht hf hw)

/-- On the nonzero locus of the input difference, the regularity needed
for (6.4) is exactly local smoothness of the metric operator norm. -/
theorem inverse_local_iff (g : FiberMetric q hp) (hA : FiberwiseKahlerFor g A)
    (gap : ∀ x, A.J x - B.J x ≠ 0) (β : RelativeTwistingMap A B)
    (o p : AlmostConnection A) (x : X) (hx : (difference o p).coeff x ≠ 0) :
    (∃ U : Set X, IsOpen U ∧ x ∈ U ∧ (inverseHiggs g β o p).SmoothOn U) ↔
      ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
        ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ (twistingRadius g A B) U :=
  inverseCorrectionRegularity g hA gap β (homOfForm (difference o p))
    (homOfForm_smooth _ (difference_smooth o p)) x hx

/-- The two inverse formulas with precisely the staged metric conditions
of part (2). The quotient splitting is pointwise by rawBar_splits.
The smooth output types are obtained in twistedSimpsonOperators. -/
def inverseValues (β : RelativeTwistingMap A B) (dA₀ : Dbar A) (dB₀ : Dbar B)
    (dA : Dbar A) (pA : AlmostConnection A) (g : FiberMetric q hp)
    (_hA : FiberwiseKahlerFor g A) (o : Origin g dA) :
    PullbackVerticalHom B × (TwistIsometry β g → FiberwiseKahlerFor g B → QMap B) :=
  let θ := inverseHiggs g β o.val pA
  (θ, fun _ _ => rawBar β dA₀ dB₀ dA θ)

/-!
Additional verification for Definition 6.3.

For a particular almost connection one only needs its difference from the
chosen origin, divided by twice the radius, to be smooth. This is necessary
as well as sufficient. No smoothness of the radius is inferred at a zero
of that difference. The two affine transformations below cancel when
the same references, metric and origin are retained.
-/

omit [FiniteDimensional ℝ V] in
theorem hom_ext {u v : PullbackVerticalHom A}
    (h : ∀ x w, u.toReal x w = v.toReal x w) : u = v := by
  have H : u.toReal = v.toReal := funext fun x => ContinuousLinearMap.ext (h x)
  cases u
  cases v
  cases H
  rfl

omit [FiniteDimensional ℝ V] in
theorem difference_eq_of_value (s t : Operator A c) (a : VerticalForm A c)
    (h : t.value = shiftValue s a) (x : X) (v : F) :
    (difference s t).coeff x v = a.coeff x v := by
  apply vertical_injective A x
  rw [difference_class, h]
  change injectVertical A x (a.coeff x v) + s.value x v - s.value x v = _
  rw [add_sub_cancel_right]

omit [FiniteDimensional ℝ V] in
/-- In (6.2), applying (6.5) with the original Higgs field recovers the
initial Dolbeault operator as a map into the actual quotient. -/
theorem rawBar_forward (β : RelativeTwistingMap A B) (dA₀ : Dbar A)
    (dB₀ dB : Dbar B) (θ : AlmostHiggs B) :
    rawBar β dA₀ dB₀ (forwardDbar β dA₀ dB₀ dB θ) θ.val = dB.value := by
  funext x
  apply LinearMap.ext
  intro v
  let h := (thetaBarJ A θ.val).coeff x v
  let w := (difference dB₀ dB).coeff x v
  let dA := forwardDbar β dA₀ dB₀ dB θ
  have hd : (difference dA₀ dA).coeff x v = (β.toReal x).symm (w + h) :=
    difference_eq_of_value dA₀ dA (transport (reverseTwist β)
      (addForms (difference dB₀ dB) (thetaBarJ A θ.val))) rfl x v
  change injectVertical B x (β.toReal x ((difference dA₀ dA).coeff x v) - h) +
    dB₀.value x v = dB.value x v
  rw [hd, ContinuousLinearEquiv.apply_symm_apply, add_sub_cancel_right]
  change injectVertical B x ((difference dB₀ dB).coeff x v) + _ = _
  rw [difference_class, sub_add_cancel]

omit [FiniteDimensional ℝ V] in
/-- Conversely, (6.2) recovers the given Dolbeault operator after (6.5). -/
theorem forward_rawBar (β : RelativeTwistingMap A B) (dA₀ : Dbar A)
    (dB₀ : Dbar B) (dA : Dbar A) (θ : AlmostHiggs B) (dB : Dbar B)
    (hb : dB.value = rawBar β dA₀ dB₀ dA θ.val) :
    (forwardDbar β dA₀ dB₀ dB θ).value = dA.value := by
  funext x
  apply LinearMap.ext
  intro v
  let h := (thetaBarJ A θ.val).coeff x v
  let w := (difference dA₀ dA).coeff x v
  have hd : (difference dB₀ dB).coeff x v = β.toReal x w - h :=
    difference_eq_of_value dB₀ dB (subForms (transport β (difference dA₀ dA))
      (thetaBarJ A θ.val)) hb x v
  change injectVertical A x ((β.toReal x).symm ((difference dB₀ dB).coeff x v + h)) +
    dA₀.value x v = dA.value x v
  rw [hd, sub_add_cancel, ContinuousLinearEquiv.symm_apply_apply]
  change injectVertical A x ((difference dA₀ dA).coeff x v) + _ = _
  rw [difference_class, sub_add_cancel]

/-- Here the set of ratios excludes the zero vector. The denominator
and numerator are the lengths for the supplied metric. -/
theorem radius_nonzero_lub (g : FiberMetric q hp) (β : RelativeTwistingMap A B)
    (gap : ∀ x, A.J x - B.J x ≠ 0) (x : X) :
    IsLUB {t : ℝ | ∃ v : Vert q x, v ≠ 0 ∧ t =
        Real.sqrt (g.g x ((A.J x - B.J x) v) ((A.J x - B.J x) v)) /
        Real.sqrt (g.g x v v)} (twistingRadius g A B x) := by
  obtain ⟨hl, _, _⟩ := scaledTwistingIsomorphism g gap β
  constructor
  · rintro _ ⟨v, _, rfl⟩
    exact (hl x).1 (Set.mem_range_self v)
  · intro b hb
    have hn : ∃ v : Vert q x, v ≠ 0 := by
      by_contra he
      apply gap x
      apply ContinuousLinearMap.ext
      intro v
      have hv : v = 0 := by
        by_contra h
        exact he ⟨v, h⟩
      rw [hv, map_zero, map_zero]
    obtain ⟨w, hw⟩ := hn
    have hb₀ : 0 ≤ b := le_trans (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      (hb ⟨w, hw, rfl⟩)
    apply (hl x).2
    rintro _ ⟨v, rfl⟩
    by_cases hv : v = 0
    · subst v
      change metricNormRatio (g.g x) (A.J x - B.J x) 0 ≤ b
      simp only [metricNormRatio, map_zero, Real.sqrt_zero, zero_div]
      exact hb₀
    · exact hb ⟨v, hv, rfl⟩

/-- Criterion expressed entirely in the A-bundle before applying β. -/
def dividedDifference (g : FiberMetric q hp) (B : FiberwiseComplexStructure q)
    (o p : AlmostConnection A) : PullbackVerticalHom A :=
  (homOfForm (difference o p)).rescale (fun x => (2 * twistingRadius g A B x)⁻¹)

omit [FiniteDimensional ℝ V] in
theorem inverse_eq_twist (g : FiberMetric q hp) (β : RelativeTwistingMap A B)
    (o p : AlmostConnection A) :
    inverseHiggs g β o p = (dividedDifference g B o p).twist β := by
  apply hom_ext
  intro x v
  change (2 * twistingRadius g A B x)⁻¹ • β.toReal x ((difference o p).coeff x v) =
    β.toReal x ((2 * twistingRadius g A B x)⁻¹ • (difference o p).coeff x v)
  rw [map_smul]

omit [FiniteDimensional ℝ V] in
theorem twist_smooth_iff (β : RelativeTwistingMap A B) (D : PullbackVerticalHom A) :
    (D.twist β).SmoothOn Set.univ ↔ D.SmoothOn Set.univ := by
  constructor
  · intro h
    have he : (D.twist β).twist (reverseTwist β) = D := by
      apply hom_ext
      intro x v
      exact (β.toReal x).symm_apply_apply (D.toReal x v)
    have ht : ((D.twist β).twist (reverseTwist β)).SmoothOn Set.univ :=
      transport_smooth (reverseTwist β) (formOfHom (D.twist β)) h
    rwa [he] at ht
  · exact fun h => transport_smooth β (formOfHom D) h

omit [FiniteDimensional ℝ V] in
/-- Exact domain of the pair (6.4) and (6.5), without global radius
regularity. The test uses only the metric, A, B and the input difference. -/
theorem inverse_pair_iff (g : FiberMetric q hp) (β : RelativeTwistingMap A B)
    (dA₀ : Dbar A) (dB₀ : Dbar B) (dA : Dbar A) (o p : AlmostConnection A) :
    (∃ (θ : AlmostHiggs B) (dB : Dbar B), θ.val = inverseHiggs g β o p ∧
      dB.value = rawBar β dA₀ dB₀ dA θ.val) ↔
      (dividedDifference g B o p).SmoothOn Set.univ := by
  have he : (inverseHiggs g β o p).SmoothOn Set.univ ↔
      (dividedDifference g B o p).SmoothOn Set.univ := by
    rw [inverse_eq_twist, twist_smooth_iff]
  constructor
  · rintro ⟨θ, _, hθ, _⟩
    apply he.mp
    rw [← hθ]
    exact θ.property
  · intro h
    let θ : AlmostHiggs B := ⟨_, he.mpr h⟩
    exact ⟨θ, ⟨_, rawBar_smooth β dA₀ dB₀ dA θ.val θ.property⟩, rfl, rfl⟩

omit [FiniteDimensional ℝ V] in
/-- If the input is the chosen origin, both output fields are smooth
even when the radius is not smooth. -/
theorem inverse_origin (g : FiberMetric q hp) (β : RelativeTwistingMap A B)
    (dA₀ : Dbar A) (dB₀ : Dbar B) (dA : Dbar A) (o : AlmostConnection A) :
    ∃ (θ : AlmostHiggs B) (dB : Dbar B), θ.val = inverseHiggs g β o o ∧
      dB.value = rawBar β dA₀ dB₀ dA θ.val ∧ ∀ x v, θ.val.toReal x v = 0 := by
  have hz (x : X) (v : F) : (difference o o).coeff x v = 0 := by
    apply vertical_injective A x
    rw [difference_class, sub_self, map_zero]
  have he : dividedDifference g B o o = homOfForm (difference o o) := by
    apply hom_ext
    intro x v
    change (2 * twistingRadius g A B x)⁻¹ • (difference o o).coeff x v =
      (difference o o).coeff x v
    rw [hz, smul_zero]
  have hs : (dividedDifference g B o o).SmoothOn Set.univ := by
    rw [he]
    exact homOfForm_smooth _ (difference_smooth o o)
  obtain ⟨θ, dB, hθ, hd⟩ := (inverse_pair_iff g β dA₀ dB₀ dA o o).mpr hs
  refine ⟨θ, dB, hθ, hd, ?_⟩
  intro x v
  rw [hθ, inverse_eq_twist, he]
  change β.toReal x ((difference o o).coeff x v) = 0
  rw [hz, map_zero]

/-- For the same origin and metric, the connection formulas are
equivalent in both directions. No smoothness of the radius is used. -/
theorem connection_iff_inverse (g : FiberMetric q hp) (β : RelativeTwistingMap A B)
    (gap : ∀ x, A.J x - B.J x ≠ 0) (θ : PullbackVerticalHom B)
    (o p : AlmostConnection A) :
    p.value = shiftValue o (formOfHom (connectionTerm g β θ)) ↔
      inverseHiggs g β o p = θ := by
  obtain ⟨e, he, hi, _⟩ := (scaledTwistingIsomorphism g gap β).2.2.1
  have h₁ (x : X) (v : F) :
      (formOfHom (connectionTerm g β θ)).coeff x v = e x (θ.toReal x v) :=
    (he x _).symm
  have h₂ (x : X) (v : F) :
      (inverseHiggs g β o p).toReal x v = (e x).symm ((difference o p).coeff x v) :=
    (hi x _).symm
  constructor
  · intro h
    apply hom_ext
    intro x v
    rw [h₂, difference_eq_of_value _ _ _ h, h₁, ContinuousLinearEquiv.symm_apply_apply]
  · intro h
    funext x
    apply LinearMap.ext
    intro v
    have hv : e x (θ.toReal x v) = (difference o p).coeff x v := by
      rw [← h, h₂, ContinuousLinearEquiv.apply_symm_apply]
    change p.value x v = injectVertical A x
      ((formOfHom (connectionTerm g β θ)).coeff x v) + o.value x v
    rw [h₁, hv, difference_class, sub_add_cancel]

/-- Complete cancellation of the four affine equations, with the same
metric, references and origin in the two directions. -/
theorem forward_iff_inverse (g : FiberMetric q hp) (β : RelativeTwistingMap A B)
    (gap : ∀ x, A.J x - B.J x ≠ 0) (dA₀ : Dbar A) (dB₀ : Dbar B)
    (dA : Dbar A) (dB : Dbar B) (o : Origin g dA) (p : AlmostConnection A)
    (θ : AlmostHiggs B) :
    ((forwardDbar β dA₀ dB₀ dB θ).value = dA.value ∧
      p.value = shiftValue o.val (formOfHom (connectionTerm g β θ.val))) ↔
    (inverseHiggs g β o.val p = θ.val ∧
      dB.value = rawBar β dA₀ dB₀ dA θ.val) := by
  rw [connection_iff_inverse g β gap]
  constructor
  · rintro ⟨ha, hθ⟩
    have he : forwardDbar β dA₀ dB₀ dB θ = dA := by
      generalize forwardDbar β dA₀ dB₀ dB θ = u at ha ⊢
      cases u
      cases dA
      cases ha
      rfl
    refine ⟨hθ, ?_⟩
    rw [← he, rawBar_forward]
  · exact fun h => ⟨forward_rawBar β dA₀ dB₀ dA θ dB h.2, h.1⟩

/-- The radius condition is automatic for the anticommuting structures
used in the hyperkähler application, as in the remark following Def. 6.3.
Only the pointwise Hermitian identities are needed for this calculation. -/
theorem radius_anticommuting (g : FiberMetric q hp) (β : RelativeTwistingMap A B)
    (gap : ∀ x, A.J x - B.J x ≠ 0)
    (hA : ∀ x v w, g.g x (A.J x v) (A.J x w) = g.g x v w)
    (hB : ∀ x v w, g.g x (B.J x v) (B.J x w) = g.g x v w)
    (hAB : ∀ x v, A.J x (B.J x v) = -B.J x (A.J x v)) :
    twistingRadius g A B = (fun _ => Real.sqrt 2) ∧ SmoothRadius g A B := by
  have he : twistingRadius g A B = (fun _ => Real.sqrt 2) := by
    funext x
    let G : Vert q x →ₗ[ℝ] Vert q x →ₗ[ℝ] ℝ := g.g x
    have h₁ : ∀ v w, G (A.J x v) (A.J x w) = G v w := hA x
    have h₂ : ∀ v w, G (B.J x v) (B.J x w) = G v w := hB x
    have skew (C : FiberwiseComplexStructure q)
        (hc : ∀ v w, G (C.J x v) (C.J x w) = G v w)
        (v w : Vert q x) : G (C.J x v) w = -G v (C.J x w) := by
      have h := hc v (C.J x w)
      rw [C.square, map_neg] at h
      exact (neg_eq_iff_eq_neg.mp h)
    have ratio (v : Vert q x) (hv : v ≠ 0) :
        Real.sqrt (G ((A.J x - B.J x) v) ((A.J x - B.J x) v)) /
        Real.sqrt (G v v) = Real.sqrt 2 := by
      have hn : G ((A.J x - B.J x) v) ((A.J x - B.J x) v) = 2 * G v v := by
        change G (A.J x v - B.J x v) (A.J x v - B.J x v) = _
        rw [map_sub G, LinearMap.sub_apply, map_sub, map_sub, h₁, h₂,
          skew A h₁, skew B h₂, hAB, map_neg, two_mul]
        abel
      rw [hn, Real.sqrt_mul (show (0 : ℝ) ≤ 2 by exact zero_le_two)]
      exact mul_div_cancel_right₀ _ (Real.sqrt_pos.mpr (g.positive x v hv)).ne'
    have hl := radius_nonzero_lub g β gap x
    apply le_antisymm
    · apply hl.2
      rintro _ ⟨v, hv, rfl⟩
      exact (ratio v hv).le
    · have hn : ∃ v : Vert q x, v ≠ 0 := by
        by_contra hn
        apply gap x
        apply ContinuousLinearMap.ext
        intro v
        have hv : v = 0 := by
          by_contra h
          exact hn ⟨v, h⟩
        rw [hv, map_zero, map_zero]
      obtain ⟨v,hv⟩ := hn
      exact hl.1 ⟨v, hv, (ratio v hv).symm⟩
  refine ⟨he, ?_⟩
  unfold SmoothRadius
  rw [he]
  exact contMDiffOn_const

end Simpson

open Simpson

/-- Li–Sheng, Definition 6.3, the twisted Simpson mechanism.

The forward direction first constructs the Dolbeault operator (6.2).
Its dependent second component takes a symplectic origin associated to
that very operator and produces (6.3). The reverse direction uses the
independently supplied metric and origin to construct (6.4) and (6.5).
The smooth-radius hypotheses are explicit for the two metric choices.
The projected conjugate is identified by thetaBarJ_projection, and the
vertical subtraction convention is verified by difference_class. -/
def twistedSimpsonOperatorsOfSmoothRadius [FiniteDimensional ℝ V]
    (β : RelativeTwistingMap A B) (dA₀ : Dbar A) (dB₀ : Dbar B)
    (gap : ∀ x, A.J x - B.J x ≠ 0) :
    (Dbar B → AlmostHiggs B →
      ∀ {hp : ProjectionWitness q} (g : FiberMetric q hp), FiberwiseKahlerFor g B →
        Σ dA : Dbar A, TwistIsometry β g → FiberwiseKahlerFor g A →
          SmoothRadius g A B → Origin g dA → AlmostConnection A) ×
    ((dA : Dbar A) → AlmostConnection A →
      ∀ {hp : ProjectionWitness q} (g : FiberMetric q hp), FiberwiseKahlerFor g A →
        Origin g dA → SmoothRadius g A B →
          AlmostHiggs B × (TwistIsometry β g → FiberwiseKahlerFor g B → Dbar B)) := by
  constructor
  · intro dB θ hp g _
    refine ⟨forwardDbar β dA₀ dB₀ dB θ, ?_⟩
    intro _ _ hr o
    exact translate o.val (formOfHom (connectionTerm g β θ.val))
      (connectionTerm_smooth g β gap hr θ)
  · intro dA pA hp g hA o hr
    let R := inverseValues β dA₀ dB₀ dA pA g hA o
    have hθ : R.1.SmoothOn Set.univ := inverseHiggs_smooth g β gap hr o.val pA
    refine (⟨R.1, hθ⟩, ?_)
    intro hi hB
    refine ⟨R.2 hi hB, ?_⟩
    exact rawBar_smooth β dA₀ dB₀ dA R.1 hθ


namespace Simpson

variable {hp : ProjectionWitness q}

/-- Source §4, line 1526. A symplectic almost connection is induced by a
pure (1,0)-connection preserving the relative form. In real coordinates
the (1,0)-lift is represented by the pair (l(v), -l(iv)), denoting
(l(v) - i l(iv))/2. Its conjugate is represented by (l(v), l(iv)).
Purity means that the conjugate projects
to the prescribed Dolbeault splitting, and projecting the lift itself
gives the almost connection. PreservesOmega is exactly the relative
Lie derivative test against real horizontal lifts. Both projections
are required of the same smooth real lift. -/
theorem associated_iff_realLift (g : FiberMetric q hp) (d : Dbar A)
    (p : AlmostConnection A) :
    Associated g d p ↔
      ∃ l : LiftField q, (∀ x, LiftSmoothAt false l x) ∧
        (∀ x v, (antiGraph A x).mkQ
          ((liftPair false (l x) v).1, -(liftPair false (l x) v).2) = d.value x v) ∧
        (∀ x v, (antiGraph A x).mkQ (liftPair false (l x) v) = p.value x v) ∧
        PreservesOmega g A l := by
  constructor
  · rintro ⟨l, hl, hd, hp', hw⟩
    refine ⟨l, hl, ?_, hp', hw⟩
    intro x v
    rw [← lift_conjugate]
    exact hd x v
  · rintro ⟨l, hl, hd, hp', hw⟩
    refine ⟨l, hl, ?_, hp', hw⟩
    intro x v
    change (antiGraph A x).mkQ (liftPair true (l x) v) = _
    rw [lift_conjugate]
    exact hd x v

/-- Equations (6.4) and (6.5) on the entire input domain of part (2).
The field and, at the next stage, the quotient map are unconditional.
The criterion for these values to be smooth tests the input difference
divided by twice the radius, before applying the twisting isomorphism.
This can hold even at a point where the radius fails to be smooth. -/
structure InverseResult (β : RelativeTwistingMap A B) (dA₀ : Dbar A)
    (dB₀ : Dbar B) (dA : Dbar A) (pA : AlmostConnection A)
    (g : FiberMetric q hp) (hA : FiberwiseKahlerFor g A) (o : Origin g dA) where
  raw : PullbackVerticalHom B × (TwistIsometry β g → FiberwiseKahlerFor g B → QMap B)
  raw_eq : raw = inverseValues β dA₀ dB₀ dA pA g hA o
  splits : ∀ (hi : TwistIsometry β g) (hB : FiberwiseKahlerFor g B) (x : X),
    ∃ l : Lift q x, ∀ v, liftClass B true l v = raw.2 hi hB x v
  field_iff : raw.1.SmoothOn Set.univ ↔
    (dividedDifference g B o.val pA).SmoothOn Set.univ
  pair_iff : ∀ (hi : TwistIsometry β g) (hB : FiberwiseKahlerFor g B),
    (∃ (θ : AlmostHiggs B) (dB : Dbar B), θ.val = raw.1 ∧ dB.value = raw.2 hi hB) ↔
      (dividedDifference g B o.val pA).SmoothOn Set.univ
  smooth : (dividedDifference g B o.val pA).SmoothOn Set.univ →
    {θ : AlmostHiggs B // θ.val = raw.1} ×
      ((hi : TwistIsometry β g) → (hB : FiberwiseKahlerFor g B) →
        {dB : Dbar B // dB.value = raw.2 hi hB})
  of_radius : SmoothRadius g A B → (dividedDifference g B o.val pA).SmoothOn Set.univ
  at_origin : pA = o.val → (dividedDifference g B o.val pA).SmoothOn Set.univ

/-- No radius regularity or nonvanishing of the connection difference
is required for this construction. -/
def inverseResult [FiniteDimensional ℝ V] (β : RelativeTwistingMap A B)
    (dA₀ : Dbar A) (dB₀ : Dbar B) (gap : ∀ x, A.J x - B.J x ≠ 0)
    (dA : Dbar A) (pA : AlmostConnection A) (g : FiberMetric q hp)
    (hA : FiberwiseKahlerFor g A) (o : Origin g dA) :
    InverseResult β dA₀ dB₀ dA pA g hA o := by
  let R := inverseValues β dA₀ dB₀ dA pA g hA o
  have he : R.1.SmoothOn Set.univ ↔ (dividedDifference g B o.val pA).SmoothOn Set.univ := by
    change (inverseHiggs g β o.val pA).SmoothOn Set.univ ↔ _
    rw [inverse_eq_twist, twist_smooth_iff]
  refine ⟨R, rfl, ?_, he, ?_, ?_, ?_, ?_⟩
  · intro _ _ x
    exact rawBar_splits β dA₀ dB₀ dA R.1 x
  · intro hi hB
    rw [← inverse_pair_iff g β dA₀ dB₀ dA o.val pA]
    constructor
    · rintro ⟨θ, dB, hθ, hd⟩
      refine ⟨θ, dB, hθ, ?_⟩
      rw [hθ]
      exact hd
    · rintro ⟨θ, dB, hθ, hd⟩
      rw [hθ] at hd
      exact ⟨θ, dB, hθ, hd⟩
  · intro hs
    have hθ := he.mpr hs
    refine (⟨⟨R.1, hθ⟩, rfl⟩, ?_)
    intro hi hB
    exact ⟨⟨R.2 hi hB, rawBar_smooth β dA₀ dB₀ dA R.1 hθ⟩, rfl⟩
  · intro hr
    exact he.mp (inverseHiggs_smooth g β gap hr o.val pA)
  · intro ho
    rw [ho]
    obtain ⟨θ, dB, hθ, hd, _⟩ := inverse_origin g β dA₀ dB₀ dA o.val
    exact (inverse_pair_iff g β dA₀ dB₀ dA o.val o.val).mp ⟨θ, dB, hθ, hd⟩

end Simpson

/-- Definition 6.3, with the forward operation unchanged and the inverse
operation on every input specified in part (2). The latter returns the
actual values, the precise smoothness criterion and a typed smooth pair
on its exact domain. No regularity of the radius is required at entry.
The assumption stated in the introduction and in part (1) suffices for
uniform smoothness, as recorded by InverseResult.of_radius. -/
def twistedSimpsonOperators [FiniteDimensional ℝ V]
    (β : RelativeTwistingMap A B) (dA₀ : Dbar A) (dB₀ : Dbar B)
    (gap : ∀ x, A.J x - B.J x ≠ 0) :
    (Dbar B → AlmostHiggs B →
      ∀ {hp : ProjectionWitness q} (g : FiberMetric q hp), FiberwiseKahlerFor g B →
        Σ dA : Dbar A, TwistIsometry β g → FiberwiseKahlerFor g A →
          SmoothRadius g A B → Origin g dA → AlmostConnection A) ×
    ((dA : Dbar A) → (pA : AlmostConnection A) →
      ∀ {hp : ProjectionWitness q} (g : FiberMetric q hp) (hA : FiberwiseKahlerFor g A)
        (o : Origin g dA), InverseResult β dA₀ dB₀ dA pA g hA o) :=
  ((twistedSimpsonOperatorsOfSmoothRadius β dA₀ dB₀ gap).1,
    fun dA pA {_} g hA o => inverseResult β dA₀ dB₀ gap dA pA g hA o)

end ComplexFiberBundle.Geometry.Twisting
end
