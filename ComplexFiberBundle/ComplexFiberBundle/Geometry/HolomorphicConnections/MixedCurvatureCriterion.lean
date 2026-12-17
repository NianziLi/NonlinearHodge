import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Abel
import ComplexFiberBundle.Cohomology.Dolbeault.LocalDolbeault
import ComplexFiberBundle.Geometry.HolomorphicConnections.RelativeHolomorphicityAndCurvature

noncomputable section

open Filter Topology
open Complex (I I_mul_I)
open scoped ContDiff
open NonlinearHodge.PaperGeometry
open NonlinearHodge.PaperGeometry.ComplexConnections
open NonlinearHodge.PaperGeometry.LocalDolbeault
open NzLean.ComplexGeometry.Lemma215

namespace NzLean.HolomorphicConnections.Lemma33

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000

/-
Li–Sheng, arXiv:2602.13838v3, §3, Lemma 3.3 (lem:hol_conn_curv),
using Curvature11Local_eq1 and Lemma 2.15.

We use the smooth adapted bundle atlas, the quotient-valued Dolbeault
operator and the smooth connection of Lemma 2.15. Integrability and
purity are imposed on those very same lifts. The holomorphic tangent
bundle is described intrinsically by its involutive (0,1) distribution.
The holomorphicity test is preservation of this distribution by the
real horizontal vector fields. The standard-coordinate lemma below
identifies this test with joint complex differentiability of the
connection coefficients in holomorphic coordinates.

The parent result is Lemma 3.3. The geometry of arbitrary curve
families, the moduli spaces and the nonabelian Hodge comparison for
Theorem 1.16 (= 6.32) remain separate problems.
-/

universe a

variable {B V : Type*}
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
  [IsScalarTower ℝ ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V]
  [IsScalarTower ℝ ℂ V]

section RealDifferentials

variable {G : Type*} [NormedAddCommGroup G]
  [NormedSpace ℝ G] [NormedSpace ℂ G] [IsScalarTower ℝ ℂ G]

private lemma evalAddMap (L M : G →L[ℝ] V) (Y : G × G) :
    actC (L + M) Y = actC L Y + actC M Y := by
  change L Y.1 + M Y.1 + I • (L Y.2 + M Y.2) =
    (L Y.1 + I • L Y.2) + (M Y.1 + I • M Y.2)
  rw [smul_add]
  abel

private lemma evalAddVector (L : G →L[ℝ] V) (Y Z : G × G) :
    actC L (Y + Z) = actC L Y + actC L Z := by
  change L (Y.1 + Z.1) + I • L (Y.2 + Z.2) =
    (L Y.1 + I • L Y.2) + (L Z.1 + I • L Z.2)
  rw [map_add, map_add, smul_add]
  abel

private lemma antiZero (g : G → V) (p y : G) :
    actC (fderiv ℝ g p) (y, I • y) = 0 ↔
      LocalDolbeault.dbar g p y = 0 := by
  let A := fderiv ℝ g p
  change A y + I • A (I • y) = 0 ↔
    (2 : ℂ)⁻¹ • (A y + I • A (I • y)) = 0
  constructor
  · intro h
    rw [h, smul_zero]
  · intro h
    exact (smul_eq_zero.mp h).resolve_left (inv_ne_zero two_ne_zero)

/-- The real differential is complex linear precisely when its
extension annihilates the antiholomorphic tangent space. -/
private lemma realCR {g : G → V} {p : G}
    (hs : DifferentiableAt ℝ g p) :
    DifferentiableAt ℂ g p ↔
      ∀ y, actC (fderiv ℝ g p) (y, I • y) = 0 := by
  constructor
  · intro h y
    apply (antiZero g p y).mpr
    simp [LocalDolbeault.dbar_eq_zero_of_differentiableAt h]
  · intro hz
    let A := fderiv ℝ g p
    have hI (y : G) : A (I • y) = I • A y := by
      have h : A (I • y) + I • A (I • (I • y)) = 0 := hz (I • y)
      rw [smul_smul, I_mul_I, neg_one_smul, map_neg, smul_neg,
        ← sub_eq_add_neg] at h
      exact sub_eq_zero.mp h
    have hR (r : ℝ) (y : G) : A ((r : ℂ) • y) = (r : ℂ) • A y := by
      calc
        _ = A (r • y) := congrArg A
          (RCLike.real_smul_eq_coe_smul (K := ℂ) r y).symm
        _ = r • A y := A.map_smul r y
        _ = _ := RCLike.real_smul_eq_coe_smul (K := ℂ) r (A y)
    have hC (c : ℂ) (y : G) : A (c • y) = c • A y := by
      calc
        _ = A (((c.re : ℂ) + (c.im : ℂ) * I) • y) := by
          rw [Complex.re_add_im]
        _ = ((c.re : ℂ) + (c.im : ℂ) * I) • A y := by
          simp only [add_smul, mul_smul, map_add, hR, hI]
        _ = _ := by rw [Complex.re_add_im]
    let L : G →L[ℂ] V :=
      { toFun := A
        map_add' := fun y z => A.map_add y z
        map_smul' := fun c y => hC c y
        cont := A.continuous }
    have hL : HasFDerivAt g L p := by
      have hd := hs.hasFDerivAt
      rw [hasFDerivAt_iff_isLittleO] at hd ⊢
      exact hd
    exact hL.differentiableAt

end RealDifferentials

/-- The vertical test of Lemma 2.15 is complex differentiability on
the actual fiber slice, by the real chain rule. -/
private lemma fiberCriterion {g : B × V → V} {p : B × V}
    (hs : DifferentiableAt ℝ g p) :
    DifferentiableAt ℂ (fun z : V => g (p.1, z)) p.2 ↔
      ∀ w : V, LocalDolbeault.dbar g p (0, w) = 0 := by
  let j : V →L[ℝ] B × V :=
    (0 : V →L[ℝ] B).prod (ContinuousLinearMap.id ℝ V)
  have hc : HasFDerivAt (fun _ : V => p.1) (0 : V →L[ℝ] B) p.2 :=
    hasFDerivAt_const _ _
  have hj : HasFDerivAt (fun z : V => (p.1, z)) j p.2 :=
    hc.prodMk (ContinuousLinearMap.id ℝ V).hasFDerivAt
  have hg : HasFDerivAt g (fderiv ℝ g p) ((fun z : V => (p.1, z)) p.2) :=
    hs.hasFDerivAt
  have hf : HasFDerivAt (fun z : V => g (p.1, z))
      ((fderiv ℝ g p).comp j) p.2 := hg.comp p.2 hj
  rw [realCR hf.differentiableAt]
  apply forall_congr'
  intro w
  rw [hf.fderiv, ← antiZero g p (0, w)]
  have he : j (I • w) = I • ((0 : B), w) := by
    change ((0 : B), I • w) = (I • (0 : B), I • w)
    rw [smul_zero]
  change fderiv ℝ g p (0, w) + I • fderiv ℝ g p (j (I • w)) = 0 ↔
    fderiv ℝ g p (0, w) + I • fderiv ℝ g p (I • ((0 : B), w)) = 0
  rw [he]

section Graph

variable {U : Set (B × V)}

/-- The z-coordinate of a complexified real tangent vector. -/
def zComponent (Y : (B × V) × (B × V)) : V :=
  Y.1.2 + I • Y.2.2

/-- The z-coordinate of the complexified Lie bracket, computed by
applying each field as a derivation to the other's z-coordinate. -/
def zBracket (Y Z : B × V → (B × V) × (B × V)) (p : B × V) : V :=
  actC (fderiv ℝ (fun q => zComponent (Z q)) p) (Y p) -
  actC (fderiv ℝ (fun q => zComponent (Y q)) p) (Z p)

/-- Every (0,1) direction is the chosen lift of a conjugate base
vector plus a vertical antiholomorphic vector. The parameter w uses
the unhalved real-pair convention for that vertical summand. -/
def graphField (A : Piece U) (b : Conj B) (w : V) (p : B × V) :
    (B × V) × (B × V) :=
  parts (liftWith A.d 0 p b) + (((0 : B), w), I • ((0 : B), w))

/-- The given smooth (1,0)-connection in the real-pair coordinates
of the imported complexification. -/
def lift10 (A : Piece U) (u : B) (p : B × V) : (B × V) × (B × V) :=
  parts (A.n p u)

def conjugateVector (Y : (B × V) × (B × V)) : (B × V) × (B × V) :=
  (Y.1, -Y.2)

def realHorizontal (A : Piece U) (u : B) (p : B × V) :
    (B × V) × (B × V) :=
  lift10 A u p + conjugateVector (lift10 A u p)

/-- Purity means that conjugation carries the horizontal lift into
the given (0,1) distribution, over the conjugate base vector. -/
def PureLift (A : Piece U) : Prop :=
  ∀ p ∈ U, ∀ u : B, ∃ t : V,
    conjugateVector (lift10 A u p) = graphField A (toConj u) t p

/-- Involutivity of the Dolbeault graph. These generators have fixed
base components, so their bracket is vertical. A vertical vector is
of type (0,1) exactly when its z-component vanishes. The bracket
Leibniz rule makes testing the spanning generators sufficient. -/
def GraphInvolutive (A : Piece U) : Prop :=
  ∀ p ∈ U, ∀ (b : Conj B) (w : V) (c : Conj B) (t : V),
    zBracket (graphField A b w) (graphField A c t) p = 0

/-- The real horizontal vector field is an infinitesimal holomorphic
transformation precisely when its bracket preserves the (0,1) graph.
Here the base bracket again vanishes. Testing all u tests the images
of a local holomorphic frame of the base tangent bundle. -/
def LiftHolomorphicAt (A : Piece U) (p : B × V) (u : B) : Prop :=
  ∀ (b : Conj B) (w : V),
    zBracket (graphField A b w) (realHorizontal A u) p = 0

private lemma zAdd (Y Z : (B × V) × (B × V)) :
    zComponent (Y + Z) = zComponent Y + zComponent Z := by
  change Y.1.2 + Z.1.2 + I • (Y.2.2 + Z.2.2) =
    (Y.1.2 + I • Y.2.2) + (Z.1.2 + I • Z.2.2)
  rw [smul_add]
  abel

private lemma zAnti (Y : (B × V) × (B × V)) (h : Y.2 = I • Y.1) :
    zComponent Y = 0 := by
  unfold zComponent
  rw [h]
  change Y.1.2 + I • (I • Y.1.2) = 0
  rw [smul_smul, I_mul_I, neg_one_smul, add_neg_cancel]

private lemma zSplit (v t : V) :
    (2 : ℂ)⁻¹ • (v + t) + I • ((2 : ℂ)⁻¹ • (I • (t - v))) = v := by
  rw [smul_comm I ((2 : ℂ)⁻¹), smul_smul I I, I_mul_I, neg_one_smul,
    ← smul_add, show v + t + -(t - v) = v + v by abel,
    ← two_smul ℂ v, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]

private lemma zLift (A : Piece U) (u : B) (p : B × V) :
    zComponent (lift10 A u p) = gfun A.n u p := by
  exact zSplit (gfun A.n u p) _

private lemma zGraph (A : Piece U) (b : Conj B) (w : V) (p : B × V) :
    zComponent (graphField A b w p) = dfun A.d b p := by
  unfold graphField
  rw [zAdd, zAnti (((0 : B), w), I • ((0 : B), w)) rfl, add_zero]
  exact zSplit (dfun A.d b p) 0

private lemma zReal (A : Piece U) (hpure : PureLift A)
    (u : B) (p : B × V) (hp : p ∈ U) :
    zComponent (realHorizontal A u p) =
      gfun A.n u p + dfun A.d (toConj u) p := by
  obtain ⟨t, ht⟩ := hpure p hp u
  unfold realHorizontal
  rw [zAdd, zLift, ht, zGraph]

/-- Involutivity removes the conjugate horizontal summand from the
Lie derivative. What remains is the tangent Dolbeault derivative of
the prescribed (1,0) lift. -/
private lemma tangentCriterion (A : Piece U) (ho : IsOpen U)
    (hint : GraphInvolutive A) (hpure : PureLift A)
    (p : B × V) (hp : p ∈ U) (u : B) :
    LiftHolomorphicAt A p u ↔
      ∀ (b : Conj B) (w : V),
        actC (fderiv ℝ (gfun A.n u) p) (graphField A b w p) =
        actC (fderiv ℝ (dfun A.d b) p) (lift10 A u p) := by
  have hz (b : Conj B) (w : V) :
      (fun q => zComponent (graphField A b w q)) = dfun A.d b :=
    funext (zGraph A b w)
  have hgrad : HasFDerivAt (fun q => zComponent (realHorizontal A u q))
      (fderiv ℝ (gfun A.n u) p + fderiv ℝ (dfun A.d (toConj u)) p) p := by
    have hg : ContDiffAt ℝ ∞ (gfun A.n u) p := (A.smoothN p hp u).1.snd
    have hd : ContDiffAt ℝ ∞ (dfun A.d (toConj u)) p :=
      (A.smoothD p hp (toConj u)).snd
    have hg' := (hg.differentiableAt (by simp)).hasFDerivAt
    have hd' := (hd.differentiableAt (by simp)).hasFDerivAt
    apply (hg'.add hd').congr_of_eventuallyEq
    filter_upwards [ho.mem_nhds hp] with q hq
    exact zReal A hpure u q hq
  obtain ⟨t, ht⟩ := hpure p hp u
  have hreal : realHorizontal A u p =
      lift10 A u p + graphField A (toConj u) t p :=
    congrArg (fun Y => lift10 A u p + Y) ht
  unfold LiftHolomorphicAt
  apply forall_congr'
  intro b
  apply forall_congr'
  intro w
  have hi := hint p hp b w (toConj u) t
  unfold zBracket at hi ⊢
  rw [hz (toConj u) t, hz b w, sub_eq_zero] at hi
  rw [hgrad.fderiv, hz b w, sub_eq_zero, evalAddMap, hreal,
    evalAddVector _ (lift10 A u p) (graphField A (toConj u) t p), hi]
  constructor
  · exact fun h => add_right_cancel h
  · intro h
    rw [h]

/-- In a holomorphic chart the graph is precisely the usual
antiholomorphic tangent space. In such coordinates the intrinsic
criterion above is joint holomorphicity in s and z. The main theorem
does not require a choice of these charts. -/
theorem inHolomorphicCoordinates (A : Piece U) (ho : IsOpen U)
    (hint : GraphInvolutive A) (hpure : PureLift A)
    (standard : ∀ q ∈ U, ∀ Y : (B × V) × (B × V),
      (∃ (b : Conj B) (w : V), graphField A b w q = Y) ↔ Y.2 = I • Y.1)
    (p : B × V) (hp : p ∈ U) (u : B) :
    LiftHolomorphicAt A p u ↔ DifferentiableAt ℂ (gfun A.n u) p := by
  have flat (b : Conj B) :
      actC (fderiv ℝ (dfun A.d b) p) (lift10 A u p) = 0 := by
    have hc : HasFDerivAt (fun _ : B × V => (0 : V))
        (0 : (B × V) →L[ℝ] V) p := hasFDerivAt_const _ _
    have hd : HasFDerivAt (dfun A.d b) (0 : (B × V) →L[ℝ] V) p := by
      apply hc.congr_of_eventuallyEq
      filter_upwards [ho.mem_nhds hp] with q hq
      have he := (standard q hq (graphField A b 0 q)).mp ⟨b, 0, rfl⟩
      exact (zGraph A b 0 q).symm.trans (zAnti _ he)
    rw [hd.fderiv]
    change (0 : V) + I • (0 : V) = 0
    rw [smul_zero, add_zero]
  have hg : ContDiffAt ℝ ∞ (gfun A.n u) p := (A.smoothN p hp u).1.snd
  rw [tangentCriterion A ho hint hpure p hp u,
    realCR (hg.differentiableAt (by simp))]
  constructor
  · intro h v
    obtain ⟨b, w, he⟩ := (standard p hp (v, I • v)).mpr rfl
    rw [← he]
    exact (h b w).trans (flat b)
  · intro h b w
    have he := (standard p hp (graphField A b w p)).mp ⟨b, w, rfl⟩
    rw [flat b]
    have hy := h (graphField A b w p).1
    rw [← he] at hy
    exact hy

/-- Split the full Dolbeault derivative into its vertical part and
the mixed bracket coefficient of Lemma 2.15. This is the local
calculation used in Curvature11Local_eq1. -/
private lemma chartCriterion (A : Piece U) (ho : IsOpen U)
    (hint : GraphInvolutive A) (hpure : PureLift A)
    (p : B × V) (hp : p ∈ U) (u : B) :
    LiftHolomorphicAt A p u ↔
      DifferentiableAt ℂ (fun z : V => gfun A.n u (p.1, z)) p.2 ∧
      ∀ b : Conj B, localValue A.n A.d p u b = 0 := by
  have hg : ContDiffAt ℝ ∞ (gfun A.n u) p := (A.smoothN p hp u).1.snd
  rw [tangentCriterion A ho hint hpure p hp u,
    fiberCriterion (hg.differentiableAt (by simp))]
  have mixed (b : Conj B) : localValue A.n A.d p u b =
      actC (fderiv ℝ (dfun A.d b) p) (lift10 A u p) -
      actC (fderiv ℝ (gfun A.n u) p) (parts (liftWith A.d 0 p b)) := by
    rw [← chart_formula A hp u b] <;> rfl
  have hzero (b : Conj B) : graphField A b 0 p = parts (liftWith A.d 0 p b) := by
    change parts (liftWith A.d 0 p b) + ((0 : B × V), I • (0 : B × V)) = _
    rw [smul_zero]
    exact add_zero _
  constructor
  · intro h
    have h0 (b : Conj B) :
        actC (fderiv ℝ (gfun A.n u) p) (parts (liftWith A.d 0 p b)) =
        actC (fderiv ℝ (dfun A.d b) p) (lift10 A u p) := by
      have e := h b 0
      rw [hzero b] at e
      exact e
    constructor
    · intro w
      apply (antiZero (gfun A.n u) p (0, w)).mp
      have e := h (toConj (0 : B)) w
      unfold graphField at e
      rw [evalAddVector, h0] at e
      exact add_left_cancel (e.trans (add_zero _).symm)
    · intro b
      rw [mixed b, h0 b, sub_self]
  · rintro ⟨hv, hm⟩ b w
    have e := hm b
    rw [mixed b, sub_eq_zero] at e
    unfold graphField
    rw [evalAddVector, (antiZero (gfun A.n u) p (0, w)).mpr (hv w), add_zero]
    exact e.symm

end Graph

variable {X S : Type*} [TopologicalSpace X] [TopologicalSpace S]
  {ι : Type*} {f : X → S} {T : S → Type a} {W : X → Type a}
  [∀ s, AddCommGroup (T s)] [∀ s, Module ℂ (T s)]
  [∀ x, AddCommGroup (W x)] [∀ x, Module ℂ (W x)]
  {C : BundleAtlas (B := B) (V := V) ι f T W}

/-- Holomorphicity of the given splitting, tested on the local base
frames in the involutive complex structure of its Dolbeault operator. -/
def HolomorphicConnection (D : Operator C) : Prop :=
  ∀ i, ∀ p ∈ (C.chart i).target, ∀ u : B,
    LiftHolomorphicAt (D.data i) p u

/-- Fiberwise holomorphicity of the connection coefficients. -/
def RelativelyHolomorphic (D : Operator C) : Prop :=
  ∀ i, ∀ p ∈ (C.chart i).target, ∀ u : B,
    DifferentiableAt ℂ (fun z : V => gfun (D.data i).n u (p.1, z)) p.2

/-- Lemma 2.15 applied to this operator. Relative holomorphicity
makes the projected bracket lift-independent and gives a unique
smooth global mixed tensor with the stated coordinate formula. -/
theorem mixedTensor_of_relative (D : Operator C) (hr : RelativelyHolomorphic D) :
    WellDefined D ∧ LiftIndependent D ∧
    (∃! R : MixedTensor C, Represents D R ∧ SmoothTensor C R ∧ HasLocalFormula D R) ∧
    (∀ i, ∀ p ∈ (C.chart i).target, ∀ (u : B) (b : Conj B),
      bracketValue (D.data i) (liftWith (D.data i).d 0) p u b =
        localValue (D.data i).n (D.data i).d p u b) := by
  obtain ⟨hl, _, hc, _, hb, _, hex⟩ := globalMixedCurvature D
  have hw : WellDefined D := by
    apply hc.mpr
    intro i p hp u
    have hg : ContDiffAt ℝ ∞ (gfun (D.data i).n u) p :=
      ((D.data i).smoothN p hp u).1.snd
    exact (fiberCriterion (hg.differentiableAt (by simp))).mp (hr i p hp u)
  exact ⟨hw, hl.mp hw, hex hw, hb⟩

/-- Evaluate the projected mixed bracket on actual base tangent
vectors and return its value in the relative tangent fiber W x.
The chart supplies the frames for the evaluation. Under the relative
condition, mixedTensor_of_relative gives its intrinsic descent. -/
def mixedAt (D : Operator C) (i : ι) (x : X)
    (hi : x ∈ (C.chart i).source) (u : T (f x)) (b : Conj (T (f x))) : W x :=
  (C.vertFrame i x hi).symm
    (bracketValue (D.data i) (liftWith (D.data i).d 0) (C.chart i x)
      (C.baseFrame i x hi u) (toConj (C.baseFrame i x hi (ofConj b))))

private lemma mixedValues_iff (D : Operator C) :
    (∀ (i : ι) (x : X) (hi : x ∈ (C.chart i).source)
      (u : T (f x)) (b : Conj (T (f x))), mixedAt D i x hi u b = 0) ↔
    ∀ i, ∀ p ∈ (C.chart i).target, ∀ (u : B) (b : Conj B),
      bracketValue (D.data i) (liftWith (D.data i).d 0) p u b = 0 := by
  constructor
  · intro h i p hp u b
    let x := (C.chart i).symm p
    have hi : x ∈ (C.chart i).source := (C.chart i).map_target hp
    have he : C.chart i x = p := (C.chart i).right_inv hp
    let L := C.baseFrame i x hi
    let J := C.vertFrame i x hi
    have e := h i x hi (L.symm u) (toConj (L.symm (ofConj b)))
    change J.symm (bracketValue (D.data i) (liftWith (D.data i).d 0)
      (C.chart i x) (L (L.symm u)) (toConj (L (L.symm (ofConj b))))) = 0 at e
    rw [L.apply_symm_apply u, L.apply_symm_apply (ofConj b), he] at e
    have e' := congrArg J e
    rw [J.apply_symm_apply, map_zero] at e'
    exact e'
  · intro h i x hi u b
    unfold mixedAt
    rw [h i (C.chart i x) ((C.chart i).map_source hi), map_zero]

/-- Lemma 3.3. For an arbitrary integrable Dolbeault operator and a
pure smooth (1,0) lift, holomorphicity is equivalent to relative
holomorphicity and pointwise vanishing of the global mixed curvature.
Both directions use the same operator, its own vertical tangent fibers
and its actual projected Lie bracket. -/
theorem holomorphic_iff_relative_and_mixed_zero (D : Operator C)
    (integrable : ∀ i, GraphInvolutive (D.data i))
    (pureLift : ∀ i, PureLift (D.data i)) :
    HolomorphicConnection D ↔
      RelativelyHolomorphic D ∧
      ∀ (i : ι) (x : X) (hi : x ∈ (C.chart i).source)
        (u : T (f x)) (b : Conj (T (f x))), mixedAt D i x hi u b = 0 := by
  have hc (i : ι) (p : B × V) (hp : p ∈ (C.chart i).target) (u : B) :=
    chartCriterion (D.data i) (C.chart i).open_target
      (integrable i) (pureLift i) p hp u
  constructor
  · intro h
    have hr : RelativelyHolomorphic D := fun i p hp u =>
      ((hc i p hp u).mp (h i p hp u)).1
    have hbr := (mixedTensor_of_relative D hr).2.2.2
    refine ⟨hr, (mixedValues_iff D).mpr ?_⟩
    intro i p hp u b
    exact (hbr i p hp u b).trans (((hc i p hp u).mp (h i p hp u)).2 b)
  · rintro ⟨hr, hF⟩ i p hp u
    have hbr := (mixedTensor_of_relative D hr).2.2.2
    refine (hc i p hp u).mpr ⟨hr i p hp u, ?_⟩
    intro b
    exact (hbr i p hp u b).symm.trans ((mixedValues_iff D).mp hF i p hp u b)

end NzLean.HolomorphicConnections.Lemma33

end
