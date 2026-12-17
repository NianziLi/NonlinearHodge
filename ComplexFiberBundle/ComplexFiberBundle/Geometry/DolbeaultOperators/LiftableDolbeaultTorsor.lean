import ComplexFiberBundle.Geometry.DolbeaultOperators.DolbeaultAffineSpace
import ComplexFiberBundle.Geometry.DolbeaultOperators.FiberwiseLiftingCriterion

/-!
Li–Sheng, Lemma 2.12, lem:LC_space.
The ambient translation of Lemma 2.4 is written in the centered quotient
frames used by Lemma 2.9. We prove its coefficient formula, restrict it
using the fiberwise Cauchy–Riemann criterion, and identify the resulting
complex vector space by restriction to the fibers of f.

This proves the affine-space assertion for liftable operators. The
geometric moduli construction and comparison in Theorem 1.16 remain
separate from this result.
-/

noncomputable section

open TopologicalSpace Filter Set
open scoped Manifold ContDiff Topology
open NonlinearHodge.PaperGeometry.ComplexConnections (toConj ofConj projection)
open NzLean.ComplexGeometry.AdaptedLifts
open NzLean.ComplexGeometry.AdaptedLifts.Atlas
open NzLean.ComplexGeometry.CoordinateLifting29

namespace ComplexFiberBundle.Geometry.DolbeaultOperators

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000

universe u v

variable {n m : ℕ}

namespace Liftable

private abbrev targetOf {U W : Type} (_ : U → W) := W

/-- The conjugate base tangent space used by the quotient operator. -/
abbrev AntiBase (n : ℕ) := targetOf (fun b : BVec n => toConj b)

/-- A vertical-valued (0,1)-form in centered frames. -/
abbrev AntiForm (n m : ℕ) := AntiBase n →ₗ[ℂ] BVec m

/-- Restriction to fibers, retaining the centered frame at each point. -/
abbrev FiberFamily (n m : ℕ) {X : Type u} {S : Type v} (f : X → S) :=
  ∀ s : S, {x : X // f x = s} → AntiForm n m

def overFibers (n m : ℕ) {X : Type u} {S : Type v} (f : X → S) :
    (X → AntiForm n m) ≃ₗ[ℂ] FiberFamily n m f where
  toFun a s x := a x.val
  invFun A x := A (f x) ⟨x,rfl⟩
  left_inv _ := rfl
  right_inv A := by
    funext s x
    rcases x with ⟨y,hy⟩
    subst s
    rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The vertical (1,0) inclusion in the complexified total tangent. -/
def embed (a : AntiForm n m) : Lift n m :=
  ((LinearMap.inr ℂ (BVec n) (BVec m)).comp a).prod 0

/-- Extract the unbarred vertical block of a quotient splitting. -/
def centerMap (d : QOp n m) : AntiForm n m where
  toFun b := (standardLift d b).1.2
  map_add' b c := congrArg (fun z : CT n m => z.1.2)
    (map_add (standardLift d) b c)
  map_smul' c b := congrArg (fun z : CT n m => z.1.2)
    (map_smul (standardLift d) c b)

/-- Add the vertical block before taking the quotient by the conjugate
vertical tangent. The projection of the splitting is unchanged. -/
def shiftAt (a : AntiForm n m) (d : QOp n m) : QOp n m :=
  ⟨(Vbar n m).mkQ.comp (standardLift d + embed a), by
    intro b
    have hp := represents_projects (standard_represents d) b
    have hz : projection (pr n m) (embed a b) = 0 := rfl
    change projection (pr n m) (standardLift d b + embed a b) = (0,b)
    rw [map_add, hp, hz, add_zero]⟩

lemma shiftAt_apply (a : AntiForm n m) (d : QOp n m) (b : AntiBase n) :
    (shiftAt a d).val b = d.val b + (Vbar n m).mkQ ((0,a b),0) := by
  change (Vbar n m).mkQ (standardLift d b + ((0,a b),0)) = _
  rw [map_add, standard_represents d b]

private lemma center_shift (a : AntiForm n m) (d : QOp n m) :
    centerMap (shiftAt a d) = centerMap d + a := by
  have hr : Represents (shiftAt a d) (standardLift d + embed a) := fun _ => rfl
  apply LinearMap.ext
  intro b
  have e := (represents_iff_center _ _ (represents_projects hr)).mp hr (ofConj b)
  rw [(read_components (standardLift d + embed a) (ofConj b)).1,
    (read_components (standardLift (shiftAt a d)) (ofConj b)).1] at e
  exact e.symm

private lemma center_ext {d e : QOp n m} (h : centerMap d = centerMap e) : d = e := by
  have hr : Represents e (standardLift d) := by
    apply (represents_iff_center e _ (represents_projects (standard_represents d))).mpr
    intro b
    rw [(read_components (standardLift d) b).1,
      (read_components (standardLift e) b).1]
    exact LinearMap.congr_fun h (toConj b)
  apply Subtype.ext
  apply LinearMap.ext
  intro b
  exact (standard_represents d b).symm.trans (hr b)

def translateField {X : Type u} (a : X → AntiForm n m) (d : X → QOp n m) :
    X → QOp n m := fun x => shiftAt (a x) (d x)

def subtractFields {X : Type u} (d e : X → QOp n m) : X → AntiForm n m :=
  fun x => centerMap (d x) - centerMap (e x)

private lemma zero_translate {X : Type u} (d : X → QOp n m) :
    translateField 0 d = d := by
  funext x
  apply center_ext
  change centerMap (shiftAt 0 (d x)) = centerMap (d x)
  rw [center_shift, add_zero]

private lemma add_translate {X : Type u} (a b : X → AntiForm n m)
    (d : X → QOp n m) :
    translateField (a + b) d = translateField a (translateField b d) := by
  funext x
  apply center_ext
  change centerMap (shiftAt (a x + b x) (d x)) =
    centerMap (shiftAt (a x) (shiftAt (b x) (d x)))
  rw [center_shift, center_shift, center_shift]
  abel

private lemma translate_subtract {X : Type u} (d e : X → QOp n m) :
    translateField (subtractFields d e) e = d := by
  funext x
  apply center_ext
  change centerMap (shiftAt (centerMap (d x) - centerMap (e x)) (e x)) =
    centerMap (d x)
  rw [center_shift]
  abel

private lemma subtract_translate {X : Type u} (a : X → AntiForm n m)
    (d : X → QOp n m) : subtractFields (translateField a d) d = a := by
  funext x
  change centerMap (shiftAt (a x) (d x)) - centerMap (d x) = a x
  rw [center_shift]
  abel

variable {X : Type u} {S : Type v} [TopologicalSpace X] [TopologicalSpace S]
  [ChartedSpace (TVec n m) X] [ChartedSpace (BVec n) S]
  [IsManifold 𝓘(ℝ,TVec n m) ∞ X] [IsManifold 𝓘(ℂ,BVec n) ∞ S]
  {f : X → S} (G : Atlas n m f)

/-- Express the input in the centered base frame, apply the form, and
transport its vertical output into the fixed chart. -/
def verticalCoeff (a : X → AntiForm n m) : Columns n m X := fun i x b =>
  (G.J x i x (0,a x (toConj (basePart (G.J i x x) b)))).2

private lemma frameAddition (i x : X) (d : QOp n m) (a : AntiForm n m)
    (b : BVec n) :
    G.framed i x (standardLift d + embed a) b =
      G.framed i x (standardLift d) b +
        G.J x i x (0,a (toConj (basePart (G.J i x x) b))) := by
  let v := basePart (G.J i x x) b
  have he : realLift (standardLift d + embed a) v =
      realLift (standardLift d) v + (0,a (toConj v)) := by
    let z := standardLift d (toConj v)
    change (z.1 + (0,a (toConj v))) + ofConj (z.2 + 0) =
      (z.1 + ofConj z.2) + (0,a (toConj v))
    rw [add_zero, add_right_comm]
  change G.J x i x (realLift (standardLift d + embed a) v) =
    G.J x i x (realLift (standardLift d) v) + G.J x i x (0,a (toConj v))
  rw [he, map_add]

/-- The local coefficient identity Γ = Γ₀ + Φ of Lemma 2.12. -/
lemma translate_coeff (a : X → AntiForm n m) (d : X → QOp n m)
    (i x : X) (hi : x ∈ (G.t i).source) (b : BVec n) :
    G.coeff (translateField a d) i x b = G.coeff d i x b + verticalCoeff G a i x b := by
  let T := G.framed i x (standardLift (d x) + embed (a x))
  let R := G.framed i x (standardLift (d x))
  let v (u : BVec n) := basePart (G.J i x x) u
  let W (u : BVec n) := G.J x i x (0,a x (toConj (v u)))
  have hT (u : BVec n) : T u = R u + W u := frameAddition G i x (d x) (a x) u
  have hW : W (Complex.I • b) = -(Complex.I • W b) := by
    obtain ⟨_,hbase,_⟩ := G.blocks i x x hi (G.center x)
    have hv : v (Complex.I • b) = Complex.I • v b := hbase b
    have ha : a x (toConj (Complex.I • v b)) =
        (-Complex.I) • a x (toConj (v b)) := by
      have he := antiPart_I (realLift (embed (a x))) (v b)
      rw [(read_components (embed (a x)) (Complex.I • v b)).1,
        (read_components (embed (a x)) (v b)).1] at he
      rw [neg_smul]
      exact congrArg Prod.snd he
    dsimp only [W]
    rw [hv, ha, (G.vertical_change x i x (G.center x) hi (-Complex.I)
      (a x (toConj (v b)))).2, neg_smul]
  have he : antiPart T b = antiPart R b + W b := by
    have half : (2 : ℝ)⁻¹ • (W b + W b) = W b := by
      rw [← two_smul ℝ, smul_smul, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0),
        one_smul]
    change (2 : ℝ)⁻¹ • (T b + Complex.I • T (Complex.I • b)) =
      (2 : ℝ)⁻¹ • (R b + Complex.I • R (Complex.I • b)) + W b
    rw [hT b, hT (Complex.I • b), hW, smul_add Complex.I, smul_neg,
      smul_smul, Complex.I_mul_I, neg_one_smul, neg_neg, add_add_add_comm,
      smul_add, half]
  have hr : Represents (translateField a d x) (standardLift (d x) + embed (a x)) :=
    fun _ => rfl
  exact (G.representative_coeff (translateField a d) i x hi _ hr b).symm.trans
    (congrArg Prod.snd he)

private lemma slice_target (i x : X) (hi : x ∈ (G.t i).source) :
    ∀ᶠ z : BVec m in 𝓝 (G.t i x).2, ((G.t i x).1,z) ∈ (G.t i).target := by
  have hs : ContDiffAt ℝ ∞ (fun z : BVec m => ((G.t i x).1,z)) (G.t i x).2 :=
    contDiffAt_const.prodMk contDiffAt_id
  have ht : Tendsto (fun z : BVec m => ((G.t i x).1,z))
      (𝓝 (G.t i x).2) (𝓝 (G.t i x)) := hs.continuousAt.tendsto
  have ho : ∀ᶠ t in 𝓝 (G.t i x), t ∈ (G.t i).target :=
    (G.t i).open_target.mem_nhds ((G.t i).map_source hi)
  exact ht.eventually ho

private lemma regular_congr {C K : Columns n m X} (h : RegularColumns G C)
    (he : ∀ i x, x ∈ (G.t i).source → ∀ b, K i x b = C i x b) :
    RegularColumns G K := by
  constructor
  · intro i x hi b
    apply (h.1 i x hi b).congr_of_eventuallyEq
    have ht : Tendsto (fun t : TVec n m × BVec n => t.1)
        (𝓝 (G.t i x,b)) (𝓝 (G.t i x)) := continuous_fst.continuousAt.tendsto
    have ho : ∀ᶠ t in 𝓝 (G.t i x), t ∈ (G.t i).target :=
      (G.t i).open_target.mem_nhds ((G.t i).map_source hi)
    exact (ht.eventually ho).mono fun t h' => he i _ ((G.t i).map_target h') t.2
  · intro i x hi b
    refine ((h.2 i x hi b).hasFDerivAt.congr_of_eventuallyEq ?_).differentiableAt
    exact (slice_target G i x hi).mono fun z hz => he i _ ((G.t i).map_target hz) b

private lemma regular_add {C K : Columns n m X}
    (hc : RegularColumns G C) (hk : RegularColumns G K) :
    RegularColumns G (C + K) :=
  ⟨fun i x h b => (hc.1 i x h b).add (hk.1 i x h b),
    fun i x h b => (hc.2 i x h b).add (hk.2 i x h b)⟩

private lemma regular_sub {C K : Columns n m X}
    (hc : RegularColumns G C) (hk : RegularColumns G K) :
    RegularColumns G (C - K) :=
  ⟨fun i x h b => (hc.1 i x h b).sub (hk.1 i x h b),
    fun i x h b => (hc.2 i x h b).sub (hk.2 i x h b)⟩

private lemma regular_smul (c : ℂ) {C : Columns n m X} (h : RegularColumns G C) :
    RegularColumns G (c • C) := by
  constructor
  · intro i x hi b
    have hc : ContDiffAt ℝ ∞ (fun _ : TVec n m × BVec n => c) (G.t i x,b) :=
      contDiffAt_const
    exact hc.smul (h.1 i x hi b)
  · intro i x hi b
    have hc : DifferentiableAt ℂ (fun _ : BVec m => c) (G.t i x).2 :=
      (hasFDerivAt_const _ _).differentiableAt
    exact hc.smul (h.2 i x hi b)

/-- Smooth sections of the vertical-valued antiholomorphic cotangent
bundle whose chart coefficients are holomorphic in the fiber variables. -/
def verticalSections : Submodule ℂ (X → AntiForm n m) where
  carrier := {a | RegularColumns G (verticalCoeff G a)}
  zero_mem' := by
    have hz : verticalCoeff G (0 : X → AntiForm n m) = 0 := by
      funext i x b
      exact congrArg Prod.snd (map_zero (G.J x i x))
    change RegularColumns G (verticalCoeff G 0)
    rw [hz]
    exact ⟨fun _ _ _ _ => contDiffAt_const,
      fun _ _ _ _ => (hasFDerivAt_const _ _).differentiableAt⟩
  add_mem' := by
    intro a d ha hd
    change RegularColumns G (verticalCoeff G a) at ha
    change RegularColumns G (verticalCoeff G d) at hd
    change RegularColumns G (verticalCoeff G (a + d))
    apply regular_congr G (regular_add G ha hd)
    intro i x _ b
    let t := toConj (basePart (G.J i x x) b)
    have e : ((0 : BVec n),a x t + d x t) =
        ((0 : BVec n),a x t) + ((0 : BVec n),d x t) :=
      Prod.ext (zero_add (0 : BVec n)).symm rfl
    exact congrArg Prod.snd
      ((congrArg (fun z : TVec n m => G.J x i x z) e).trans
        (map_add (G.J x i x) (0,a x t) (0,d x t)))
  smul_mem' := by
    intro c a ha
    change RegularColumns G (verticalCoeff G a) at ha
    change RegularColumns G (verticalCoeff G (c • a))
    apply regular_congr G (regular_smul G c ha)
    intro i x hi b
    exact congrArg Prod.snd (G.vertical_change x i x (G.center x) hi c
      (a x (toConj (basePart (G.J i x x) b)))).2

/-- The direct-image model A^{0,1}(S,f_* T_{X/S}), indexed by the actual
fibers. Its regularity is tested after expressing both tangent factors
in common adapted coordinates. -/
def pushforwardForms : Submodule ℂ (FiberFamily n m f) :=
  (verticalSections G).comap (overFibers n m f).symm.toLinearMap

/-- Restriction to the fibers and evaluation at the fiber of a point
are inverse complex-linear maps on the two models of the forms. -/
def directImageEquiv : ↥(verticalSections G) ≃ₗ[ℂ] ↥(pushforwardForms G) where
  toFun a := ⟨overFibers n m f a.val,a.property⟩
  invFun A := ⟨(overFibers n m f).symm A.val,A.property⟩
  left_inv a := Subtype.ext ((overFibers n m f).symm_apply_apply a.val)
  right_inv A := Subtype.ext ((overFibers n m f).apply_symm_apply A.val)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Holomorphy of a form restricted to one fiber. An extension is used
only to evaluate the inverse chart. Its values away from the fiber
are immaterial, as proved by the slice calculation below. -/
def HolomorphicOnFiber (s : S) (A : {x : X // f x = s} → AntiForm n m) : Prop :=
  ∀ a : X → AntiForm n m, (∀ y : {x : X // f x = s}, a y.val = A y) →
    ∀ i x, f x = s → x ∈ (G.t i).source → ∀ b : BVec n,
      DifferentiableAt ℂ (fun z : BVec m =>
        verticalCoeff G a i ((G.t i).symm ((G.t i x).1,z)) b) (G.t i x).2

private lemma slice_fiber (i x : X) (hi : x ∈ (G.t i).source) (z : BVec m)
    (hz : ((G.t i x).1,z) ∈ (G.t i).target) :
    f ((G.t i).symm ((G.t i x).1,z)) = f x := by
  let y := (G.t i).symm ((G.t i x).1,z)
  have hy : y ∈ (G.t i).source := (G.t i).map_target hz
  have he : G.s i (f y) = G.s i (f x) :=
    (G.adapted i y hy).2.symm.trans
      ((congrArg Prod.fst ((G.t i).right_inv hz)).trans (G.adapted i x hi).2)
  exact ((G.s i).left_inv (G.adapted i y hy).1).symm.trans
    ((congrArg (fun t => (G.s i).symm t) he).trans
      ((G.s i).left_inv (G.adapted i x hi).1))

/-- Membership in the direct image means joint smoothness and actual
holomorphy on each fiber, independently of the chosen extensions. -/
theorem pushforward_iff (A : FiberFamily n m f) :
    A ∈ pushforwardForms G ↔
      SmoothInCharts G (verticalCoeff G ((overFibers n m f).symm A)) ∧
      ∀ s, HolomorphicOnFiber G s (A s) := by
  let a := (overFibers n m f).symm A
  have ha (s : S) (y : {x : X // f x = s}) : a y.val = A s y :=
    congrFun (congrFun ((overFibers n m f).apply_symm_apply A) s) y
  change RegularColumns G (verticalCoeff G a) ↔ _
  constructor
  · intro h
    refine ⟨h.1,?_⟩
    intro s c hc i x hx hi b
    refine ((h.2 i x hi b).hasFDerivAt.congr_of_eventuallyEq ?_).differentiableAt
    refine (slice_target G i x hi).mono ?_
    intro z hz
    let y := (G.t i).symm ((G.t i x).1,z)
    have hy : f y = s := (slice_fiber G i x hi z hz).trans hx
    have e : c y = a y := (hc ⟨y,hy⟩).trans (ha s ⟨y,hy⟩).symm
    exact congrArg (fun l : AntiForm n m =>
      (G.J y i y (0,l (toConj (basePart (G.J i y y) b)))).2) e
  · rintro ⟨hs,hf⟩
    exact ⟨hs,fun i x hi b => hf (f x) a (ha (f x)) i x rfl hi b⟩

abbrev Operators := {d : X → QOp n m // G.SmoothD d ∧ Lifting G d}

variable [T2Space X] [SecondCountableTopology X]

/-- The translations preserving the smooth lifting condition are exactly
the fiberwise holomorphic smooth vertical forms. -/
theorem translate_iff (D : Operators G) (a : X → AntiForm n m) :
    (G.SmoothD (translateField a D.val) ∧ Lifting G (translateField a D.val)) ↔
      a ∈ verticalSections G := by
  rw [smoothLifting_iff G (translateField a D.val)]
  have hD := (smoothLifting_iff G D.val).mp D.property
  change RegularColumns G (G.coeff (translateField a D.val)) ↔
    RegularColumns G (verticalCoeff G a)
  constructor
  · intro h
    apply regular_congr G (regular_sub G h hD)
    intro i x hi b
    change verticalCoeff G a i x b =
      G.coeff (translateField a D.val) i x b - G.coeff D.val i x b
    rw [translate_coeff G a D.val i x hi b]
    abel
  · intro h
    apply regular_congr G (regular_add G hD h)
    intro i x hi b
    exact translate_coeff G a D.val i x hi b

private def addForm (A : ↥(pushforwardForms G)) (D : Operators G) : Operators G :=
  ⟨translateField ((overFibers n m f).symm A.val) D.val,
    (translate_iff G D ((overFibers n m f).symm A.val)).mpr A.property⟩

private def differenceForm (D E : Operators G) : ↥(pushforwardForms G) :=
  ⟨overFibers n m f (subtractFields D.val E.val), by
    change subtractFields D.val E.val ∈ verticalSections G
    apply (translate_iff G E _).mp
    rw [translate_subtract]
    exact D.property⟩

def operatorTorsor (hne : Nonempty (Operators G)) :
    AddTorsor ↥(pushforwardForms G) (Operators G) where
  nonempty := hne
  vadd := addForm G
  vsub := differenceForm G
  zero_vadd := by
    intro D
    apply Subtype.ext
    exact zero_translate D.val
  add_vadd := by
    intro A B D
    apply Subtype.ext
    exact add_translate ((overFibers n m f).symm A.val)
      ((overFibers n m f).symm B.val) D.val
  vsub_vadd' := by
    intro D E
    apply Subtype.ext
    exact translate_subtract D.val E.val
  vadd_vsub' := by
    intro A D
    apply Subtype.ext
    change overFibers n m f (subtractFields
      (translateField ((overFibers n m f).symm A.val) D.val) D.val) = A.val
    rw [subtract_translate, LinearEquiv.apply_symm_apply]

end Liftable

open Liftable

variable {X : Type u} {S : Type v} [TopologicalSpace X] [TopologicalSpace S]
  [ChartedSpace (TVec n m) X] [ChartedSpace (BVec n) S]
  [IsManifold 𝓘(ℝ,TVec n m) ∞ X] [IsManifold 𝓘(ℂ,BVec n) ∞ S]
  {f : X → S} (G : Atlas n m f) [T2Space X] [SecondCountableTopology X]

/-- Lemma 2.12. Whenever nonempty, the liftable Dolbeault operators
form an affine space over the complex vector space of direct-image
(0,1)-forms. The action is addition of the vertical quotient class,
and its coordinate coefficients are the sums of the two columns. -/
theorem liftableDolbeaultTorsor (hne : Nonempty (Operators G)) :
    ∃ τ : AddTorsor ↥(pushforwardForms G) (Operators G),
      letI : AddTorsor ↥(pushforwardForms G) (Operators G) := τ
      (∀ (A : ↥(pushforwardForms G)) (D : Operators G) (x : X) (b : AntiBase n),
        ((A +ᵥ D).val x).val b = (D.val x).val b +
          (Vbar n m).mkQ ((0,A.val (f x) ⟨x,rfl⟩ b),0)) ∧
      (∀ (A : ↥(pushforwardForms G)) (D : Operators G) (i x : X),
        x ∈ (G.t i).source → ∀ b : BVec n,
          G.coeff (A +ᵥ D).val i x b = G.coeff D.val i x b +
            verticalCoeff G ((overFibers n m f).symm A.val) i x b) ∧
      (∀ (D : Operators G) (a : X → AntiForm n m),
        (G.SmoothD (translateField a D.val) ∧ Lifting G (translateField a D.val)) ↔
          overFibers n m f a ∈ pushforwardForms G) ∧
      (∀ A : FiberFamily n m f, A ∈ pushforwardForms G ↔
        SmoothInCharts G (verticalCoeff G ((overFibers n m f).symm A)) ∧
        ∀ s, HolomorphicOnFiber G s (A s)) := by
  refine ⟨operatorTorsor G hne, ?_⟩
  refine ⟨?_,?_,?_,?_⟩
  · intro A D x b
    exact shiftAt_apply (A.val (f x) ⟨x,rfl⟩) (D.val x) b
  · intro A D i x hi b
    exact translate_coeff G ((overFibers n m f).symm A.val) D.val i x hi b
  · intro D a
    change _ ↔ (overFibers n m f).symm (overFibers n m f a) ∈ verticalSections G
    rw [LinearEquiv.symm_apply_apply]
    exact translate_iff G D a
  · exact pushforward_iff G

end ComplexFiberBundle.Geometry.DolbeaultOperators

end