import ComplexFiberBundle.Geometry.AssociatedBundles.EffectiveConnectionRecognition

noncomputable section
open Filter NonlinearHodge NonlinearHodge.PaperGeometry
open NonlinearHodge.PaperGeometry.ComplexConnections (Conj toConj)
open NzLean.ComplexGeometry
open NzLean.ComplexGeometry.C219 (unbarVector)
open NzLean.Arithmetic.AssociatedTau
open NzLean.DifferentialGeometry.AssociatedActionOnOneForms
open NzLean.DifferentialGeometry.LiftEffectivePrincipalConnections (atlasOf EffectiveQuotient)
open scoped Manifold ContDiff Topology Classical
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000
namespace NzLean.DifferentialGeometry.AssociatedCharts231
universe u v w
attribute [local instance] realModel
attribute [local instance] modelTower
attribute [local instance] Submersion.underlyingRealManifold
variable {S G : ComplexManifold.{u}} [Group G.carrier]
  {E P : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace P] [ChartedSpace E P] (D : SmoothPrincipal S G E P)
variable {Y : ComplexManifold.{u}} [MulAction G.carrier Y.carrier]
variable {V W : Type u} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]

section RawTests

variable (Y : ComplexManifold.{u}) [MulAction G.carrier Y.carrier]

/-- Fiberwise holomorphy is tested in fixed holomorphic coordinates.
The smoothFields condition of Lemma 2.28 tests joint real smoothness,
using a fixed base coordinate vector in the chart at c. -/
def RawRegular (r : Entry S Y) : Prop :=
  (∀ i s b c,ContDiffAt ℂ ∞
    (fun z => fieldComponent Y c z (fun y => r i s y b)) (chartAt Y.model c c)) ∧
  (∀ i s,¬ active D i s → ∀ y b,r i s y b = 0) ∧
  (∀ i c s,active D i s → s ∈ (chartAt S.model c).source → ∀ b,
    ∃ w : S.model → H0 Y,w ∈ smoothFields Y (chartAt S.model c s) ∧
      ∀ z y,(w z).val y =
        r i ((chartAt S.model c).symm z) y (tangentChange S c ((chartAt S.model c).symm z) b)) ∧
  (∀ i s y b d,r i s y (b + d) = r i s y b + r i s y d) ∧
  ∀ i s y (t : ℝ) b,r i s y ((t : ℂ) • b) = (t : ℂ) • r i s y b

/-- Compare two coordinates of the same point of the associated fiber. -/
def Glued (r : Entry S Y)
    (δ : S.carrier → S.carrier → S.carrier → S.model → Y.carrier → Y.model) : Prop :=
  ∀ (i j s : S.carrier) (hi : active D i s) (hj : active D j s) (x : Fiber D Y s) b,
    r j s (inFrame D Y j s hj x) b =
      fiberD D Y i j s (inFrame D Y i s hi x) (r i s (inFrame D Y i s hi x) b) +
      δ i j s b (inFrame D Y i s hi x)

theorem glued_iff (r : Entry S Y)
    (δ : S.carrier → S.carrier → S.carrier → S.model → Y.carrier → Y.model) :
    Glued D Y r δ ↔ ∀ i j s,active D i s → active D j s → ∀ b y,
      r j s (gamma D Y i j s y) b = fiberD D Y i j s y (r i s y b) + δ i j s b y := by
  constructor
  · intro h i j s hi hj b y
    let x := (inFrame D Y i s hi).symm y
    have e := h i j s hi hj x b
    have ex : inFrame D Y i s hi x = y := (inFrame D Y i s hi).apply_symm_apply y
    rw [inFrame_change D Y i j s hi hj x,ex] at e
    exact e
  · intro h i j s hi hj x b
    rw [inFrame_change D Y i j s hi hj x]
    exact h i j s hi hj b (inFrame D Y i s hi x)

omit [MulAction G.carrier Y.carrier] in
theorem rawRegular_iff (r : Entry S Y) :
    RawRegular D Y r ↔ ∃ a : FormTable S (H0 Y),a ∈ localForms D (smoothFields Y) ∧ values a = r := by
  constructor
  · rintro ⟨hh,hz,hs,ha,hr⟩
    let a : FormTable S (H0 Y) := fun i s b =>
      ⟨fun y => r i s y b,(holomorphicField_iff Y _).mpr (hh i s b)⟩
    refine ⟨a,⟨?_,?_,?_,?_⟩,rfl⟩
    · intro i s hi b
      apply Subtype.ext
      funext y
      exact hz i s hi y b
    · intro i c s hi hc b
      obtain ⟨w,hw,ew⟩ := hs i c s hi hc b
      have he : sample S a i c b = w := by
        funext z
        apply Subtype.ext
        funext y
        exact (ew z y).symm
      change sample S a i c b ∈ smoothFields Y (chartAt S.model c s)
      rw [he]
      exact hw
    · intro i s b d
      apply Subtype.ext
      funext y
      exact ha i s y b d
    · intro i s t b
      apply Subtype.ext
      funext y
      exact hr i s y t b
  · rintro ⟨a,⟨hz,hs,ha,hr⟩,rfl⟩
    refine ⟨?_,?_,?_,?_,?_⟩
    · intro i s b
      exact (holomorphicField_iff Y _).mp (a i s b).property
    · intro i s hi y b
      exact congrArg (fun w : H0 Y => w.val y) (hz i s hi b)
    · intro i c s hi hc b
      exact ⟨sample S a i c b,hs i c s hi hc b,fun _ _ => rfl⟩
    · intro i s y b d
      exact congrArg (fun w : H0 Y => w.val y) (ha i s b d)
    · intro i s y t b
      exact congrArg (fun w : H0 Y => w.val y) (hr i s t b)

def shiftBlock (k : ℂ) (i j s : S.carrier) (b : S.model) (y : Y.carrier) : Y.model :=
  cut k (baseVariation D Y i j s b y) (baseVariation D Y i j s (Complex.I • b) y)

/-- The shift is the indicated complex component of the differential
of the associated change of coordinates. -/
def BlockTest (k : ℂ) (r : Entry S Y) : Prop :=
  RawRegular D Y r ∧
  (∀ i s y b,r i s y (Complex.I • b) = k • r i s y b) ∧
  Glued D Y r (shiftBlock D Y k)

theorem blockScalar (k : ℂ) (r : Entry S Y) (hr : BlockTest D Y k r)
    (i s : S.carrier) (y : Y.carrier) (b : S.model) (z : ℂ) :
    r i s y (z • b) = ((z.re : ℂ) + (z.im : ℂ) * k) • r i s y b := by
  obtain ⟨⟨_,_,_,ha,hs⟩,ht,_⟩ := hr
  calc
    r i s y (z • b) = r i s y (((z.re : ℂ) + (z.im : ℂ) * Complex.I) • b) := by
      rw [Complex.re_add_im]
    _ = _ := by
      rw [add_smul,mul_smul,ha,hs,hs,ht,add_smul,mul_smul]

/-- Full (1,0) graphs have the identity horizontal component. These are
the relative holomorphy test and the mixed relative holomorphy test
on the conjugate (0,1) graph, in the convention of Corollary 2.19. -/
def Admissible (c : FullLift S Y) : Prop :=
  BlockTest D Y Complex.I (firstEntry c) ∧ BlockTest D Y (-Complex.I) (secondEntry c)

abbrev RHLC := {c : FullLift S Y // Admissible D Y c}

/-- Independent lifting test on the induced operator. Its real diagonal
must be a smooth horizontal graph of holomorphic fields glued by the
real Jacobian. The operator is its complex extension followed by the
projection retaining the antiholomorphic base coordinate. -/
def LiftingCondition (q : FullOperator S Y) : Prop :=
  RawRegular D Y (diagonal q) ∧ Glued D Y (diagonal q) (baseVariation D Y) ∧
  ∀ i s y b d,q i s y (b,d) =
    ((2 : ℂ)⁻¹ • (diagonal q i s y b - Complex.I • diagonal q i s y (Complex.I • b)) +
      (2 : ℂ)⁻¹ • (diagonal q i s y (unbarVector d) +
        Complex.I • diagonal q i s y (Complex.I • unbarVector d)),d)

abbrev LC := {q : FullOperator S Y // LiftingCondition D Y q}

def BlockGluing (k : ℂ) (a : FormTable S (H0 Y)) : Prop :=
  ∀ i j s,active D i s → active D j s → ∀ b y,
    (a j s b).val (gamma D Y i j s y) =
      fiberD D Y i j s y ((a i s b).val y) +
        cut k (baseVariation D Y i j s b y) (baseVariation D Y i j s (Complex.I • b) y)

def RegularBlock (k : ℂ) (a : FormTable S (H0 Y)) : Prop :=
  a ∈ localForms D (smoothFields Y) ∧
  (∀ i s b,a i s (Complex.I • b) = k • a i s b) ∧ BlockGluing D Y k a

theorem block_iff (k : ℂ) (r : Entry S Y) :
    BlockTest D Y k r ↔ ∃ a : FormTable S (H0 Y),RegularBlock D Y k a ∧ values a = r := by
  constructor
  · rintro ⟨ha,ht,hg⟩
    obtain ⟨a,hs,he⟩ := (rawRegular_iff D Y r).mp ha
    rw [← he] at ht hg
    refine ⟨a,⟨hs,?_,?_⟩,he⟩
    · intro i s b
      apply Subtype.ext
      funext y
      exact ht i s y b
    · exact (glued_iff D Y _ _).mp hg
  · rintro ⟨a,⟨ha,ht,hg⟩,rfl⟩
    refine ⟨(rawRegular_iff D Y _).mpr ⟨a,ha,rfl⟩,?_,?_⟩
    · intro i s y b
      exact congrArg (fun w : H0 Y => w.val y) (ht i s b)
    · exact (glued_iff D Y _ _).mpr hg

theorem projectedGluing (a : FormTable S (H0 Y)) (ha : RealGluing D Y a)
    (k : ℂ) : BlockGluing D Y k (piece k a) := by
  intro i j s hi hj b y
  change cut k ((a j s b).val (gamma D Y i j s y))
      ((a j s (Complex.I • b)).val (gamma D Y i j s y)) =
    fiberD D Y i j s y (cut k ((a i s b).val y) ((a i s (Complex.I • b)).val y)) +
      cut k (baseVariation D Y i j s b y) (baseVariation D Y i j s (Complex.I • b) y)
  rw [ha i j s hi hj b y,ha i j s hi hj (Complex.I • b) y,cut_add]
  simp only [cut,map_smul,map_sub]

end RawTests

theorem partsGood (h : HolAction G Y) (a : Points (fieldSpace D h)) :
    RegularBlock D Y Complex.I (part10 a.val) ∧
    RegularBlock D Y (-Complex.I) (part01 a.val) := by
  obtain ⟨ha,hg⟩ := (field_iff D h a.val).mp a.property
  have hn : ∀ i s b,a.val i s (-b) = -a.val i s b := by
    obtain ⟨_,_,_,hr⟩ := ha
    intro i s b
    simpa only [Complex.ofReal_neg,Complex.ofReal_one,neg_one_smul] using hr i s (-1) b
  obtain ⟨hr,ht⟩ := polar_type a.val hn
  have hm := piece_mem D (smoothFields Y) a.val ha (-Complex.I)
  have em := projectedGluing D Y a.val hg (-Complex.I)
  rw [piece_minus] at hm em
  exact ⟨⟨piece_mem D (smoothFields Y) a.val ha Complex.I,hr,
    projectedGluing D Y a.val hg Complex.I⟩,⟨hm,ht,em⟩⟩

theorem joinGood (h : HolAction G Y) (r t : FormTable S (H0 Y))
    (hr : RegularBlock D Y Complex.I r) (ht : RegularBlock D Y (-Complex.I) t) :
    ((1 : ℂ),r + t) ∈ fieldSpace D h := by
  apply (field_iff D h (r + t)).mpr
  refine ⟨(localForms D (smoothFields Y)).add_mem hr.1 ht.1,?_⟩
  intro i j s hi hj b y
  change (r j s b).val (gamma D Y i j s y) + (t j s b).val (gamma D Y i j s y) =
    fiberD D Y i j s y ((r i s b).val y + (t i s b).val y) + baseVariation D Y i j s b y
  rw [hr.2.2 i j s hi hj b y,ht.2.2 i j s hi hj b y,add_add_add_comm,cut_sum,map_add]

def present (a : FormTable S (H0 Y) × FormTable S (H0 Y)) : FullLift S Y :=
  fun i s y b => ((a.1 i s b).val y,toConj ((a.2 i s b).val y))

def encodeLift (h : HolAction G Y) (a : Points (fieldSpace D h)) : RHLC D Y :=
  ⟨present (polar a.val),
   ⟨(block_iff D Y Complex.I _).mpr ⟨part10 a.val,(partsGood D h a).1,rfl⟩,
    (block_iff D Y (-Complex.I) _).mpr ⟨part01 a.val,(partsGood D h a).2,rfl⟩⟩⟩

theorem diagonal_present (a : FormTable S (H0 Y)) :
    diagonal (operatorOf (present (polar a))) = values a := by
  funext i s y b
  exact congrArg (fun w : FormTable S (H0 Y) => (w i s b).val y) (parts_sum a)

/-- The field description captures all full lifts satisfying both
product-chart tests. -/
theorem encode_bijective (h : HolAction G Y) : Function.Bijective (encodeLift D h) := by
  constructor
  · intro a b e
    apply Subtype.ext
    have ep : part10 a.val + part01 a.val = part10 b.val + part01 b.val := by
      funext i s v
      apply Subtype.ext
      funext y
      exact congrArg (fun c : RHLC D Y => (c.val i s y v).1 + unbarVector (c.val i s y v).2) e
    rw [parts_sum,parts_sum] at ep
    exact ep
  · intro c
    obtain ⟨r,hr,er⟩ := (block_iff D Y Complex.I _).mp c.property.1
    obtain ⟨t,ht,et⟩ := (block_iff D Y (-Complex.I) _).mp c.property.2
    refine ⟨⟨r + t,joinGood D h r t hr ht⟩,?_⟩
    apply Subtype.ext
    change present (polar (r + t)) = c.val
    rw [recover r t hr.2.1 ht.2.1]
    funext i s y b
    apply Prod.ext
    · exact congrArg (fun w : Entry S Y => w i s y b) er
    · exact congrArg (fun w : Entry S Y => toConj (w i s y b)) et

def splitFields (h : HolAction G Y) : Points (fieldSpace D h) ≃ RHLC D Y :=
  Equiv.ofBijective (encodeLift D h) (encode_bijective D h)

theorem operatorValid (h : HolAction G Y) (p : RHLC D Y) :
    LiftingCondition D Y (operatorOf p.val) := by
  obtain ⟨a,rfl⟩ := (splitFields D h).surjective p
  change LiftingCondition D Y (operatorOf (present (polar a.val)))
  unfold LiftingCondition
  rw [diagonal_present]
  obtain ⟨hs,hg⟩ := (field_iff D h _).mp a.property
  exact ⟨(rawRegular_iff D Y _).mpr ⟨a.val,hs,rfl⟩,
    (glued_iff D Y _ _).mpr hg,fun _ _ _ _ _ => rfl⟩

/-- The independently stated real-diagonal lifting criterion is
necessary and sufficient. The inverse restores the Wirtinger blocks. -/
theorem lifting_iff (h : HolAction G Y) (q : FullOperator S Y) :
    LiftingCondition D Y q ↔ ∃! p : RHLC D Y,operatorOf p.val = q := by
  constructor
  · rintro ⟨hs,hg,hq⟩
    obtain ⟨a,ha,he⟩ := (rawRegular_iff D Y _).mp hs
    rw [← he] at hg hq
    have ag : RealGluing D Y a := (glued_iff D Y _ _).mp hg
    let p : Points (fieldSpace D h) := ⟨a,(field_iff D h a).mpr ⟨ha,ag⟩⟩
    refine ⟨splitFields D h p,?_,?_⟩
    · funext i s y v
      exact (hq i s y v.1 v.2).symm
    · intro c hc
      obtain ⟨r,rfl⟩ := (splitFields D h).surjective c
      apply congrArg (splitFields D h)
      have hd := congrArg diagonal hc
      change diagonal (operatorOf (present (polar r.val))) = diagonal q at hd
      rw [diagonal_present,← he] at hd
      apply Subtype.ext
      funext i s b
      apply Subtype.ext
      funext y
      exact congrArg (fun w : Entry S Y => w i s y b) hd
  · rintro ⟨p,hp,_⟩
    rw [← hp]
    exact operatorValid D h p

def toOperator (h : HolAction G Y) (p : RHLC D Y) : LC D Y :=
  ⟨operatorOf p.val,operatorValid D h p⟩

def operatorEquiv (h : HolAction G Y) : RHLC D Y ≃ LC D Y :=
  Equiv.ofBijective (toOperator D h) (by
    constructor
    · intro p q he
      obtain ⟨r,_,hu⟩ := (lifting_iff D h _).mp (operatorValid D h q)
      have hp : operatorOf p.val = operatorOf q.val := congrArg Subtype.val he
      exact (hu p hp).trans (hu q rfl).symm
    · intro q
      obtain ⟨p,hp,_⟩ := (lifting_iff D h q.val).mp q.property
      exact ⟨p,Subtype.ext hp⟩)

/-- Translation in full graph coordinates adds the first entry and
the conjugate of the second entry of the vertical form. -/
theorem shift_apply (h : HolAction G Y) (p : RHLC D Y)
    (β : Directions (fieldSpace D h)) (i s : S.carrier) (y : Y.carrier) (b : S.model) :
    (shift (splitFields D h) p β).val i s y b =
      ((p.val i s y b).1 + (part10 β.val i s b).val y,
       toConj (unbarVector (p.val i s y b).2 + (part01 β.val i s b).val y)) := by
  obtain ⟨a,rfl⟩ := (splitFields D h).surjective p
  unfold shift
  rw [Equiv.symm_apply_apply]
  change present (polar (a.val + β.val)) i s y b = _
  rw [polar_add]
  rfl

theorem operatorShift (h : HolAction G Y) (p : RHLC D Y)
    (β : Directions (fieldSpace D h)) (i s : S.carrier) (y : Y.carrier)
    (b : S.model) (d : Conj S.model) :
    (operatorEquiv D h (shift (splitFields D h) p β)).val i s y (b,d) =
      (((operatorEquiv D h p).val i s y (b,d)).1 +
        ((part10 β.val i s b).val y + (part01 β.val i s (unbarVector d)).val y),d) := by
  change (((shift (splitFields D h) p β).val i s y b).1 +
    unbarVector ((shift (splitFields D h) p β).val i s y (unbarVector d)).2,d) =
    (((p.val i s y b).1 + unbarVector (p.val i s y (unbarVector d)).2) +
      ((part10 β.val i s b).val y + (part01 β.val i s (unbarVector d)).val y),d)
  rw [shift_apply,shift_apply]
  exact Prod.ext (add_add_add_comm _ _ _ _) rfl

/-! The affine maps, their fibers and the inverse. -/

def nullForms (h : HolAction G Y) : Submodule ℂ (Directions (principalSpace D)) where
  carrier := {a | ∀ i s b,a.val i s b ∈ (tau0 h).ker}
  zero_mem' := by
    intro i s b
    exact (tau0 h).ker.zero_mem
  add_mem' := by
    intro a c ha hc i s b
    exact (tau0 h).ker.add_mem (ha i s b) (hc i s b)
  smul_mem' := by
    intro z a ha i s b
    exact (tau0 h).ker.smul_mem z (ha i s b)

/-- These are the adjoint forms valued in the Lie algebra of the
subgroup acting trivially on Y, namely A¹(S,𝔫_P). -/
theorem nullForms_iff (hg : ComplexGroup G) (h : HolAction G Y)
    (a : Directions (principalSpace D)) :
    a ∈ nullForms D h ↔ ∀ i s b,KernelVelocity G Y (a.val i s b) := by
  constructor
  · intro ha i s b
    exact (kernelVelocity_iff hg h _).mp ((quotientZero h _).mpr (ha i s b))
  · intro ha i s b
    exact (quotientZero h _).mp ((kernelVelocity_iff hg h _).mpr (ha i s b))

def project (h : HolAction G Y) (A : Principal D) : EffectivePrincipal D h :=
  pushPoint (quotientOK D h) A

def induced10 (hg : ComplexGroup G) (h : HolAction G Y) (A : Principal D) : RHLC D Y :=
  splitFields D h (pushPoint (principalOK D hg h) A)

def effective10 (hg : ComplexGroup G) (h : HolAction G Y)
    (A : EffectivePrincipal D h) : RHLC D Y :=
  splitFields D h (pushPoint (effectiveOK D hg h) A)

def inverse10 (hg : ComplexGroup G) (h : HolAction G Y)
    (h0 : Function.Bijective (tauHat0 h)) (p : RHLC D Y) : EffectivePrincipal D h :=
  pushPoint (inverseOK D hg h h0) ((splitFields D h).symm p)

/-- At the identity section the derivative of the associated quotient
on the horizontal vector (b,-A(b),0) gives the real slope of the graph. -/
theorem horizontalReal (hg : ComplexGroup G) (h : HolAction G Y)
    (A : Principal D) (i s : S.carrier) (y : Y.carrier) (b : S.model) :
    ((induced10 D hg h A).val i s y b).1 + unbarVector ((induced10 D hg h A).val i s y b).2 =
      fderiv ℂ (actionAtOne G Y y) (unitCoord G) (-A.val i s b) := by
  rw [map_neg]
  exact (congrArg (fun a : FormTable S (H0 Y) => (a i s b).val y)
    (parts_sum (coeffMap (tau0 h) A.val))).trans (tau_sign h (A.val i s b) y)

theorem horizontalFormula (hg : ComplexGroup G) (h : HolAction G Y)
    (A : Principal D) (i s : S.carrier) (y : Y.carrier) (b : S.model) :
    (induced10 D hg h A).val i s y b =
      ((tau0 h (part10 A.val i s b)).val y,toConj ((tau0 h (part01 A.val i s b)).val y)) := by
  exact congrArg (fun a : FormTable S (H0 Y) × FormTable S (H0 Y) =>
    ((a.1 i s b).val y,toConj ((a.2 i s b).val y))) (polar_map (tau0 h) A.val)

theorem effectiveFormula (hg : ComplexGroup G) (h : HolAction G Y)
    (A : EffectivePrincipal D h) (i s : S.carrier) (y : Y.carrier) (b : S.model) :
    (effective10 D hg h A).val i s y b =
      ((tauHat0 h (part10 A.val i s b)).val y,
       toConj ((tauHat0 h (part01 A.val i s b)).val y)) := by
  exact congrArg (fun a : FormTable S (H0 Y) × FormTable S (H0 Y) =>
    ((a.1 i s b).val y,toConj ((a.2 i s b).val y))) (polar_map (tauHat0 h) A.val)

def readPair (c : FullLift S Y) (i s : S.carrier) (y : Y.carrier) (b : S.model) :
    Y.model × Y.model := (firstEntry c i s y b,secondEntry c i s y b)

/-- The affine variation formula, with the second coordinate read
before conjugation. -/
theorem variationFormula (hg : ComplexGroup G) (h : HolAction G Y)
    (A : Principal D) (α : Directions (principalSpace D))
    (i s : S.carrier) (y : Y.carrier) (b : S.model) :
    readPair (induced10 D hg h (translate A α)).val i s y b -
      readPair (induced10 D hg h A).val i s y b =
        ((tau0 h (part10 α.val i s b)).val y,(tau0 h (part01 α.val i s b)).val y) := by
  exact congrArg (fun a : FormTable S (H0 Y) × FormTable S (H0 Y) =>
    ((a.1 i s b).val y,(a.2 i s b).val y)) (polar_difference (tau0 h) A.val α.val)

theorem sameImage (hg : ComplexGroup G) (h : HolAction G Y) (A B : Principal D) :
    induced10 D hg h A = induced10 D hg h B ↔ difference A B ∈ nullForms D h := by
  unfold induced10
  rw [(splitFields D h).injective.eq_iff]
  constructor
  · intro he i s b
    change tau0 h (A.val i s b - B.val i s b) = 0
    rw [map_sub,sub_eq_zero]
    exact congrArg (fun a : Points (fieldSpace D h) => a.val i s b) he
  · intro hn
    apply Subtype.ext
    funext i s b
    have e : tau0 h (A.val i s b - B.val i s b) = 0 := hn i s b
    rw [map_sub,sub_eq_zero] at e
    exact e

theorem linearKernel (hg : ComplexGroup G) (h : HolAction G Y) :
    (pushDirection (principalOK D hg h)).ker = nullForms D h := by
  apply Submodule.ext
  intro a
  rw [LinearMap.mem_ker]
  constructor
  · intro he i s b
    change tau0 h (a.val i s b) = 0
    exact congrArg (fun c : Directions (fieldSpace D h) => c.val i s b) he
  · intro ha
    apply Subtype.ext
    funext i s b
    exact ha i s b

theorem effectiveInjective (hg : ComplexGroup G) (h : HolAction G Y) :
    Function.Injective (effective10 D hg h) := by
  intro A B he
  unfold effective10 at he
  have e := (splitFields D h).injective he
  apply Subtype.ext
  funext i s b
  apply tauHat0_injective h
  exact congrArg (fun a : Points (fieldSpace D h) => a.val i s b) e

theorem effectiveDirectionInjective (hg : ComplexGroup G) (h : HolAction G Y) :
    Function.Injective (pushDirection (effectiveOK D hg h)) := by
  intro a c he
  apply Subtype.ext
  funext i s b
  apply tauHat0_injective h
  exact congrArg (fun d : Directions (fieldSpace D h) => d.val i s b) he

theorem factors (hg : ComplexGroup G) (h : HolAction G Y) (A : Principal D) :
    effective10 D hg h (project D h A) = induced10 D hg h A := by
  unfold effective10 project induced10
  apply congrArg (splitFields D h)
  apply Subtype.ext
  exact factorCoefficients h A.val

theorem projectionFibers (hg : ComplexGroup G) (h : HolAction G Y) (A B : Principal D) :
    project D h A = project D h B ↔ difference A B ∈ nullForms D h := by
  rw [← (effectiveInjective D hg h).eq_iff,factors,factors,sameImage]

/-- The inverse is constructed on the entire target by the inverse
fiber action. The last identity verifies its affinity. -/
theorem effectiveIso (hg : ComplexGroup G) (h : HolAction G Y)
    (h0 : Function.Bijective (tauHat0 h)) :
    Function.Bijective (effective10 D hg h) ∧
    Function.Bijective (pushDirection (effectiveOK D hg h)) ∧
    Function.LeftInverse (inverse10 D hg h h0) (effective10 D hg h) ∧
    Function.RightInverse (inverse10 D hg h h0) (effective10 D hg h) ∧
    ∀ (p : RHLC D Y) (β : Directions (fieldSpace D h)),
      inverse10 D hg h h0 (shift (splitFields D h) p β) =
        translate (inverse10 D hg h h0 p) (pushDirection (inverseOK D hg h h0) β) := by
  have hl : Function.LeftInverse (inverse10 D hg h h0) (effective10 D hg h) := by
    intro A
    unfold inverse10 effective10
    rw [Equiv.symm_apply_apply]
    apply Subtype.ext
    funext i s b
    exact (LinearEquiv.ofBijective (tauHat0 h) h0).symm_apply_apply (A.val i s b)
  have hr : Function.RightInverse (inverse10 D hg h h0) (effective10 D hg h) := by
    intro p
    unfold effective10 inverse10
    apply (splitFields D h).symm.injective
    rw [Equiv.symm_apply_apply]
    apply Subtype.ext
    funext i s b
    exact invHat_spec h h0 (((splitFields D h).symm p).val i s b)
  refine ⟨⟨hl.injective,fun p => ⟨inverse10 D hg h h0 p,hr p⟩⟩,?_,hl,hr,?_⟩
  · constructor
    · exact effectiveDirectionInjective D hg h
    · intro d
      refine ⟨pushDirection (inverseOK D hg h h0) d,?_⟩
      apply Subtype.ext
      funext i s b
      exact invHat_spec h h0 (d.val i s b)
  · intro p β
    unfold inverse10 shift
    rw [Equiv.symm_apply_apply]
    exact pushTranslate (inverseOK D hg h h0) ((splitFields D h).symm p) β

/-- Lemma 2.31. The map on principal connections is the associated
horizontal lift. The homogeneous maps are linear on the smooth
one-form spaces. The kernel is identified by actual curves in the
subgroup acting trivially. The effective map is defined on every
quotient connection, and its inverse is affine whenever τ̂₀ is bijective.
The comparison with quotient presentations requires no additional
hypothesis on the original principal bundle. -/
theorem lemma231 (hg : ComplexGroup G) (h : HolAction G Y) :
    (∀ q : FullOperator S Y,LiftingCondition D Y q ↔
      ∃! p : RHLC D Y,operatorOf p.val = q) ∧
    (∀ p : RHLC D Y,LiftingCondition D Y (operatorOf p.val)) ∧
    (∀ ξ : G.model,quotientMap h ξ = 0 ↔ KernelVelocity G Y ξ) ∧
    (∀ α : Directions (principalSpace D),
      α ∈ nullForms D h ↔ ∀ i s b,KernelVelocity G Y (α.val i s b)) ∧
    (∀ (H : ComplexManifold.{u}) [Group H.carrier] (q : EffectiveQuotient G H Y),
      Function.Surjective (dpi q) ∧
      (∀ ξ η,dpi q ξ = dpi q η ↔ quotientMap h ξ = quotientMap h η) ∧
      ∃ e : EffectivePrincipal D h ≃ QuotientPrincipal D q,
        (∀ A i s b,(e A).val i s b = modelPoint h q (A.val i s b)) ∧
        ∀ (A : EffectivePrincipal D h) (α : Directions (effectiveSpace D h)) i s b,
          (e (translate A α)).val i s b = (e A).val i s b + modelPoint h q (α.val i s b)) ∧
    (∀ (A : Principal D) (i s : S.carrier) (y : Y.carrier) (b : S.model),
      (induced10 D hg h A).val i s y b =
        ((tau0 h (part10 A.val i s b)).val y,toConj ((tau0 h (part01 A.val i s b)).val y)) ∧
      ((induced10 D hg h A).val i s y b).1 + unbarVector ((induced10 D hg h A).val i s y b).2 =
        fderiv ℂ (actionAtOne G Y y) (unitCoord G) (-A.val i s b)) ∧
    (∀ (A : Principal D) (α : Directions (principalSpace D)),
      induced10 D hg h (translate A α) =
        shift (splitFields D h) (induced10 D hg h A) (pushDirection (principalOK D hg h) α) ∧
      ∀ (i s : S.carrier) (y : Y.carrier) (b : S.model),
        readPair (induced10 D hg h (translate A α)).val i s y b -
          readPair (induced10 D hg h A).val i s y b =
            ((tau0 h (part10 α.val i s b)).val y,(tau0 h (part01 α.val i s b)).val y)) ∧
    (∀ p q : RHLC D Y,∃! β : Directions (fieldSpace D h),shift (splitFields D h) p β = q) ∧
    (∀ (p : RHLC D Y) (β : Directions (fieldSpace D h)) i s y b d,
      (operatorEquiv D h (shift (splitFields D h) p β)).val i s y (b,d) =
        (((operatorEquiv D h p).val i s y (b,d)).1 +
          ((part10 β.val i s b).val y + (part01 β.val i s (unbarVector d)).val y),d)) ∧
    (∀ A B : Principal D,induced10 D hg h A = induced10 D hg h B ↔ difference A B ∈ nullForms D h) ∧
    (pushDirection (principalOK D hg h)).ker = nullForms D h ∧
    (∀ (A : Principal D) (α : Directions (principalSpace D)),
      project D h (translate A α) = translate (project D h A) (pushDirection (quotientOK D h) α)) ∧
    (∀ A B : Principal D,project D h A = project D h B ↔ difference A B ∈ nullForms D h) ∧
    (∀ A : Principal D,effective10 D hg h (project D h A) = induced10 D hg h A) ∧
    Function.Injective (effective10 D hg h) ∧
    Function.Injective (pushDirection (effectiveOK D hg h)) ∧
    (∀ (A : EffectivePrincipal D h) (i s : S.carrier) (y : Y.carrier) (b : S.model),
      (effective10 D hg h A).val i s y b =
        ((tauHat0 h (part10 A.val i s b)).val y,
         toConj ((tauHat0 h (part01 A.val i s b)).val y))) ∧
    (∀ (A : EffectivePrincipal D h) (α : Directions (effectiveSpace D h)),
      effective10 D hg h (translate A α) =
        shift (splitFields D h) (effective10 D hg h A) (pushDirection (effectiveOK D hg h) α)) ∧
    ∀ h0 : Function.Bijective (tauHat0 h),
      Function.Bijective (effective10 D hg h) ∧
      Function.Bijective (pushDirection (effectiveOK D hg h)) ∧
      Function.LeftInverse (inverse10 D hg h h0) (effective10 D hg h) ∧
      Function.RightInverse (inverse10 D hg h h0) (effective10 D hg h) ∧
      ∀ (p : RHLC D Y) (β : Directions (fieldSpace D h)),
        inverse10 D hg h h0 (shift (splitFields D h) p β) =
          translate (inverse10 D hg h h0 p) (pushDirection (inverseOK D hg h h0) β) := by
  refine ⟨lifting_iff D h,operatorValid D h,kernelVelocity_iff hg h,nullForms_iff D hg h,
    ?_,?_,?_,uniqueShift (splitFields D h),operatorShift D h,sameImage D hg h,
    linearKernel D hg h,?_,projectionFibers D hg h,factors D hg h,
    effectiveInjective D hg h,effectiveDirectionInjective D hg h,
    effectiveFormula D hg h,?_,effectiveIso D hg h⟩
  · intro H inst q
    exact ⟨(quotientDifferential hg h q).1,(quotientDifferential hg h q).2,
      quotientRecognition D hg h q⟩
  · intro A i s y b
    exact ⟨horizontalFormula D hg h A i s y b,horizontalReal D hg h A i s y b⟩
  · intro A α
    exact ⟨pushShift (principalOK D hg h) (splitFields D h) A α,variationFormula D hg h A α⟩
  · intro A α
    exact pushTranslate (quotientOK D h) A α
  · intro A α
    exact pushShift (effectiveOK D hg h) (splitFields D h) A α

end NzLean.DifferentialGeometry.AssociatedCharts231

end
