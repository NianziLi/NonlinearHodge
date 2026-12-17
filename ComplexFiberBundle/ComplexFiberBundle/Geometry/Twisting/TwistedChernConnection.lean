import ComplexFiberBundle.Geometry.Twisting.TwistedLiftExistence

/-!
Li–Sheng, arXiv:2602.13838v3, §6.1, Lemma 6.10
(lem:twisted_Chern_conn).

The local construction is the one from Proposition 6.9. The extra
real bundle determines conjugation on vertical quotient classes.
Its directness is imposed on fields along an entire fiber. The two
quotient components then determine a unique real splitting on each
overlap, so the local construction descends without averaging.
-/

namespace ComplexFiberBundle.Geometry.Twisting.TwistedLifts

noncomputable section

open Filter TopologicalSpace
open scoped Manifold ContDiff Topology BigOperators
open NzLean.DifferentialGeometry.Bundle214
open NzLean.ComplexGeometry.Definition21
open LiftConstruction

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000

namespace ChernGluing

universe u v w z uI uJ

variable {B F : Type u} {X : Type v} {S : Type w} {Y : Type z}
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
  [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × F) X] [IsManifold 𝓘(ℝ, B × F) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace F Y] [IsManifold 𝓘(ℝ, F) ∞ Y]
  (P : ComplexFiberBundleOver B F X S Y)

abbrev Slice (s : S) := {x : X // P.f x = s}

abbrev Along (s : S) := Slice P s → B × F

def onFiber (s : S) (Z : X → B × F) : Along P s := fun x => Z x.val

/-- A finite-rank real bundle given by its realized subspaces of fields,
local linear frames and smooth changes of frame. Multiplication by I
on vertical fields is the given relative complex structure J.
The last condition expresses the trivial intersection with Jk. -/
structure RealForm where
  space : (s : S) → Submodule ℝ (Along P s)
  vertical : ∀ (s : S) (u : Along P s), u ∈ space s → ∀ x : Slice P s,
    baseDifferential P x.val (u x) = 0
  rank : S → ℕ
  patch : S → Set S
  opened : ∀ r, IsOpen (patch r)
  mem : ∀ r, r ∈ patch r
  frame : ∀ r s, s ∈ patch r → (Fin (rank r) → ℝ) ≃ₗ[ℝ] ↥(space s)
  transition : ∀ (r t : S) (v : Fin (rank r) → ℝ),
    ∃ c : S → Fin (rank t) → ℝ,
      ∀ (s : S) (hr : s ∈ patch r) (ht : s ∈ patch t),
        frame r s hr v = frame t s ht (c s) ∧
        ∀ j, ContMDiffAt 𝓘(ℝ, B) 𝓘(ℝ, ℝ) ∞ (fun y => c y j) s
  direct : ∀ (s : S) (u v : Along P s), u ∈ space s → v ∈ space s →
    (∀ x : Slice P s, ∃ a : Fiber P x.val,
      u x = inc P x.val a ∧ v x = inc P x.val (P.J x.val a)) →
    u = 0 ∧ v = 0

/-- Ordinary smooth local sections in the frames of the realized bundle.
The coordinate functions are unrestricted outside the relevant overlap. -/
def SmoothSection (k : RealForm P) (O : Set S) (Z : X → B × F) : Prop :=
  ∀ r : S, ∃ c : S → Fin (k.rank r) → ℝ,
    ∀ (s : S), s ∈ O → ∀ h : s ∈ k.patch r,
      (k.frame r s h (c s)).val = onFiber P s Z ∧
      ∀ j, ContMDiffAt 𝓘(ℝ, B) 𝓘(ℝ, ℝ) ∞ (fun y => c y j) s

/-- Smooth realization in the real holomorphic Killing fields. The
imported condition includes regularity of the total-space field and
the infinitesimal equations for the actual vertical J and metric. -/
def KillingRealization (g : VerticalMetric P) (k : RealForm P) : Prop :=
  ∀ O : Set S, IsOpen O → ∀ Z : X → B × F, SmoothSection P k O Z →
    ∀ a : X, P.f a ∈ O → HolomorphicKillingAt P g a Z

private theorem section_mem {k : RealForm P} {O : Set S} {Z : X → B × F}
    (h : SmoothSection P k O Z) (s : S) (hs : s ∈ O) :
    onFiber P s Z ∈ k.space s := by
  obtain ⟨c, hc⟩ := h s
  rw [← (hc s hs (k.mem s)).1]
  exact (k.frame s s (k.mem s) (c s)).property

/-- Quotient classes of pairs of real representatives. -/
def pairMap (R T : Family B F X) : BarMaps P := fun x =>
  { toFun := fun b => barClass P x (R x b) (T x (Complex.I • b))
    map_zero' := by simp only [smul_zero, map_zero, barClass_zero]
    map_add' := by
      intro b c
      simp only [smul_add, map_add, class_add] }

/-- The parameter b represents b+iIb in the imported convention. -/
def part01 (R : Family B F X) : BarMaps P := pairMap P R R

/-- The conjugate base vector is b-iIb. -/
def part10 (R : Family B F X) : BarMaps P := pairMap P R (-R)

/-- The graph of φ at the conjugate pair of base directions. In the
quotient by T01 the pair (u,v) represents u+iv. Conjugation in the
complexification of k sends this class to the pair (u,-v). Both
representatives are fields in the same real space over s. -/
def PhiAt (k : RealForm P) (s : S) (b : B) (D E : BarMaps P) : Prop :=
  ∃ u v : Along P s, u ∈ k.space s ∧ v ∈ k.space s ∧
    ∀ x : Slice P s,
      barClass P x.val (u x) (v x) = D x.val b ∧
      barClass P x.val (u x) (-(v x)) = E x.val b

/-- The prescribed Dolbeault component and the formula ∂ = ∂ₐ + φBₐ
on the fiber over s, where R is the product splitting. -/
def ChartFormula (H : Dolbeault P) (k : RealForm P)
    (R L : Family B F X) (s : S) : Prop :=
  (∀ x : Slice P s, ∀ b : B, part01 P L x.val b = H.op x.val b) ∧
  ∀ b : B, PhiAt P k s b (H.op - part01 P R) (part10 P L - part10 P R)

/-- A symplectic atlas as in Proposition 6.9 with its Dolbeault
differences written in smooth sections of the complexification of k.
The factors of one half are those of NormalizedCoefficients. -/
structure Atlas (H : Dolbeault P) (g : VerticalMetric P) (theta : Forms P)
    (k : RealForm P) (ι : Type uI) where
  omega : Y → ModelForm F
  model_smooth : ∀ y, ContDiffAt ℝ ∞ (modelCoefficients omega y) (center F y)
  domain : ι → Set S
  cover : ∀ s : S, ∃ i : ι, s ∈ domain i
  product : ∀ i, SymplecticProduct P g omega (domain i)
  lifting : ∀ (i : ι) (a : X), P.f a ∈ domain i → ∀ b : B,
    LiftOnGerms P a
      (sample P.f ((product i).horizontal + displacement P theta) a ((2 : ℝ)⁻¹ • b))
      (sample P.f ((product i).horizontal + displacement P theta) a
        (Complex.I • ((2 : ℝ)⁻¹ • b)))
  coords : ∀ i, CoordinateFrame B (domain i)
  realField : ∀ i, Fin (coords i).n → X → B × F
  imagField : ∀ i, Fin (coords i).n → X → B × F
  real_smooth : ∀ i j, SmoothSection P k (domain i) (realField i j)
  imag_smooth : ∀ i j, SmoothSection P k (domain i) (imagField i j)
  expansion : ∀ (i : ι) (x : X), P.f x ∈ domain i → ∀ b : B,
    part01 P (product i).horizontal x ((2 : ℝ)⁻¹ • b) +
      barClass P x
        (∑ j, ((coordinateD (coords i) j (P.f x) b).re • realField i j x +
          (coordinateD (coords i) j (P.f x) b).im • imagField i j x))
        (∑ j, ((coordinateD (coords i) j (P.f x) b).re • imagField i j x -
          (coordinateD (coords i) j (P.f x) b).im • realField i j x)) =
      H.op x ((2 : ℝ)⁻¹ • b)

section

variable {H : Dolbeault P} {g : VerticalMetric P} {theta : Forms P}
  {k : RealForm P} {ι : Type uI} {κ : Type uJ}

/-- Taking both arguments equal gives internal compatibility. Taking
two atlases gives the cross-chart condition for equivalence. -/
def Compatible (A : Atlas P H g theta k ι) (A' : Atlas P H g theta k κ) : Prop :=
  ∀ (i : ι) (j : κ) (s : S), s ∈ A.domain i → s ∈ A'.domain j → ∀ b : B,
    PhiAt P k s b
      (part01 P (A.product i).horizontal - part01 P (A'.product j).horizontal)
      (part10 P (A.product i).horizontal - part10 P (A'.product j).horizontal)

def Glues (A : Atlas P H g theta k ι) (L : Family B F X) : Prop :=
  ∀ (i : ι) (s : S), s ∈ A.domain i →
    ChartFormula P H k (A.product i).horizontal L s

/-- Directness on the whole fiber makes conjugation single-valued.
Equality of quotient classes says that the difference of the pairs
is a section of the graph of J. -/
theorem phi_unique {s : S} {b : B} {D E E' : BarMaps P}
    (h : PhiAt P k s b D E) (h' : PhiAt P k s b D E') :
    ∀ x : Slice P s, E x.val b = E' x.val b := by
  obtain ⟨u, v, hu, hv, e⟩ := h
  obtain ⟨u', v', hu', hv', e'⟩ := h'
  have rel (x : Slice P s) : ∃ a : Fiber P x.val,
      (u - u') x = inc P x.val a ∧ (v - v') x = inc P x.val (P.J x.val a) := by
    exact (barClass_eq P x.val (u x) (v x) (u' x) (v' x)).mp
      ((e x).1.trans (e' x).1.symm)
  obtain ⟨hu0, hv0⟩ := k.direct s (u - u') (v - v')
    ((k.space s).sub_mem hu hu') ((k.space s).sub_mem hv hv') rel
  have eu : u = u' := sub_eq_zero.mp hu0
  have ev : v = v' := sub_eq_zero.mp hv0
  intro x
  rw [← (e x).2, ← (e' x).2, eu, ev]

private theorem negPair (p q : B × F) : -(p + q) = -p + -q := by abel

private theorem phi_add {s : S} {b : B} {D E D' E' : BarMaps P}
    (h : PhiAt P k s b D E) (h' : PhiAt P k s b D' E') :
    PhiAt P k s b (D + D') (E + E') := by
  obtain ⟨u, v, hu, hv, e⟩ := h
  obtain ⟨u', v', hu', hv', e'⟩ := h'
  refine ⟨u + u', v + v', (k.space s).add_mem hu hu',
    (k.space s).add_mem hv hv', ?_⟩
  intro x
  constructor
  · change barClass P x.val (u x + u' x) (v x + v' x) = D x.val b + D' x.val b
    rw [class_add, (e x).1, (e' x).1]
  · change barClass P x.val (u x + u' x) (-(v x + v' x)) = E x.val b + E' x.val b
    rw [negPair, class_add, (e x).2, (e' x).2]

private theorem part01_add (R D : Family B F X) (x : X) (b : B) :
    part01 P (R + D) x b = part01 P R x b + part01 P D x b :=
  class_add P x (R x b) (R x (Complex.I • b)) (D x b) (D x (Complex.I • b))

private theorem part10_add (R D : Family B F X) (x : X) (b : B) :
    part10 P (R + D) x b = part10 P R x b + part10 P D x b := by
  change barClass P x (R x b + D x b) (-(R x (Complex.I • b) + D x (Complex.I • b))) =
    barClass P x (R x b) (-(R x (Complex.I • b))) +
    barClass P x (D x b) (-(D x (Complex.I • b)))
  rw [negPair, class_add]

/-- The two signs recover the real splitting, even though each class
separately is taken modulo the vertical antiholomorphic tangent. -/
private theorem paired_injective (x : X) (p q r t : B × F)
    (h : barClass P x p q = barClass P x r t)
    (h' : barClass P x p (-q) = barClass P x r (-t)) : p = r := by
  have e : barClass P x (p + p) 0 = barClass P x (r + r) 0 := by
    calc
      barClass P x (p + p) 0 = barClass P x p q + barClass P x p (-q) := by
        rw [← class_add, add_neg_cancel]
      _ = barClass P x r t + barClass P x r (-t) := by rw [h, h']
      _ = barClass P x (r + r) 0 := by rw [← class_add, add_neg_cancel]
  obtain ⟨a, ha, hj⟩ := (barClass_eq P x (p + p) 0 (r + r) 0).mp e
  rw [sub_zero] at hj
  have hja : P.J x a = 0 := by
    apply Subtype.ext
    exact hj.symm
  have sq := P.square x a
  rw [hja, map_zero] at sq
  have ha0 : a = 0 := neg_eq_zero.mp sq.symm
  rw [ha0, map_zero] at ha
  have he : p + p = r + r := sub_eq_zero.mp ha
  have half (v : B × F) : (2 : ℝ)⁻¹ • (v + v) = v := by
    rw [smul_add, ← add_smul, show (2 : ℝ)⁻¹ + (2 : ℝ)⁻¹ = 1 by norm_num,
      one_smul]
  exact (half p).symm.trans
    ((congrArg (fun v : B × F => (2 : ℝ)⁻¹ • v) he).trans (half r))

private theorem transfer {s : S} {R T L : Family B F X}
    (h : ChartFormula P H k R L s)
    (cross : ∀ b : B, PhiAt P k s b (part01 P R - part01 P T)
      (part10 P R - part10 P T)) : ChartFormula P H k T L s := by
  refine ⟨h.1, ?_⟩
  intro b
  simpa only [sub_add_sub_cancel] using phi_add P (h.2 b) (cross b)

private theorem formula_eq {s : S} {R L M : Family B F X}
    (h : ChartFormula P H k R L s) (h' : ChartFormula P H k R M s)
    (x : Slice P s) : L x.val = M x.val := by
  apply LinearMap.ext
  intro b
  have e := phi_unique P (h.2 b) (h'.2 b) x
  change part10 P L x.val b - part10 P R x.val b =
    part10 P M x.val b - part10 P R x.val b at e
  have ep : part10 P L x.val b = part10 P M x.val b := by
    simpa only [sub_add_cancel] using
      congrArg (fun z => z + part10 P R x.val b) e
  exact paired_injective P x.val (L x.val b) (L x.val (Complex.I • b))
    (M x.val b) (M x.val (Complex.I • b))
    ((h.1 x b).trans (h'.1 x b).symm) ep

private theorem formula_congr {s : S} {R L M : Family B F X}
    (h : ChartFormula P H k R L s) (e : ∀ x : Slice P s, L x.val = M x.val) :
    ChartFormula P H k R M s := by
  constructor
  · intro x b
    change barClass P x.val (M x.val b) (M x.val (Complex.I • b)) = H.op x.val b
    rw [← e x]
    exact h.1 x b
  · intro b
    obtain ⟨u, v, hu, hv, he⟩ := h.2 b
    refine ⟨u, v, hu, hv, ?_⟩
    intro x
    refine ⟨(he x).1, ?_⟩
    change barClass P x.val (u x) (-(v x)) =
      barClass P x.val (M x.val b) (-(M x.val (Complex.I • b))) - part10 P R x.val b
    rw [← e x]
    exact (he x).2

theorem glues_unique {A : Atlas P H g theta k ι} {L M : Family B F X}
    (h : Glues P A L) (h' : Glues P A M) : L = M := by
  funext x
  obtain ⟨i, hi⟩ := A.cover (P.f x)
  exact formula_eq P (h i (P.f x) hi) (h' i (P.f x) hi) ⟨x, rfl⟩

theorem glues_of_compatible {A : Atlas P H g theta k ι}
    {A' : Atlas P H g theta k κ} {L : Family B F X}
    (h : Glues P A L) (cross : Compatible P A A') : Glues P A' L := by
  intro j s hj
  obtain ⟨i, hi⟩ := A.cover s
  exact transfer P (h i s hi) (cross i j s hi hj)

private def normalized (hk : KillingRealization P g k)
    (A : Atlas P H g theta k ι) (i : ι) :
    NormalizedCoefficients P H g (A.domain i) (A.product i).horizontal where
  coords := A.coords i
  realField := A.realField i
  imagField := A.imagField i
  real_aut := fun j => hk (A.domain i) (A.product i).opened
    (A.realField i j) (A.real_smooth i j)
  imag_aut := fun j => hk (A.domain i) (A.product i).opened
    (A.imagField i j) (A.imag_smooth i j)
  expansion := A.expansion i

/-- These chart data supply exactly the atlas hypothesis of Proposition 6.9. -/
theorem atlas_hypothesis (hk : KillingRealization P g k)
    (A : Atlas P H g theta k ι) : HasTwistedSymplecticAtlas P H g theta := by
  refine ⟨A.omega, A.model_smooth, ?_⟩
  intro s
  obtain ⟨i, hi⟩ := A.cover s
  exact ⟨A.domain i, hi, A.product i, ⟨normalized P hk A i⟩, A.lifting i⟩

private def writing (G : Kahler P H g) (hk : KillingRealization P g k)
    (A : Atlas P H g theta k ι) (i : ι) :
    CoefficientWriting P H g (A.domain i) (A.product i).horizontal :=
  writingOfNormalized P H g (fun a v w => G.symmetric a v w)
    (fun a v w => G.skewJ a v w) (A.product i).opened (normalized P hk A i)

private def chartLift (G : Kahler P H g) (hk : KillingRealization P g k)
    (A : Atlas P H g theta k ι) (i : ι) : Family B F X :=
  (A.product i).horizontal + correction P (writing P G hk A i)

private theorem chart_good (G : Kahler P H g) (hk : KillingRealization P g k)
    (htheta : FamilySmooth P.f (displacement P theta))
    (A : Atlas P H g theta k ι) (i : ι) (a : X) (ha : P.f a ∈ A.domain i) :
    GoodAt P H g a 1 (chartLift P G hk A i)
      (chartLift P G hk A i + displacement P theta) := by
  have hl (x : X) (hx : P.f x ∈ A.domain i) :=
    (projected_lifting_iff P x ((A.product i).horizontal + displacement P theta)).mp
      (A.lifting i x hx)
  exact corrected_product P H g (fun x v w => G.symmetric x v w)
    (fun x v w => G.skewJ x v w) A.model_smooth (A.product i)
    (writing P G hk A i) theta htheta hl a ha

/-- The real correction evaluated in any base direction is in k_s.
The scalar coefficients are constant along the fiber, which permits
taking the sum in the real submodule of fields. -/
private theorem correction_mem {O : Set S} {R : Family B F X}
    (W : CoefficientWriting P H g O R) (s : S) (b : B)
    (hr : ∀ j, onFiber P s (W.realPart j) ∈ k.space s)
    (hi : ∀ j, onFiber P s (W.imagPart j) ∈ k.space s) :
    onFiber P s (fun x => correction P W x b) ∈ k.space s := by
  have he : onFiber P s (fun x => correction P W x b) =
      ∑ j : Fin W.coords.n,
        ((W.coords.covector j s b).re • onFiber P s (W.realPart j) +
         (W.coords.covector j s b).im • onFiber P s (W.imagPart j)) := by
    funext x
    rw [Finset.sum_apply]
    change correction P W x.val b = ∑ j : Fin W.coords.n,
      ((W.coords.covector j s b).re • W.realPart j x.val +
       (W.coords.covector j s b).im • W.imagPart j x.val)
    unfold correction
    rw [LinearMap.sum_apply]
    change (∑ j : Fin W.coords.n,
      ((W.coords.covector j (P.f x.val) b).re • W.realPart j x.val +
       (W.coords.covector j (P.f x.val) b).im • W.imagPart j x.val)) = _
    rw [x.property]
  rw [he]
  refine (k.space s).sum_mem ?_
  intro j _
  exact (k.space s).add_mem ((k.space s).smul_mem _ (hr j))
    ((k.space s).smul_mem _ (hi j))

/-- For the real correction D the pair (D b,D(Ib)) represents Bₐ.
Changing the sign of its second entry is precisely φBₐ. -/
private theorem local_formula (G : Kahler P H g) (hk : KillingRealization P g k)
    (htheta : FamilySmooth P.f (displacement P theta))
    (A : Atlas P H g theta k ι) (i : ι) (s : S) (hs : s ∈ A.domain i) :
    ChartFormula P H k (A.product i).horizontal (chartLift P G hk A i) s := by
  let R := (A.product i).horizontal
  let W := writing P G hk A i
  let D := correction P W
  have hd (b : B) : onFiber P s (fun x => D x b) ∈ k.space s := by
    refine correction_mem P (k := k) W s b ?_ ?_
    · intro j
      have h := section_mem P (A.real_smooth i j) s hs
      exact (k.space s).add_mem h h
    · intro j
      have h := section_mem P (A.imag_smooth i j) s hs
      exact (k.space s).add_mem h h
  have hb (x : Slice P s) (b : B) : part01 P (R + D) x.val b = H.op x.val b := by
    have hx : P.f x.val ∈ A.domain i := by
      rw [x.property]
      exact hs
    have h := (chart_good P G hk htheta A i x.val hx).bar b
    rw [one_smul] at h
    exact h
  refine ⟨hb, ?_⟩
  intro b
  refine ⟨onFiber P s (fun x => D x b),
    onFiber P s (fun x => D x (Complex.I • b)), hd b, hd (Complex.I • b), ?_⟩
  intro x
  constructor
  · change part01 P D x.val b = H.op x.val b - part01 P R x.val b
    apply eq_sub_iff_add_eq.mpr
    rw [add_comm, ← part01_add]
    exact hb x b
  · change part10 P D x.val b = part10 P (R + D) x.val b - part10 P R x.val b
    apply eq_sub_iff_add_eq.mpr
    rw [add_comm, ← part10_add]

/-- Select one chart per base point. Compatibility transfers its
formula to every chart containing that point. -/
theorem existsUnique_gluing (G : Kahler P H g) (hk : KillingRealization P g k)
    (htheta : FamilySmooth P.f (displacement P theta))
    (A : Atlas P H g theta k ι) (hc : Compatible P A A) :
    ∃! L : Family B F X, Glues P A L := by
  let j (s : S) : ι := Classical.choose (A.cover s)
  have hj (s : S) : s ∈ A.domain (j s) := Classical.choose_spec (A.cover s)
  let L : Family B F X := fun x => chartLift P G hk A (j (P.f x)) x
  have hL : Glues P A L := by
    intro i s hs
    have hm : ChartFormula P H k (A.product (j s)).horizontal L s := by
      refine formula_congr P (local_formula P G hk htheta A (j s) s (hj s)) ?_
      intro x
      change chartLift P G hk A (j s) x.val =
        chartLift P G hk A (j (P.f x.val)) x.val
      rw [x.property]
    exact transfer P hm (hc (j s) i s (hj s) hs)
  exact ⟨L, hL, fun M hM => glues_unique P hM hL⟩

/-- The θ-twisted Chern connection of the compatible atlas, represented
by its real horizontal splitting. -/
def twistedChernConnection (G : Kahler P H g) (hk : KillingRealization P g k)
    (htheta : FamilySmooth P.f (displacement P theta))
    (A : Atlas P H g theta k ι) (hc : Compatible P A A) : Family B F X :=
  Classical.choose ((existsUnique_gluing P G hk htheta A hc).exists)

theorem connection_glues (G : Kahler P H g) (hk : KillingRealization P g k)
    (htheta : FamilySmooth P.f (displacement P theta))
    (A : Atlas P H g theta k ι) (hc : Compatible P A A) :
    Glues P A (twistedChernConnection P G hk htheta A hc) :=
  Classical.choose_spec ((existsUnique_gluing P G hk htheta A hc).exists)

/-- Agreement on an open product domain identifies the germs of both
the splitting and its translation. This carries the metric and bracket
equations of the local construction to the glued splitting. -/
private theorem good_of_glues (G : Kahler P H g) (hk : KillingRealization P g k)
    (htheta : FamilySmooth P.f (displacement P theta))
    (A : Atlas P H g theta k ι) {L : Family B F X} (hL : Glues P A L) (a : X) :
    GoodAt P H g a 1 L (L + displacement P theta) := by
  obtain ⟨i, hi⟩ := A.cover (P.f a)
  have hp : ContinuousAt P.f a := (P.smooth a).continuousAt
  have ho : ∀ᶠ x in 𝓝 a, P.f x ∈ A.domain i :=
    hp.tendsto ((A.product i).opened.mem_nhds hi)
  have he : L =ᶠ[𝓝 a] chartLift P G hk A i := by
    filter_upwards [ho] with x hx
    exact formula_eq P (hL i (P.f x) hx)
      (local_formula P G hk htheta A i (P.f x) hx) ⟨x, rfl⟩
  refine good_congr P H g (chart_good P G hk htheta A i a hi) he ?_
  filter_upwards [he] with x hx
  change L x + displacement P theta x = chartLift P G hk A i x + displacement P theta x
  rw [hx]

end

/-- Lemma 6.10. The unique splitting with the conjugated local
coefficients is a symplectic solution for H and θ. Its translated
operator lifts on quotient representatives and local base sections.
Every equivalent atlas with the same real bundle gives this splitting. -/
theorem twistedChernConnection_spec (H : Dolbeault P) (g : VerticalMetric P)
    (hbar : DolbeaultCondition P H) (G : Kahler P H g)
    (theta : Forms P) (htheta : FamilySmooth P.f (displacement P theta))
    (k : RealForm P) (hk : KillingRealization P g k)
    {ι : Type uI} (A : Atlas P H g theta k ι) (hc : Compatible P A A) :
    let K := twistedChernConnection P G hk htheta A hc
    Glues P A K ∧
    (∀ L : Family B F X, Glues P A L → L = K) ∧
    K ∈ solutions P H g theta ∧
    (∀ a, LiftOnQuotient P a (K + displacement P theta) ∧
      LiftOnLocalSections P a (K + displacement P theta)) ∧
    ∀ (κ : Type uJ) (A' : Atlas P H g theta k κ) (hc' : Compatible P A' A'),
      Compatible P A A' →
      Glues P A' K ∧ K = twistedChernConnection P G hk htheta A' hc' := by
  let K := twistedChernConnection P G hk htheta A hc
  have hK : Glues P A K := connection_glues P G hk htheta A hc
  have good := good_of_glues P G hk htheta A hK
  have hb : FixedBar P H K := by
    intro a b
    have e := (good a).bar b
    rw [one_smul] at e
    exact e
  have sol : K ∈ solutions P H g theta := by
    refine ⟨hb, (fun a b => (good a).smooth b), ?_, ?_, ?_⟩
    · intro a b
      exact (H.projects a b _ _ (hb a b)).1
    · intro a b U W hu hw
      exact (good a).symplectic b U W hu hw
    · intro a b U hu
      exact (lift_test_iff P a _ _ U).mpr ((good a).lifting b U hu)
  refine ⟨hK, (fun L hL => glues_unique P hL hK), sol, ?_, ?_⟩
  · obtain ⟨_, _, _, _, ht⟩ := sol
    have hM : FamilySmooth P.f (K + displacement P theta) :=
      fun a b => (good a).translated b
    have hq := (liftCondition_iff_all_representatives P H hbar
      (K + displacement P theta) hM).mp ht
    intro a
    exact ⟨hq a, (localSections_iff_quotient P H hbar a
      (K + displacement P theta) (hM a)).mpr (hq a)⟩
  · intro κ A' hc' cross
    have h' := glues_of_compatible P hK cross
    exact ⟨h', glues_unique P h' (connection_glues P G hk htheta A' hc')⟩

end ChernGluing

end

end ComplexFiberBundle.Geometry.Twisting.TwistedLifts
