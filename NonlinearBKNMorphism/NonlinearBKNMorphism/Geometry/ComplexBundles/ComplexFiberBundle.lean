import NonlinearBKNMorphism.Geometry.HolomorphicConnections.InducedPureConnection
import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Topology.Sets.Opens

noncomputable section

open scoped Manifold ContDiff
open TopologicalSpace
open NzLean.DifferentialGeometry.Bundle214

namespace NzLean.ComplexGeometry.Definition21

/-
Li–Sheng, arXiv:2602.13838v3, §2, Definition 2.1, line 398.

The real vertical endomorphism description is the one immediately
preceding the definition. The differential, complexification, vertical
graphs and smooth bundle trivializations come from Lemma 2.14.
All three manifolds are Hausdorff and second countable. The smooth
trivializations allow the complex structures of the fibers to vary.

The scalar action and the positive imaginary eigenspace convention are
checked by vecCoordinateLaws and mem_T10_iff_eigenvalue. Integrability
is imposed by closure of this eigendistribution under Lie brackets.

The direct image is given by fStarT, its restriction maps, the
restriction laws and unique_gluing for arbitrary open covers.
-/

universe u v w z r

/-- The coordinate projections and multiplication by the imaginary unit
in the imported complexification. -/
lemma vecCoordinateLaws {E : Type u} [AddCommGroup E] [Module ℝ E]
    (a b : E) :
    vr (vec a b) = a ∧ vi (vec a b) = b ∧
    Complex.I • vec a b = vec (-b) a := by
  refine ⟨rfl, rfl, ?_⟩
  apply vec_ext
  · rw [vr_smul]
    simp <;> rfl
  · rw [vi_smul]
    simp <;> rfl

section VerticalCalculus

variable (B V : Type u)
  [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {X : Type v} [TopologicalSpace X] [ChartedSpace (B × V) X]
  {S : Type w} [TopologicalSpace S] [ChartedSpace B S]

/-- The real relative tangent space is the kernel of the differential of f. -/
abbrev verticalSpace (p : X → S) (x : X) :=
  (bundleD (B := B) (V := V) p x).ker

abbrev VerticalEnd (p : X → S) :=
  (x : X) → verticalSpace B V p x →ₗ[ℝ] verticalSpace B V p x

abbrev ComplexTangent (x : X) := CVec (RealT B V x)

lemma negativeSquare (p : X → S) (J : VerticalEnd B V p)
    (sq : ∀ (x : X) (a : verticalSpace B V p x), J x (J x a) = -a)
    (x : X) (a : verticalSpace B V p x) :
    (-(J x)) ((-(J x)) a) = -a := by
  change -(J x (-(J x a))) = -a
  rw [map_neg, neg_neg, sq x a]

/-- The graph (a,-Ja) represents (a-iJa)/2 in the imported convention. -/
abbrev eigen10 (p : X → S) (J : VerticalEnd B V p)
    (sq : ∀ (x : X) (a : verticalSpace B V p x), J x (J x a) = -a)
    (x : X) : Submodule ℂ (ComplexTangent B V x) :=
  antiVertical (bundleD (B := B) (V := V) p x) (-(J x))
    (negativeSquare B V p J sq x)

/-- The real differential of a complex-valued function, using the canonical
identification of the tangent space of the scalar field with ℂ. -/
def scalarD (g : X → ℂ) (x : X) : RealT B V x →ₗ[ℝ] ℂ :=
  (mfderiv 𝓘(ℝ, B × V) 𝓘(ℝ, ℂ) g x).toLinearMap

/-- Evaluation of a complexified tangent vector on a scalar function.
The factor 1/2 accounts for the normalization of CVec. -/
def tangentAction (x : X) (a : ComplexTangent B V x) (g : X → ℂ) : ℂ :=
  (scalarD B V g x (vr a) + Complex.I * scalarD B V g x (vi a)) / 2

def fieldAction (a : (y : X) → ComplexTangent B V y)
    (g : X → ℂ) (x : X) : ℂ :=
  tangentAction B V x (a x) g

/-- Membership of the Lie bracket in a prescribed tangent subspace, using
its defining action [a,b]g = a(bg) - b(ag) on smooth function germs. -/
def BracketIn (a b : (y : X) → ComplexTangent B V y)
    (x : X) (A : Submodule ℂ (ComplexTangent B V x)) : Prop :=
  ∃ t : A, ∀ g : X → ℂ,
    ContMDiffAt 𝓘(ℝ, B × V) 𝓘(ℝ, ℂ) ∞ g x →
      tangentAction B V x t.val g =
        fieldAction B V a (fieldAction B V b g) x -
        fieldAction B V b (fieldAction B V a g) x

/-- The differential of the chart centered at x. Applied to a tangent
vector at y, it gives the vector's coordinates in this tangent chart. -/
def chartD (x y : X) : RealT B V y →ₗ[ℝ] (B × V) :=
  (mfderiv 𝓘(ℝ, B × V) 𝓘(ℝ, B × V) (chartAt (B × V) x) y).toLinearMap

/-- Smoothness of a tangent section in the tangent trivialization induced
by the chart at x. Its base component is the identity map. -/
def SmoothTangentAt (a : (y : X) → RealT B V y) (x : X) : Prop :=
  ContMDiffAt 𝓘(ℝ, B × V) 𝓘(ℝ, B × V) ∞
    (fun y : X => chartD B V x y (a y)) x

def SmoothComplexAt (a : (y : X) → ComplexTangent B V y) (x : X) : Prop :=
  SmoothTangentAt B V (fun y : X => vr (a y)) x ∧
  SmoothTangentAt B V (fun y : X => vi (a y)) x

/-- Smoothness of a vertical bundle endomorphism is tested on all smooth
local vertical sections. Representatives may be extended arbitrarily
outside their neighborhoods of smoothness. -/
def SmoothVerticalEnd (p : X → S) (J : VerticalEnd B V p) : Prop :=
  ∀ (a : (y : X) → verticalSpace B V p y) (x : X),
    SmoothTangentAt B V (fun y : X => (a y).val) x →
    SmoothTangentAt B V (fun y : X => (J y (a y)).val) x

/-- Involutivity of a complex tangent distribution, tested on smooth germs. -/
def BracketClosed (A : (x : X) → Submodule ℂ (ComplexTangent B V x)) : Prop :=
  ∀ (a b : (y : X) → A y) (x : X),
    SmoothComplexAt B V (fun y : X => (a y).val) x →
    SmoothComplexAt B V (fun y : X => (b y).val) x →
    BracketIn B V (fun y : X => (a y).val) (fun y : X => (b y).val) x (A x)

end VerticalCalculus

/-- Definition 2.1. A smooth fiber bundle over a complex manifold with
an integrable complex structure on its real relative tangent bundle.
The smooth trivializations cover entire inverse images of base opens
and are smooth in both directions in product coordinates. The topology
assumptions express the usual manifold conventions for X, S and Y. -/
structure ComplexFiberBundleOver (B V : Type u) (X : Type v) (S : Type w) (Y : Type z)
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
    [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
    [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
    [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
    [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
    [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y] where
  f : X → S
  surjective : Function.Surjective f
  smooth : ContMDiff 𝓘(ℝ, B × V) 𝓘(ℝ, B) ∞ f
  locallyTrivial : ∀ s : S, ∃ (U : Set S) (e : OpenPartialHomeomorph X (S × Y)),
    s ∈ U ∧ SmoothTrivialization (B := B) (V := V) f U e
  J : VerticalEnd B V f
  square : ∀ (x : X) (a : verticalSpace B V f x), J x (J x a) = -a
  smooth_J : SmoothVerticalEnd B V f J
  integrable : BracketClosed B V (eigen10 B V f J square)

namespace ComplexFiberBundleOver

variable {B V : Type u} {X : Type v} {S : Type w} {Y : Type z}
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
  [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]
  (P : ComplexFiberBundleOver B V X S Y)

/-- The paper's relative holomorphic tangent space. -/
abbrev T10 (x : X) : Submodule ℂ (ComplexTangent B V x) :=
  eigen10 B V P.f P.J P.square x

/-- The conjugate relative tangent space. -/
abbrev T01 (x : X) : Submodule ℂ (ComplexTangent B V x) :=
  antiVertical (bundleD (B := B) (V := V) P.f x) (P.J x) (P.square x)

/-- The vertical graph used for T10 is exactly the positive imaginary
eigenspace of the complexification of the actual vertical operator J. -/
theorem mem_T10_iff_eigenvalue (x : X) (a b : verticalSpace B V P.f x) :
    vec a.val b.val ∈ P.T10 x ↔
      cMap (P.J x) (vec a b) = Complex.I • vec a b := by
  rw [(vecCoordinateLaws a b).2.2]
  change (∃ k : verticalSpace B V P.f x,
    vec a.val b.val = vec k.val ((-(P.J x)) k).val) ↔
    vec (P.J x a) (P.J x b) = vec (-b) a
  constructor
  · rintro ⟨k, hk⟩
    have ha : a = k := by
      apply Subtype.ext
      exact congrArg vr hk
    have hb : b = -(P.J x k) := by
      apply Subtype.ext
      exact congrArg vi hk
    rw [ha, hb, map_neg, P.square]
    simp only [neg_neg]
  · intro h
    have ha : P.J x a = -b := congrArg vr h
    refine ⟨a, ?_⟩
    change vec a.val b.val = vec a.val (-(P.J x a)).val
    rw [ha, neg_neg]

theorem conjugate_mem (x : X) (a : ComplexTangent B V x) :
    a ∈ P.T10 x ↔ barV a ∈ P.T01 x := by
  change (∃ b : verticalSpace B V P.f x,
    a = vec b.val ((-(P.J x)) b).val) ↔
    (∃ b : verticalSpace B V P.f x, barV a = vec b.val (P.J x b).val)
  constructor
  · rintro ⟨b, rfl⟩
    refine ⟨b, ?_⟩
    apply vec_ext
    · rfl
    · exact neg_neg ((P.J x b).val)
  · rintro ⟨b, hb⟩
    exact ⟨b, (barV_barV a).symm.trans (congrArg barV hb)⟩

theorem intersection_zero (x : X) (a : ComplexTangent B V x)
    (ha : a ∈ P.T10 x) (hb : a ∈ P.T01 x) : a = 0 :=
  vertical_disjoint (bundleD (B := B) (V := V) P.f x) (P.J x) (P.square x) a hb
    ((P.conjugate_mem x a).mp ha)

/-- Together with intersection_zero this gives the relative direct sum
decomposition of the complexified kernel of Df. -/
theorem vertical_decomposition (x : X) (a : ComplexTangent B V x) :
    cMap (bundleD (B := B) (V := V) P.f x) a = 0 ↔
      ∃ b ∈ P.T10 x, ∃ c ∈ P.T01 x, a = b + c := by
  constructor
  · intro ha
    obtain ⟨c, hc, hca⟩ := vertical_split (bundleD (B := B) (V := V) P.f x)
      (P.J x) (P.square x) a ha
    have h : c - a ∈ P.T10 x := (P.conjugate_mem x (c - a)).mpr hca
    refine ⟨-(c - a), (P.T10 x).neg_mem h, c, hc, ?_⟩
    rw [neg_sub, sub_add_cancel]
  · rintro ⟨b, hb, c, hc, rfl⟩
    let d := bundleD (B := B) (V := V) P.f x
    have hb0 : cMap d b = 0 :=
      vertical_killed d (-(P.J x)) (negativeSquare B V P.f P.J P.square x) b hb
    have hc0 : cMap d c = 0 :=
      vertical_killed d (P.J x) (P.square x) c hc
    have hbr : d (vr b) = 0 := congrArg vr hb0
    have hbi : d (vi b) = 0 := congrArg vi hb0
    have hcr : d (vr c) = 0 := congrArg vr hc0
    have hci : d (vi c) = 0 := congrArg vi hc0
    apply vec_ext
    · change d (vr b + vr c) = 0
      rw [map_add, hbr, hcr, add_zero]
    · change d (vi b + vi c) = 0
      rw [map_add, hbi, hci, add_zero]

/-- The relative Dolbeault criterion for a smooth (1,0) vector field.
Its derivative along every vertical (0,1) field is the (1,0) component
of their bracket. Vanishing means the bracket belongs to T01.
No derivative in an antiholomorphic base direction is imposed. -/
def FiberwiseHolomorphicAt (a : (y : X) → P.T10 y) (x : X) : Prop :=
  ∀ b : (y : X) → P.T01 y,
    SmoothComplexAt B V (fun y : X => (b y).val) x →
    BracketIn B V (fun y : X => (b y).val) (fun y : X => (a y).val) x (P.T01 x)

/-- A dependent function defined exactly on the inverse image of U. -/
abbrev OnPreimage (U : Opens S) :=
  (x : X) → P.f x ∈ U → P.T10 x

/-- Local representatives encode smoothness on the open inverse image.
Their values away from the specified neighborhood have no effect.
Any section on that inverse image has a representative extended by zero
outside it, so no global extension of smoothness is required. -/
def IsSection (U : Opens S) (a : P.OnPreimage U) : Prop :=
  ∀ x : X, P.f x ∈ U →
    ∃ b : (y : X) → P.T10 y,
      SmoothComplexAt B V (fun y : X => (b y).val) x ∧
      P.FiberwiseHolomorphicAt b x ∧
      ∃ O : Set X, IsOpen O ∧ x ∈ O ∧
        ∀ y : X, y ∈ O → ∀ h : P.f y ∈ U, a y h = b y

/-- Sections of the direct image f_* T_{X/S} in Definition 2.1. -/
def fStarT (U : Opens S) :=
  {a : P.OnPreimage U // P.IsSection U a}

/-- Restriction is restriction of the underlying vertical field. -/
def restrict {U W : Opens S} (i : W ≤ U) (a : P.fStarT U) : P.fStarT W := by
  refine ⟨fun x hx => a.1 x (i hx), ?_⟩
  intro x hx
  obtain ⟨b, hs, hh, O, hO, hxO, he⟩ := a.2 x (i hx)
  exact ⟨b, hs, hh, O, hO, hxO, fun y hy h => he y hy (i h)⟩

theorem restrict_id (U : Opens S) (a : P.fStarT U) :
    P.restrict (le_refl U) a = a := by
  apply Subtype.ext
  rfl

theorem restrict_comp {U W Q : Opens S} (i : W ≤ U) (j : Q ≤ W)
    (a : P.fStarT U) :
    P.restrict j (P.restrict i a) = P.restrict (le_trans j i) a := by
  apply Subtype.ext
  rfl

/-- The sheaf axiom, including uniqueness, for every indexed open cover. -/
theorem unique_gluing {ι : Type r} {U : Opens S} (A : ι → Opens S)
    (inside : ∀ i : ι, A i ≤ U)
    (cover : ∀ s : S, s ∈ U → ∃ i : ι, s ∈ A i)
    (t : (i : ι) → P.fStarT (A i))
    (compat : ∀ i j : ι,
      P.restrict (inf_le_left : A i ⊓ A j ≤ A i) (t i) =
      P.restrict (inf_le_right : A i ⊓ A j ≤ A j) (t j)) :
    ∃! a : P.fStarT U, ∀ i : ι, P.restrict (inside i) a = t i := by
  let pick (x : X) (hx : P.f x ∈ U) : ι :=
    Classical.choose (cover (P.f x) hx)
  have picked (x : X) (hx : P.f x ∈ U) : P.f x ∈ A (pick x hx) :=
    Classical.choose_spec (cover (P.f x) hx)
  let a : P.OnPreimage U := fun x hx => (t (pick x hx)).1 x (picked x hx)
  have agrees (i : ι) (x : X) (hx : P.f x ∈ U) (hi : P.f x ∈ A i) :
      a x hx = (t i).1 x hi := by
    have both : P.f x ∈ (A (pick x hx) ⊓ A i) := ⟨picked x hx, hi⟩
    exact congrArg
      (fun b : P.fStarT (A (pick x hx) ⊓ A i) => b.1 x both)
      (compat (pick x hx) i)
  have reg : P.IsSection U a := by
    intro x hx
    obtain ⟨i, hi⟩ := cover (P.f x) hx
    obtain ⟨b, hs, hh, O, hO, hxO, he⟩ := (t i).2 x hi
    have hpre : IsOpen (P.f ⁻¹' (A i : Set S)) :=
      (A i).isOpen.preimage P.smooth.continuous
    refine ⟨b, hs, hh, O ∩ (P.f ⁻¹' (A i : Set S)),
      hO.inter hpre, ⟨hxO, hi⟩, ?_⟩
    intro y hy h
    exact (agrees i y h hy.2).trans (he y hy.1 hy.2)
  refine ⟨⟨a, reg⟩, ?_, ?_⟩
  · intro i
    apply Subtype.ext
    funext x hx
    exact agrees i x (inside i hx) hx
  · intro b hb
    apply Subtype.ext
    funext x hx
    obtain ⟨i, hi⟩ := cover (P.f x) hx
    have e : b.1 x hx = (t i).1 x hi :=
      congrArg (fun c : P.fStarT (A i) => c.1 x hi) (hb i)
    exact e.trans (agrees i x hx hi).symm

end ComplexFiberBundleOver

end NzLean.ComplexGeometry.Definition21

end
