import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import NonlinearBKNMorphism.Geometry.Suspension.SuspensionHolomorphicTransport

noncomputable section

open NonlinearHodge.PaperGeometry
open NonlinearHodge.PaperGeometry.Suspension
open Filter
open scoped Manifold Topology

namespace NzLean.NonlinearHarmonicMetrics.Lemma511

/- Lemma 5.11, lem:flat_bundle_isomorphism, line 1934 of the section
G-harmonic metrics and Higgs bundles. We use the project's suspension
quotients for both X and P, with the diagonal left deck action.
The Kähler forms play no role in this identification.
For the parent Theorem 1.16 (= 6.32), the geometry of varying curves
and the comparison of the actual moduli spaces remain separate steps. -/

universe u

section Quotients

variable {Γ G : Type u} [Group Γ] [Group G]

abbrev PrincipalTotal (E : Type u) [MulAction Γ E] (ρ : Γ →* G) : Type u :=
  letI : MulAction Γ G := MulAction.compHom G ρ
  Total Γ E G

abbrev FlatTotal (E : Type u) [MulAction Γ E] (ρ : Γ →* G)
    (Y : Type u) [MulAction G Y] : Type u :=
  letI : MulAction Γ Y := MulAction.compHom Y ρ
  Total Γ E Y

section PrincipalAction

variable {E : Type u} [MulAction Γ E] (ρ : Γ →* G)

abbrev pRep (a : E) (g : G) : PrincipalTotal E ρ :=
  Quotient.mk _ (a, g)

/-- The principal right action descends through the left deck action. -/
def moveP (p : PrincipalTotal E ρ) (h : G) : PrincipalTotal E ρ := by
  letI : MulAction Γ G := MulAction.compHom G ρ
  refine Quotient.lift (fun z : E × G => pRep ρ z.1 (z.2 * h)) ?_ p
  rintro ⟨a, g⟩ ⟨b, k⟩ ⟨γ, hγ⟩
  change (γ • b, ρ γ * k) = (a, g) at hγ
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hγ
  apply Quotient.sound
  exact ⟨γ, Prod.ext rfl (mul_assoc (ρ γ) k h).symm⟩

theorem moveP_one (p : PrincipalTotal E ρ) : moveP ρ p 1 = p := by
  induction p using Quotient.inductionOn with
  | h z =>
    change pRep ρ z.1 (z.2 * 1) = pRep ρ z.1 z.2
    rw [mul_one]

theorem moveP_mul (p : PrincipalTotal E ρ) (g h : G) :
    moveP ρ (moveP ρ p g) h = moveP ρ p (g * h) := by
  induction p using Quotient.inductionOn with
  | h z =>
    change pRep ρ z.1 (z.2 * g * h) = pRep ρ z.1 (z.2 * (g * h))
    rw [mul_assoc]

end PrincipalAction

/-- The associated bundle relation identifies (p,y) with (p·h,h⁻¹y). -/
def balancedRel (E : Type u) [MulAction Γ E] (ρ : Γ →* G)
    (Y : Type u) [MulAction G Y] : Setoid (PrincipalTotal E ρ × Y) where
  r z w := ∃ h : G, w.1 = moveP ρ z.1 h ∧ z.2 = h • w.2
  iseqv := by
    constructor
    · intro z
      exact ⟨1, (moveP_one ρ z.1).symm, (one_smul G z.2).symm⟩
    · rintro z w ⟨h, hp, hy⟩
      refine ⟨h⁻¹, ?_, ?_⟩
      · rw [hp, moveP_mul, mul_inv_cancel, moveP_one]
      · rw [hy, smul_smul, inv_mul_cancel, one_smul]
    · rintro z w v ⟨h, hp, hy⟩ ⟨k, hq, hw⟩
      refine ⟨h * k, ?_, ?_⟩
      · rw [hq, hp, moveP_mul]
      · rw [hy, hw, mul_smul]

abbrev AssociatedTotal (E : Type u) [MulAction Γ E] (ρ : Γ →* G)
    (Y : Type u) [MulAction G Y] : Type u :=
  Quotient (balancedRel E ρ Y)

variable {E Y : Type u} [MulAction Γ E] [MulAction G Y] (ρ : Γ →* G)

abbrev xRep (a : E) (y : Y) : FlatTotal E ρ Y :=
  Quotient.mk _ (a, y)

abbrev aRep (p : PrincipalTotal E ρ) (y : Y) : AssociatedTotal E ρ Y :=
  Quotient.mk (balancedRel E ρ Y) (p, y)

theorem aRep_move (p : PrincipalTotal E ρ) (g : G) (y : Y) :
    aRep ρ (moveP ρ p g) y = aRep ρ p (g • y) := by
  symm
  apply Quotient.sound
  exact ⟨g, rfl, rfl⟩

theorem aRep_change (p : PrincipalTotal E ρ) (g : G) (y : Y) :
    aRep ρ (moveP ρ p g) (g⁻¹ • y) = aRep ρ p y := by
  rw [aRep_move, smul_smul, mul_inv_cancel, one_smul]

/-- Step (i) of the proof. Changing the representative of p changes
(a,gy) by exactly the same deck transformation. -/
def evaluateP (p : PrincipalTotal E ρ) (y : Y) : FlatTotal E ρ Y := by
  letI : MulAction Γ G := MulAction.compHom G ρ
  letI : MulAction Γ Y := MulAction.compHom Y ρ
  refine Quotient.lift (fun z : E × G => xRep ρ z.1 (z.2 • y)) ?_ p
  rintro ⟨a, g⟩ ⟨b, k⟩ ⟨γ, hγ⟩
  change (γ • b, ρ γ * k) = (a, g) at hγ
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hγ
  apply Quotient.sound
  exact ⟨γ, Prod.ext rfl (mul_smul (ρ γ) k y).symm⟩

theorem evaluateP_move (p : PrincipalTotal E ρ) (h : G) (y : Y) :
    evaluateP ρ (moveP ρ p h) y = evaluateP ρ p (h • y) := by
  induction p using Quotient.inductionOn with
  | h z =>
    change xRep ρ z.1 ((z.2 * h) • y) = xRep ρ z.1 (z.2 • h • y)
    rw [mul_smul]

/-- Step (ii) descends evaluation through the associated bundle relation. -/
def descend (q : AssociatedTotal E ρ Y) : FlatTotal E ρ Y := by
  refine Quotient.lift (fun z : PrincipalTotal E ρ × Y => evaluateP ρ z.1 z.2) ?_ q
  rintro z w ⟨h, hp, hy⟩
  change evaluateP ρ z.1 z.2 = evaluateP ρ w.1 w.2
  rw [hp, hy, evaluateP_move]

/-- The inverse sends [a,y] to [[a,1],y]. -/
def ascend (x : FlatTotal E ρ Y) : AssociatedTotal E ρ Y := by
  letI : MulAction Γ G := MulAction.compHom G ρ
  letI : MulAction Γ Y := MulAction.compHom Y ρ
  refine Quotient.lift (fun z : E × Y => aRep ρ (pRep ρ z.1 1) z.2) ?_ x
  rintro ⟨a, y⟩ ⟨b, z⟩ ⟨γ, hγ⟩
  change (γ • b, ρ γ • z) = (a, y) at hγ
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hγ
  apply Quotient.sound
  refine ⟨ρ γ, ?_, rfl⟩
  change pRep ρ b 1 = pRep ρ (γ • b) (1 * ρ γ)
  rw [one_mul]
  symm
  apply Quotient.sound
  exact ⟨γ, Prod.ext rfl (mul_one (ρ γ))⟩

def bundleEquiv : AssociatedTotal E ρ Y ≃ FlatTotal E ρ Y where
  toFun := descend ρ
  invFun := ascend ρ
  left_inv := by
    intro q
    induction q using Quotient.inductionOn with
    | h z =>
      rcases z with ⟨p, y⟩
      induction p using Quotient.inductionOn with
      | h w =>
        change aRep ρ (pRep ρ w.1 1) (w.2 • y) = aRep ρ (pRep ρ w.1 w.2) y
        rw [← aRep_move]
        change aRep ρ (pRep ρ w.1 (1 * w.2)) y = _
        rw [one_mul]
  right_inv := by
    intro x
    induction x using Quotient.inductionOn with
    | h z =>
      change xRep ρ z.1 ((1 : G) • z.2) = xRep ρ z.1 z.2
      rw [one_smul]

theorem bundleEquiv_rep (a : E) (g : G) (y : Y) :
    bundleEquiv ρ (aRep ρ (pRep ρ a g) y) = xRep ρ a (g • y) := rfl

theorem determinedByRepresentatives (Ψ : AssociatedTotal E ρ Y ≃ FlatTotal E ρ Y)
    (hΨ : ∀ (a : E) (g : G) (y : Y),
      Ψ (aRep ρ (pRep ρ a g) y) = xRep ρ a (g • y)) :
    Ψ = bundleEquiv ρ := by
  apply Equiv.ext
  intro q
  induction q using Quotient.inductionOn with
  | h z =>
    rcases z with ⟨p, y⟩
    induction p using Quotient.inductionOn with
    | h w => exact hΨ w.1 w.2 y

def actionEquiv (g : G) : Y ≃ Y where
  toFun y := g • y
  invFun y := g⁻¹ • y
  left_inv y := by simp [smul_smul]
  right_inv y := by simp [smul_smul]

variable {B : Type u} (π : E → B)
  (hinv : ∀ γ : Γ, ∀ a : E, π (γ • a) = π a)

def pProj (p : PrincipalTotal E ρ) : B := by
  letI : MulAction Γ G := MulAction.compHom G ρ
  exact project π hinv p

def xProj (x : FlatTotal E ρ Y) : B := by
  letI : MulAction Γ Y := MulAction.compHom Y ρ
  exact project π hinv x

theorem pProj_move (p : PrincipalTotal E ρ) (g : G) :
    pProj ρ π hinv (moveP ρ p g) = pProj ρ π hinv p := by
  induction p using Quotient.inductionOn with
  | h z => rfl

def aProj (q : AssociatedTotal E ρ Y) : B := by
  refine Quotient.lift (fun z : PrincipalTotal E ρ × Y => pProj ρ π hinv z.1) ?_ q
  rintro z w ⟨g, hp, _⟩
  change pProj ρ π hinv z.1 = pProj ρ π hinv w.1
  rw [hp, pProj_move]

theorem bundleEquiv_over (q : AssociatedTotal E ρ Y) :
    xProj ρ π hinv (bundleEquiv ρ q) = aProj ρ π hinv q := by
  induction q using Quotient.inductionOn with
  | h z =>
    rcases z with ⟨p, y⟩
    induction p using Quotient.inductionOn with
    | h w => rfl

abbrev POver (s : B) := {p : PrincipalTotal E ρ // pProj ρ π hinv p = s}

abbrev XOver (s : B) := {x : FlatTotal E ρ Y // xProj ρ π hinv x = s}

abbrev AOver (s : B) := {q : AssociatedTotal E ρ Y // aProj ρ π hinv q = s}

def fiberEquiv (s : B) :
    AOver (Y := Y) ρ π hinv s ≃ XOver (Y := Y) ρ π hinv s where
  toFun q := ⟨bundleEquiv ρ q.val, (bundleEquiv_over ρ π hinv q.val).trans q.property⟩
  invFun x := ⟨(bundleEquiv ρ).symm x.val, by
    rw [← bundleEquiv_over, Equiv.apply_symm_apply]
    exact x.property⟩
  left_inv q := Subtype.ext ((bundleEquiv ρ).symm_apply_apply q.val)
  right_inv x := Subtype.ext ((bundleEquiv ρ).apply_symm_apply x.val)

def principalAt {s : B} (a : CoverFiber π s) (g : G) : POver ρ π hinv s :=
  ⟨pRep ρ a.val g, a.property⟩

def assocAt {s : B} (p : POver ρ π hinv s) (y : Y) : AOver (Y := Y) ρ π hinv s :=
  ⟨aRep ρ p.val y, p.property⟩

/-- The deck torsor property gives the paper's identification varphi_a
using the existing suspension fiber equivalence. -/
def flatFrame
    (deck : ∀ a b : E, π b = π a → ∃! γ : Γ, γ • a = b)
    {s : B} (a : CoverFiber π s) : Y ≃ XOver (Y := Y) ρ π hinv s := by
  letI : MulAction Γ Y := MulAction.compHom Y ρ
  refine fiberRepEquiv (Y := Y) hinv a ?_ ?_
  · intro γ hγ
    obtain ⟨δ, _, hd⟩ := deck a.val a.val rfl
    exact (hd γ hγ).trans (hd 1 (one_smul Γ a.val)).symm
  · intro b
    obtain ⟨γ, hγ, _⟩ := deck a.val b.val (b.property.trans a.property.symm)
    exact ⟨γ, hγ⟩

/-- The map y ↦ [p,y] is bijective for every principal frame p.
Its definition is independent of the representative chosen in the proof. -/
def associatedFrame
    (deck : ∀ a b : E, π b = π a → ∃! γ : Γ, γ • a = b)
    {s : B} (p : POver ρ π hinv s) : Y ≃ AOver (Y := Y) ρ π hinv s := by
  refine Equiv.ofBijective (assocAt (Y := Y) ρ π hinv p) ?_
  letI : MulAction Γ G := MulAction.compHom G ρ
  obtain ⟨a, g, hp⟩ := fiberRep_exists (Y := G) (s := s) hinv p
  change principalAt ρ π hinv a g = p at hp
  subst p
  let v := flatFrame (Y := Y) ρ π hinv deck a
  let F := fiberEquiv (Y := Y) ρ π hinv s
  let e := ((actionEquiv (Y := Y) g).trans v).trans F.symm
  have he : assocAt (Y := Y) ρ π hinv (principalAt ρ π hinv a g) =
      (fun y : Y => e y) := by
    funext y
    apply F.injective
    exact (F.apply_symm_apply (v (g • y))).symm
  rw [he]
  exact e.bijective

variable
  (F : (s : B) → (AOver (Y := Y) ρ π hinv s ≃ XOver (Y := Y) ρ π hinv s))
  (v : (s : B) → CoverFiber π s → (Y ≃ XOver (Y := Y) ρ π hinv s))
  (φ : (s : B) → POver ρ π hinv s → (Y ≃ AOver (Y := Y) ρ π hinv s))

/-- Express a fiber map in the two product trivializations obtained from
one lift a and its induced principal section [a,1]. -/
def commonCoordinates (e : E) : Y ≃ Y :=
  let a : CoverFiber π (π e) := ⟨e, rfl⟩
  ((φ (π e) (principalAt ρ π hinv a 1)).trans (F (π e))).trans (v (π e) a).symm

theorem commonCoordinates_eq
    (agree : ∀ (s : B) (a : CoverFiber π s) (g : G),
      F s ∘ φ s (principalAt ρ π hinv a g) = v s a ∘ (fun y : Y => g • y)) :
    commonCoordinates ρ π hinv F v φ = (fun _ : E => Equiv.refl Y) := by
  funext e
  apply Equiv.ext
  intro y
  let a : CoverFiber π (π e) := ⟨e, rfl⟩
  have h := congrFun (agree (π e) a 1) y
  change F (π e) (φ (π e) (principalAt ρ π hinv a 1) y) =
    v (π e) a ((1 : G) • y) at h
  rw [one_smul] at h
  change (v (π e) a).symm (F (π e) (φ (π e) (principalAt ρ π hinv a 1) y)) = y
  rw [h, Equiv.symm_apply_apply]

end Quotients

/-- Smoothness of both coordinate expressions on the product manifolds.
This quantifies over every parametrized lift, in particular over local
sections of the universal covering. -/
def SmoothInCoordinates {E : Type u} (Y : ComplexManifold.{u})
    (c : E → (Y.carrier ≃ Y.carrier)) : Prop :=
  ∀ (T : ComplexManifold.{u}) (σ : T.carrier → E),
    let I := ModelWithCorners.prod 𝓘(ℂ, T.model) 𝓘(ℂ, Y.model)
    ContMDiff I I ⊤ (fun z : T.carrier × Y.carrier => (z.1, c (σ z.1) z.2)) ∧
    ContMDiff I I ⊤ (fun z : T.carrier × Y.carrier => (z.1, (c (σ z.1)).symm z.2))

section Geometry

variable {Γ E : Type u} [Group Γ] [MulAction Γ E]
  {S G Y : ComplexManifold.{u}} [Group G.carrier] [MulAction G.carrier Y.carrier]
  (ρ : Γ →* G.carrier) (π : E → S.carrier)

/-- The restrictions of Φ, the two specified fiber identifications,
the inverse deck convention, and the diagram Φ_s ∘ φ_p = varphi_a ∘ g. -/
def FrameCompatibility
    (hinv : ∀ γ : Γ, ∀ a : E, π (γ • a) = π a)
    (Φ : AssociatedTotal E ρ Y.carrier ≃ FlatTotal E ρ Y.carrier) : Prop :=
  ∃ (F : (s : S.carrier) →
        (AOver (Y := Y.carrier) ρ π hinv s ≃ XOver (Y := Y.carrier) ρ π hinv s))
    (v : (s : S.carrier) → CoverFiber π s →
        (Y.carrier ≃ XOver (Y := Y.carrier) ρ π hinv s))
    (φ : (s : S.carrier) → POver ρ π hinv s →
        (Y.carrier ≃ AOver (Y := Y.carrier) ρ π hinv s)),
    (∀ s q, (F s q).val = Φ q.val) ∧
    (∀ s a y, (v s a y).val = xRep ρ a.val y) ∧
    (∀ s p y, (φ s p y).val = aRep ρ p.val y) ∧
    (∀ s a (γ : Γ) y, v s (deckOnFiber hinv γ a) y = v s a ((ρ γ)⁻¹ • y)) ∧
    (∀ s a g, F s ∘ φ s (principalAt ρ π hinv a g) =
      v s a ∘ (fun y : Y.carrier => g • y)) ∧
    SmoothInCoordinates Y (commonCoordinates ρ π hinv F v φ)

theorem bundleEquiv_frames
    (hinv : ∀ γ : Γ, ∀ a : E, π (γ • a) = π a)
    (deck : ∀ a b : E, π b = π a → ∃! γ : Γ, γ • a = b) :
    FrameCompatibility (S := S) (G := G) (Y := Y) ρ π hinv (bundleEquiv ρ) := by
  let F := fiberEquiv (Y := Y.carrier) ρ π hinv
  let v := fun (s : S.carrier) (a : CoverFiber π s) =>
    flatFrame (Y := Y.carrier) ρ π hinv deck a
  let φ := fun (s : S.carrier) (p : POver ρ π hinv s) =>
    associatedFrame (Y := Y.carrier) ρ π hinv deck p
  have agree : ∀ (s : S.carrier) (a : CoverFiber π s) (g : G.carrier),
      F s ∘ φ s (principalAt ρ π hinv a g) =
        v s a ∘ (fun y : Y.carrier => g • y) := by
    intro s a g
    funext y
    rfl
  refine ⟨F, v, φ, fun _ _ => rfl, fun _ _ _ => rfl,
    fun _ _ _ => rfl, ?_, agree, ?_⟩
  · intro s a γ y
    letI : MulAction Γ Y.carrier := MulAction.compHom Y.carrier ρ
    have h := fiberRep_translate (Y := Y.carrier) hinv a γ y
    change fiberRep hinv (deckOnFiber hinv γ a) y =
      fiberRep hinv a (ρ (γ⁻¹) • y) at h
    rw [map_inv] at h
    exact h
  · rw [commonCoordinates_eq ρ π hinv F v φ agree]
    intro T σ
    exact ⟨contMDiff_id, contMDiff_id⟩

variable [TopologicalSpace E]

/-- The quotient smooth structure tested on local lifts into E × Y.
The smooth structure on the covering is pulled back from S, so a lift
is smooth in a covering sheet precisely when its projection is smooth. -/
def SmoothX (T : ComplexManifold.{u}) (f : T.carrier → FlatTotal E ρ Y.carrier) : Prop :=
  ∀ t : T.carrier, ∃ (a : T.carrier → E) (y : T.carrier → Y.carrier),
    ContinuousAt a t ∧
    ContMDiffAt 𝓘(ℂ, T.model) 𝓘(ℂ, S.model) ⊤ (π ∘ a) t ∧
    ContMDiffAt 𝓘(ℂ, T.model) 𝓘(ℂ, Y.model) ⊤ y t ∧
    ∀ᶠ z in 𝓝 t, f z = xRep ρ (a z) (y z)

/-- For the iterated quotient, local representatives consist of a lift,
a principal group coordinate, and a fiber coordinate. -/
def SmoothA (T : ComplexManifold.{u})
    (f : T.carrier → AssociatedTotal E ρ Y.carrier) : Prop :=
  ∀ t : T.carrier, ∃ (a : T.carrier → E) (g : T.carrier → G.carrier)
      (y : T.carrier → Y.carrier),
    ContinuousAt a t ∧
    ContMDiffAt 𝓘(ℂ, T.model) 𝓘(ℂ, S.model) ⊤ (π ∘ a) t ∧
    ContMDiffAt 𝓘(ℂ, T.model) 𝓘(ℂ, G.model) ⊤ g t ∧
    ContMDiffAt 𝓘(ℂ, T.model) 𝓘(ℂ, Y.model) ⊤ y t ∧
    ∀ᶠ z in 𝓝 t, f z = aRep ρ (pRep ρ (a z) (g z)) (y z)

/-- Smoothness also holds directly for arbitrary locally lifted families.
In the forward direction use the joint action. In the inverse direction
use the representative with group coordinate 1. -/
theorem bundleEquiv_smooth
    (hact : ContMDiff (ModelWithCorners.prod 𝓘(ℂ, G.model) 𝓘(ℂ, Y.model))
      𝓘(ℂ, Y.model) ⊤ (fun z : G.carrier × Y.carrier => z.1 • z.2))
    (T : ComplexManifold.{u}) (f : T.carrier → AssociatedTotal E ρ Y.carrier) :
    SmoothA (S := S) (G := G) (Y := Y) ρ π T f ↔
      SmoothX (S := S) (G := G) (Y := Y) ρ π T (bundleEquiv ρ ∘ f) := by
  constructor
  · intro hf t
    obtain ⟨a, g, y, ha, hb, hg, hy, he⟩ := hf t
    refine ⟨a, fun z => g z • y z, ha, hb, ?_, ?_⟩
    · have hpair : ContMDiffAt 𝓘(ℂ, T.model)
          (ModelWithCorners.prod 𝓘(ℂ, G.model) 𝓘(ℂ, Y.model)) ⊤
          (fun z => (g z, y z)) t := hg.prodMk hy
      exact (hact _).comp t hpair
    · refine he.mono ?_
      intro z hz
      exact congrArg (bundleEquiv (E := E) (Y := Y.carrier) ρ) hz
  · intro hf t
    obtain ⟨a, y, ha, hb, hy, he⟩ := hf t
    refine ⟨a, fun _ => (1 : G.carrier), y, ha, hb, ?_, hy, ?_⟩
    · apply contMDiffAt_const
    · refine he.mono ?_
      intro z hz
      apply (bundleEquiv (E := E) (Y := Y.carrier) ρ).injective
      change bundleEquiv ρ (f z) = xRep ρ (a z) ((1 : G.carrier) • y z)
      rw [one_smul]
      exact hz

end Geometry

/-- The vertex group of the fundamental groupoid is π₁(B,b). -/
abbrev LoopGroup {B : Type u} [TopologicalSpace B] (b : B) :=
  CategoryTheory.Aut (FundamentalGroupoid.mk b)

/-- Lemma 5.11. The universal cover is presented with its left fundamental
 group action, which acts simply transitively on each cover fiber.
 The faithful holomorphic action records the connected complex Lie subgroup
 of Aut₀(Y). The equivalence is uniquely determined by the paper's formula,
 preserves the projection, has the specified fiber identifications, and is
 smooth in both product coordinates and the quotient smooth structures. -/
theorem flatBundleIsomorphism
    (S Y G : ComplexManifold.{u})
    [ConnectedSpace S.carrier] [CompactSpace S.carrier]
    [Group G.carrier] [LieGroup 𝓘(ℂ, G.model) ⊤ G.carrier]
    [ConnectedSpace G.carrier] [MulAction G.carrier Y.carrier]
    [FaithfulSMul G.carrier Y.carrier]
    (hact : ContMDiff (ModelWithCorners.prod 𝓘(ℂ, G.model) 𝓘(ℂ, Y.model))
      𝓘(ℂ, Y.model) ⊤ (fun z : G.carrier × Y.carrier => z.1 • z.2))
    (s₀ : S.carrier) (ρ : LoopGroup s₀ →* G.carrier)
    {E : Type u} [TopologicalSpace E] [SimplyConnectedSpace E]
    [MulAction (LoopGroup s₀) E] [ContinuousConstSMul (LoopGroup s₀) E]
    (π : E → S.carrier) (_cover : IsCoveringMap π) (_onto : Function.Surjective π)
    (hinv : ∀ γ : LoopGroup s₀, ∀ a : E, π (γ • a) = π a)
    (deck : ∀ a b : E, π b = π a → ∃! γ : LoopGroup s₀, γ • a = b) :
    ∃! Φ : AssociatedTotal E ρ Y.carrier ≃ FlatTotal E ρ Y.carrier,
      (∀ (a : E) (g : G.carrier) (y : Y.carrier),
        Φ (aRep ρ (pRep ρ a g) y) = xRep ρ a (g • y)) ∧
      (∀ q, xProj ρ π hinv (Φ q) = aProj ρ π hinv q) ∧
      FrameCompatibility (S := S) (G := G) (Y := Y) ρ π hinv Φ ∧
      (∀ (T : ComplexManifold.{u}) (f : T.carrier → AssociatedTotal E ρ Y.carrier),
        SmoothA (S := S) (G := G) (Y := Y) ρ π T f ↔
          SmoothX (S := S) (G := G) (Y := Y) ρ π T (Φ ∘ f)) := by
  refine ⟨bundleEquiv ρ, ?_, ?_⟩
  · refine ⟨fun a g y => bundleEquiv_rep ρ a g y,
      fun q => bundleEquiv_over ρ π hinv q, ?_, ?_⟩
    · exact bundleEquiv_frames (S := S) (G := G) (Y := Y) ρ π hinv deck
    · intro T f
      exact bundleEquiv_smooth (S := S) (G := G) (Y := Y) ρ π hact T f
  · intro Ψ hΨ
    exact determinedByRepresentatives ρ Ψ hΨ.1

end NzLean.NonlinearHarmonicMetrics.Lemma511

end
