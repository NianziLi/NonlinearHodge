import NonlinearBKNMorphism.Geometry.FlatBundles.HolomorphicMonodromy
import NonlinearBKNMorphism.Geometry.KahlerFibrations.SmoothUnitaryGroupAtlas

/-!
Li–Sheng, arXiv:2602.13838v3, Definition 4.18
(`def:fib_kahler_model`, line 1693), Associated relatively Kähler bundles.

The two model conditions concern a smooth vertical (1,1)-form whose
restriction to every fiber is Kähler. We use the principal bundle,
vertical tangent-pair quotient and Kähler forms of Atlas420.
The lemmas below check the chart formulas and characterize smoothness
both by evaluation on locally lifted moving pairs and by descent of
smooth equivariant families of forms.

In the subsection G-harmonic metrics and Higgs bundles, the paper defines
`eq:space_kah_poten` by H = {φ ∈ C∞(Y,ℝ) | ω_Y + i∂∂̄φ > 0} and
`eq:space_kah_metric` by H₀ = {ω | ω is a Kähler form on Y, [ω] = [ω_Y]}.
It then states that if Y is compact, the ∂∂̄-lemma gives
H₀ = {ω_φ | φ ∈ H}. Here Y can be noncompact. Accordingly the cohomology
of closed real two-forms is implemented in the de Rham sense, using a
global smooth real one-form primitive of their difference. No global
Kähler potential or compactness hypothesis is imposed.

The pointwise isometry assertion is proved below. Smooth local choices
of isometric frames are the further subject of Lemma 4.20. The parent
application to Theorem 1.16 (= 6.32) still requires the geometry of
arbitrary curve families, the moduli spaces and the nonabelian Hodge
comparison.
-/

noncomputable section

open TopologicalSpace Filter
open NonlinearHodge.PaperGeometry (ComplexManifold)
open NzLean.RelativelyKahlerFibrations.Atlas420
open scoped Manifold Topology ContDiff

namespace NzLean.RelativelyKahlerFibrations.Definition418

universe u

/-- The imported complex manifold type accepts the ordinary
finite-dimensional complex manifold data, with no compactness or
connectedness requirement. -/
theorem realize_model (M E : Type u)
    [n : NormedAddCommGroup E] [c : NormedSpace ℂ E]
    [fd : FiniteDimensional ℂ E] [t : TopologicalSpace M]
    [ch : ChartedSpace E M] [sm : IsManifold 𝓘(ℂ,E) ⊤ M]
    [hd : T2Space M] [sc : SecondCountableTopology M] :
    ∃ Y : ComplexManifold.{u}, Y.carrier = M ∧ Y.model = E :=
  ⟨@NonlinearHodge.PaperGeometry.ComplexManifold.mk
    M E n c fd t ch sm hd sc, rfl, rfl⟩

/-- The chart test in Lemma420 uses one chart at the common base
point and the differential of that same chart on both vectors. -/
theorem chart_pair_formula (Y : ComplexManifold.{u}) (b : Y.carrier)
    (t : Directions Y) :
    let e := chartAt Y.model b
    let L := mfderiv 𝓘(ℂ,Y.model) 𝓘(ℂ,Y.model) e t.1
    chartPair Y b t = (e t.1, L t.2.1, L t.2.2) := rfl

/-- Coordinate coefficients use the differential of the inverse chart
on both coordinate vectors. -/
theorem coefficient_formula (Y : ComplexManifold.{u})
    (η : Directions Y → ℝ) (b : Y.carrier) (z v w : Y.model) :
    let e := (chartAt Y.model b).symm
    let L := mfderiv 𝓘(ℂ,Y.model) 𝓘(ℂ,Y.model) e z
    coefficient Y η b z v w = η ⟨e z, L v, L w⟩ := rfl

/-- Smoothness at x of a moving pair of tangent vectors based at the
same point of Y. Continuity ensures that every chart containing the
base point at x is available throughout a neighborhood of x. -/
def SmoothPairAt (Y : ComplexManifold.{u}) {D : Type}
    [NormedAddCommGroup D] [NormedSpace ℝ D]
    (v : D → Directions Y) (x : D) : Prop :=
  letI : NormedSpace ℝ Y.model := NormedSpace.restrictScalars ℝ ℂ Y.model
  ContinuousAt (fun t => (v t).1) x ∧
    ∀ b : Y.carrier, (v x).1 ∈ (chartAt Y.model b).source →
      ContDiffAt ℝ ∞ (fun t => chartPair Y b (v t)) x

/-- Equality of real de Rham classes for closed real two-forms.
There is a single global α. Its coordinate expression is smooth in the
point and the vector together, additive and real homogeneous in the
vector. The last equality is the coordinate exterior derivative
(dα)(v,w) = Dᵥ(α(w)) − D𝓌(α(v)) on coordinate vectors. -/
def ExactDifference (Y : ComplexManifold.{u}) (η wRef : Directions Y → ℝ) : Prop :=
  letI : NormedSpace ℝ Y.model := NormedSpace.restrictScalars ℝ ℂ Y.model
  ∃ α : ((y : Y.carrier) → TangentSpace 𝓘(ℂ,Y.model) y → ℝ),
    ∀ (b : Y.carrier) (z : Y.model), z ∈ (chartAt Y.model b).target →
      let e := (chartAt Y.model b).symm
      let a := fun (x v : Y.model) =>
        α (e x) (mfderiv 𝓘(ℂ,Y.model) 𝓘(ℂ,Y.model) e x v)
      (∀ v : Y.model, ContDiffAt ℝ ∞
        (fun t : Y.model × Y.model => a t.1 t.2) (z, v)) ∧
      (∀ v w : Y.model, a z (v + w) = a z v + a z w) ∧
      (∀ (r : ℝ) (v : Y.model), a z (r • v) = r * a z v) ∧
      ∀ v w : Y.model,
        coefficient Y η b z v w - coefficient Y wRef b z v w =
          fderiv ℝ (fun x => a x w) z v - fderiv ℝ (fun x => a x v) z w

/-- The representatives of [ω_Y] in `eq:space_kah_metric`.
The imported Kahler predicate checks smoothness, real alternating
bilinearity, complex invariance, positivity and closedness in charts. -/
def kahlerClass (Y : ComplexManifold.{u}) (wRef : Directions Y → ℝ) :
    Set (Directions Y → ℝ) :=
  {η | Kahler Y η ∧ ExactDifference Y η wRef}

/-- The two choices of model in Definition 4.18. -/
inductive ModelKind where
  | metric
  | cohomologyClass

variable {A X V : Type}
  [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {G S P : Type*} [Group G] [TopologicalSpace G] [ChartedSpace A G]
  [TopologicalSpace S] [ChartedSpace X S]
  [TopologicalSpace P] [ChartedSpace V P]

/-- Characterization of the imported smooth principal bundle.
The right action is simply transitive on each fiber. The smooth local
coordinates p ↦ (π p,k p) and (t,g) ↦ σ(t)g are inverse. -/
theorem principal_presentation (π : P → S) (r : P → G → P) :
    (∃ B : Principal A X V G S P, B.base = π ∧ B.right = r) ↔
    (∀ p : P, r p 1 = p) ∧
    (∀ (p : P) (g h : G), r (r p g) h = r p (g * h)) ∧
    (∀ (p : P) (g : G), π (r p g) = π p) ∧
    (∀ p q : P, π p = π q → ∃! g : G, r p g = q) ∧
    ContMDiff 𝓘(ℝ,V) 𝓘(ℝ,X) ∞ π ∧
    ContMDiff (ModelWithCorners.prod 𝓘(ℝ,V) 𝓘(ℝ,A)) 𝓘(ℝ,V) ∞
      (fun z : P × G => r z.1 z.2) ∧
    ∀ s : S, ∃ U : Set S, IsOpen U ∧ s ∈ U ∧
      ∃ (σ : S → P) (k : P → G),
        ContMDiffOn 𝓘(ℝ,X) 𝓘(ℝ,V) ∞ σ U ∧
        ContMDiffOn 𝓘(ℝ,V) 𝓘(ℝ,A) ∞ k (π ⁻¹' U) ∧
        (∀ t ∈ U, π (σ t) = t) ∧
        (∀ p : P, π p ∈ U → r (σ (π p)) (k p) = p) ∧
        ∀ t ∈ U, ∀ g : G,
          π (r (σ t) g) = t ∧ k (r (σ t) g) = g := by
  constructor
  · rintro ⟨B, rfl, rfl⟩
    refine ⟨B.right_one, B.right_mul, B.base_right, B.torsor,
      B.smoothBase, B.smoothRight, ?_⟩
    intro s
    obtain ⟨U, ho, hs, σ, hσ, hsec, k, hk, hrec⟩ := B.trivializations s
    refine ⟨U, ho, hs, σ, k, hσ, hk, hsec, hrec, ?_⟩
    intro t ht g
    have hb : B.base (B.right (σ t) g) = t :=
      (B.base_right (σ t) g).trans (hsec t ht)
    have hr := hrec (B.right (σ t) g) (by
      rw [hb]
      exact ht)
    rw [hb] at hr
    exact ⟨hb, (B.torsor (σ t) (B.right (σ t) g)
      (B.base_right (σ t) g).symm).unique hr rfl⟩
  · rintro ⟨h1, hm, hb, ht, hπ, hr, hloc⟩
    refine ⟨⟨π, r, h1, hm, hb, ht, hπ, hr, ?_⟩, rfl, rfl⟩
    intro s
    obtain ⟨U, ho, hs, σ, k, hσ, hk, hsec, hrec, _⟩ := hloc s
    exact ⟨U, ho, hs, σ, hσ, hsec, k, hk, hrec⟩

section Forms

variable (B : Principal A X V G S P) (Y : ComplexManifold.{u})
  [MulAction G Y.carrier]

/-- The associated-bundle relation on vertical tangent pairs gives
φ_{pg}*ω = g*φ_p*ω. -/
theorem pull_translated (w : VerticalPairs B Y → ℝ)
    (p : P) (g : G) (t : Directions Y) :
    pull B Y w (B.right p g) t =
      pull B Y w p (push Y (fun y : Y.carrier => g • y) t) := by
  unfold pull
  apply congrArg w
  apply Quot.sound
  exact ⟨p, g, t, rfl, rfl⟩

/-- Both tangent vectors are transformed by the manifold derivative
of the action at their common base point. -/
theorem pull_translated_formula (w : VerticalPairs B Y → ℝ)
    (p : P) (g : G) (y : Y.carrier)
    (v₁ v₂ : TangentSpace 𝓘(ℂ,Y.model) y) :
    let f := fun z : Y.carrier => g • z
    let L := mfderiv 𝓘(ℂ,Y.model) 𝓘(ℂ,Y.model) f y
    pull B Y w (B.right p g) ⟨y, v₁, v₂⟩ =
      pull B Y w p ⟨f y, L v₁, L v₂⟩ :=
  pull_translated B Y w p g ⟨y, v₁, v₂⟩

/-- A family of evaluations descends uniquely to the vertical-pair
quotient precisely when it satisfies the frame-change law. -/
theorem descent_iff (F : P → Directions Y → ℝ) :
    (∃! w : VerticalPairs B Y → ℝ,
      ∀ (p : P) (t : Directions Y), pull B Y w p t = F p t) ↔
    ∀ (p : P) (g : G) (t : Directions Y),
      F (B.right p g) t = F p (push Y (fun y : Y.carrier => g • y) t) := by
  constructor
  · rintro ⟨w, hw, _⟩ p g t
    exact (hw (B.right p g) t).symm.trans
      ((pull_translated B Y w p g t).trans (hw p _))
  · intro h
    let w : VerticalPairs B Y → ℝ := by
      refine Quot.lift (fun a : P × Directions Y => F a.1 a.2) ?_
      intro a b hab
      obtain ⟨p, g, t, ha, hb⟩ := hab
      subst a
      subst b
      exact h p g t
    refine ⟨w, fun _ _ => rfl, ?_⟩
    intro w' hw'
    funext z
    refine Quot.inductionOn z ?_
    rintro ⟨p, t⟩
    exact hw' p t

/-- Smooth vertical evaluation in associated-bundle coordinates.
A moving vertical pair q admits a smooth local lift (p,v). The frame p,
the point of Y and BOTH tangent vectors in v may all vary.

In a principal trivialization supplied by B.trivializations, a local
section σ gives the lift (σ(s),v) of the vertical pair with coordinates
(s,v). A change of lift acts by the group action and its differential
on both vectors. Thus these are the local smooth parametrizations of
the associated vertical-pair bundle. Evaluating on a coordinate basis
recovers the coefficients of the vertical form, and conversely bilinear
evaluation is smooth in the coefficients and the two moving vectors.

The forward implication passes from lifts to locally represented pairs
by equality of germs. The reverse implication uses the quotient map
on an arbitrary smooth family of representatives. -/
theorem smooth_vertical_iff (w : VerticalPairs B Y → ℝ) :
    SmoothFiberKahler B Y w ↔
      (∀ p : P, Kahler Y (pull B Y w p)) ∧
      ∀ (D : Type) [NormedAddCommGroup D] [NormedSpace ℝ D]
        [FiniteDimensional ℝ D] (q : D → VerticalPairs B Y) (x : D),
        (∃ (p : D → P) (v : D → Directions Y),
          ContMDiffAt 𝓘(ℝ,D) 𝓘(ℝ,V) ∞ p x ∧ SmoothPairAt Y v x ∧
          ∀ᶠ t in 𝓝 x, q t = Quot.mk (PairRel B Y) (p t, v t)) →
        ContDiffAt ℝ ∞ (fun t => w (q t)) x := by
  constructor
  · intro h
    refine ⟨h.1, ?_⟩
    intro D _ _ _ q x hq
    obtain ⟨p, v, hp, hv, he⟩ := hq
    have hs := h.2 D p v x hp hv.1 hv.2
    refine hs.congr_of_eventuallyEq ?_
    refine he.mono ?_
    intro t ht
    simp only [pull, ht]
  · rintro ⟨hk, hs⟩
    refine ⟨hk, ?_⟩
    intro D _ _ _ p v x hp hc hv
    exact hs D (fun t => Quot.mk (PairRel B Y) (p t, v t)) x
      ⟨p, v, hp, ⟨hc, hv⟩, Filter.Eventually.of_forall (fun _ => rfl)⟩

/-- Full smooth descent. Smooth fiberwise Kähler forms correspond
exactly to families of Kähler forms satisfying the associated-bundle
transformation law and joint smoothness on arbitrary moving frames,
fiber points and tangent vectors. Neither model condition is required
for descent. -/
theorem smooth_descent_iff (F : P → Directions Y → ℝ) :
    (∃! w : {w : VerticalPairs B Y → ℝ // SmoothFiberKahler B Y w},
      ∀ (p : P) (t : Directions Y), pull B Y w.val p t = F p t) ↔
    (∀ p : P, Kahler Y (F p)) ∧
    (∀ (p : P) (g : G) (t : Directions Y),
      F (B.right p g) t = F p (push Y (fun y : Y.carrier => g • y) t)) ∧
    ∀ (D : Type) [NormedAddCommGroup D] [NormedSpace ℝ D]
      [FiniteDimensional ℝ D] (p : D → P) (v : D → Directions Y) (x : D),
      ContMDiffAt 𝓘(ℝ,D) 𝓘(ℝ,V) ∞ p x → SmoothPairAt Y v x →
      ContDiffAt ℝ ∞ (fun t => F (p t) (v t)) x := by
  constructor
  · rintro ⟨w, hw, _⟩
    have he : F = pull B Y w.val := by
      funext p t
      exact (hw p t).symm
    rw [he]
    refine ⟨w.property.1, pull_translated B Y w.val, ?_⟩
    intro D _ _ _ p v x hp hv
    exact w.property.2 D p v x hp hv.1 hv.2
  · rintro ⟨hk, hchange, hs⟩
    obtain ⟨w, hw, hu⟩ := (descent_iff B Y F).mpr hchange
    have he : F = pull B Y w := by
      funext p t
      exact (hw p t).symm
    have h : SmoothFiberKahler B Y w := by
      rw [he] at hk hs
      refine ⟨hk, ?_⟩
      intro D _ _ _ p v x hp hc hv
      exact hs D p v x hp ⟨hc, hv⟩
    refine ⟨⟨w, h⟩, hw, ?_⟩
    intro w' hw'
    exact Subtype.ext (hu w'.val hw')

end Forms

section AssociatedFiber

variable (B : Principal A X V G S P)

/-- The principal frames over s. -/
abbrev FrameAt (s : S) := {p : P // B.base p = s}

def translateFrame {s : S} (p : FrameAt B s) (g : G) : FrameAt B s :=
  ⟨B.right p.val g, (B.base_right p.val g).trans p.property⟩

/-- The unique group element satisfying pg = q. -/
def frameElement {s : S} (p q : FrameAt B s) : G :=
  Classical.choose (B.torsor p.val q.val (p.property.trans q.property.symm)).exists

theorem frameElement_spec {s : S} (p q : FrameAt B s) :
    B.right p.val (frameElement B p q) = q.val :=
  Classical.choose_spec (B.torsor p.val q.val (p.property.trans q.property.symm)).exists

theorem frameElement_eq {s : S} (p q : FrameAt B s) {g : G}
    (hg : B.right p.val g = q.val) : frameElement B p q = g :=
  (B.torsor p.val q.val (p.property.trans q.property.symm)).unique
    (frameElement_spec B p q) hg

variable (Y : ComplexManifold.{u}) [MulAction G Y.carrier]

/-- The associated-fiber relation [pg,y] = [p,gy]. -/
def pointRel (s : S) (a b : FrameAt B s × Y.carrier) : Prop :=
  ∃ g : G, B.right b.1.val g = a.1.val ∧ g • a.2 = b.2

abbrev AssociatedFiber (s : S) := Quot (pointRel B Y s)

/-- The coordinate of [q,y] in frame p is g • y where pg = q. -/
def frameCoordinate {s : S} (p : FrameAt B s) :
    AssociatedFiber B Y s → Y.carrier := by
  refine Quot.lift (fun a : FrameAt B s × Y.carrier =>
    frameElement B p a.1 • a.2) ?_
  intro a b hab
  obtain ⟨g, hg, hy⟩ := hab
  have he : frameElement B p a.1 = frameElement B p b.1 * g := by
    apply frameElement_eq
    rw [← B.right_mul, frameElement_spec B p b.1]
    exact hg
  change frameElement B p a.1 • a.2 = frameElement B p b.1 • b.2
  rw [he, mul_smul, hy]

/-- The canonical bijection φₚ sending y to [p,y]. -/
def phi {s : S} (p : FrameAt B s) : Y.carrier ≃ AssociatedFiber B Y s where
  toFun y := Quot.mk (pointRel B Y s) (p, y)
  invFun := frameCoordinate B Y p
  left_inv := by
    intro y
    change frameElement B p p • y = y
    rw [frameElement_eq B p p (B.right_one p.val), one_smul]
  right_inv := by
    intro x
    refine Quot.inductionOn x ?_
    rintro ⟨q, y⟩
    change Quot.mk (pointRel B Y s) (p, frameElement B p q • y) =
      Quot.mk (pointRel B Y s) (q, y)
    symm
    apply Quot.sound
    exact ⟨frameElement B p q, frameElement_spec B p q, rfl⟩

theorem phi_translate {s : S} (p : FrameAt B s) (g : G) (y : Y.carrier) :
    phi B Y (translateFrame B p g) y = phi B Y p (g • y) := by
  change Quot.mk (pointRel B Y s) (translateFrame B p g, y) =
    Quot.mk (pointRel B Y s) (p, g • y)
  apply Quot.sound
  exact ⟨g, rfl, rfl⟩

/-- The whole-fiber coordinate changes are the given group action. -/
theorem transition {s : S} (p q : FrameAt B s) :
    (fun y : Y.carrier => (phi B Y p).symm (phi B Y q y)) =
      (fun y : Y.carrier => frameElement B p q • y) := rfl

/-- The quotient defining vertical tangent pairs implements the
coordinate changes of the canonical fiber bijections. -/
theorem pull_in_frame (w : VerticalPairs B Y → ℝ) {s : S}
    (p q : FrameAt B s) (t : Directions Y) :
    pull B Y w q.val t = pull B Y w p.val
      (push Y (fun y : Y.carrier => (phi B Y p).symm (phi B Y q y)) t) := by
  rw [transition B Y p q]
  have h := pull_translated B Y w p.val (frameElement B p q) t
  rw [frameElement_spec B p q] at h
  exact h

/-- In every whole-fiber complex coordinate q, both directions of φₚ
are holomorphic and its differential pulls the fiber form back to ω_Y.
The underlying map and inverse are the equivalence phi. -/
def IsometricFrame (wY : Directions Y → ℝ) (w : VerticalPairs B Y → ℝ)
    {s : S} (p : FrameAt B s) : Prop :=
  pull B Y w p.val = wY ∧
    ∀ q : FrameAt B s,
      MDifferentiable 𝓘(ℂ,Y.model) 𝓘(ℂ,Y.model)
        (fun y : Y.carrier => (phi B Y q).symm (phi B Y p y)) ∧
      MDifferentiable 𝓘(ℂ,Y.model) 𝓘(ℂ,Y.model)
        (fun y : Y.carrier => (phi B Y p).symm (phi B Y q y)) ∧
      ∀ t : Directions Y,
        pull B Y w q.val
          (push Y (fun y : Y.carrier => (phi B Y q).symm (phi B Y p y)) t) = wY t

end AssociatedFiber

/-- The manifold chain rule applied to both tangent vectors. -/
private theorem push_left_inverse (Y : ComplexManifold.{u})
    (f k : Y.carrier → Y.carrier)
    (hf : MDifferentiable 𝓘(ℂ,Y.model) 𝓘(ℂ,Y.model) f)
    (hk : MDifferentiable 𝓘(ℂ,Y.model) 𝓘(ℂ,Y.model) k)
    (h : k ∘ f = id) (t : Directions Y) :
    push Y k (push Y f t) = t := by
  have hcomp : push Y k (push Y f t) = push Y (k ∘ f) t := by
    rcases t with ⟨x, v, w⟩
    simp only [push, Function.comp_apply, mfderiv_comp_apply x (hk (f x)) (hf x)]
    <;> rfl
  rw [hcomp, h]
  rcases t with ⟨x, v, w⟩
  simp [push, mfderiv_id]

/-- Li–Sheng, Definition 4.18.

The complex Lie group acts jointly holomorphically on the possibly
noncompact Kähler manifold Y. B is a smooth principal bundle over the
complex manifold S. Its associated vertical-pair quotient carries the
smooth fiberwise Kähler metric wX.

The metric branch uses Atlas420.Modeled, the inverse-pullback orbit
condition. The cohomology-class branch tests membership in the Kähler
representatives of the real cohomology class at every principal frame.
Neither reductivity nor preservation of the reference form by G is
assumed. -/
def IsGModeledOn
    [NormedSpace ℂ A] [IsScalarTower ℝ ℂ A]
    [NormedSpace ℂ X] [IsScalarTower ℝ ℂ X]
    [FiniteDimensional ℝ A] [FiniteDimensional ℝ X] [FiniteDimensional ℝ V]
    [T2Space G] [SecondCountableTopology G]
    [T2Space S] [SecondCountableTopology S]
    [T2Space P] [SecondCountableTopology P]
    [LieGroup 𝓘(ℂ,A) ∞ G] [IsManifold 𝓘(ℂ,X) ∞ S]
    [IsManifold 𝓘(ℝ,V) ∞ P]
    (B : Principal A X V G S P) (Y : ComplexManifold.{u})
    [MulAction G Y.carrier]
    (_holomorphic : MDifferentiable
      (ModelWithCorners.prod 𝓘(ℂ,A) 𝓘(ℂ,Y.model)) 𝓘(ℂ,Y.model)
      (fun z : G × Y.carrier => z.1 • z.2))
    (wY : {w : Directions Y → ℝ // Kahler Y w})
    (wX : {w : VerticalPairs B Y → ℝ // SmoothFiberKahler B Y w})
    (kind : ModelKind) : Prop :=
  match kind with
  | .metric => Modeled B Y wY.val wX.val
  | .cohomologyClass => ∀ p : P, pull B Y wX.val p ∈ kahlerClass Y wY.val

variable [NormedSpace ℂ A] [IsScalarTower ℝ ℂ A]
  [NormedSpace ℂ X] [IsScalarTower ℝ ℂ X]
  [FiniteDimensional ℝ A] [FiniteDimensional ℝ X] [FiniteDimensional ℝ V]
  [T2Space G] [SecondCountableTopology G]
  [T2Space S] [SecondCountableTopology S]
  [T2Space P] [SecondCountableTopology P]
  [LieGroup 𝓘(ℂ,A) ∞ G] [IsManifold 𝓘(ℂ,X) ∞ S]
  [IsManifold 𝓘(ℝ,V) ∞ P]
  (B : Principal A X V G S P) (Y : ComplexManifold.{u})
  [MulAction G Y.carrier]
  (hol : MDifferentiable
    (ModelWithCorners.prod 𝓘(ℂ,A) 𝓘(ℂ,Y.model)) 𝓘(ℂ,Y.model)
    (fun z : G × Y.carrier => z.1 • z.2))
  (wY : {w : Directions Y → ℝ // Kahler Y w})
  (wX : {w : VerticalPairs B Y → ℝ // SmoothFiberKahler B Y w})

/-- The orbit is exactly the range of g ↦ (g⁻¹)*ω_Y. One g works for
every tangent pair at a given frame. For the class condition the
primitive may depend on the frame and is global on Y. -/
theorem modeled_iff :
    (IsGModeledOn B Y hol wY wX .metric ↔
      ∀ p : P, pull B Y wX.val p ∈
        Set.range (fun (g : G) (t : Directions Y) =>
          wY.val (push Y (fun y => g⁻¹ • y) t))) ∧
    (IsGModeledOn B Y hol wY wX .cohomologyClass ↔
      ∀ p : P, ExactDifference Y (pull B Y wX.val p) wY.val) := by
  constructor
  · change Modeled B Y wY.val wX.val ↔ _
    constructor
    · intro h p
      obtain ⟨g, hg⟩ := h p
      exact ⟨g, funext fun t => (hg t).symm⟩
    · intro h p
      obtain ⟨g, hg⟩ := h p
      exact ⟨g, fun t => (congrFun hg t).symm⟩
  · change (∀ p : P, Kahler Y (pull B Y wX.val p) ∧
        ExactDifference Y (pull B Y wX.val p) wY.val) ↔ _
    constructor
    · intro h p
      exact (h p).2
    · intro h p
      exact ⟨wX.property.1 p, h p⟩

/-- The isometry assertion of Definition 4.18. Choose p over s using
a principal trivialization and take the orbit witness g at p. The
frame pg works by g* (g⁻¹)* ω_Y = ω_Y. Joint holomorphicity of the
action gives holomorphicity in both directions in every fiber chart. -/
theorem exists_isometric_frame
    (h : IsGModeledOn B Y hol wY wX .metric) (s : S) :
    ∃ p : FrameAt B s, IsometricFrame B Y wY.val wX.val p := by
  have hslice (a : G) : MDifferentiable 𝓘(ℂ,Y.model) 𝓘(ℂ,Y.model)
      (fun y : Y.carrier => a • y) := by
    have hc : MDifferentiable 𝓘(ℂ,Y.model) 𝓘(ℂ,A)
        (fun _ : Y.carrier => a) := mdifferentiable_const
    have hi : MDifferentiable 𝓘(ℂ,Y.model) 𝓘(ℂ,Y.model)
        (id : Y.carrier → Y.carrier) := mdifferentiable_id
    exact hol.comp (hc.prodMk hi)
  change Modeled B Y wY.val wX.val at h
  obtain ⟨U, _, hs, σ, _, hσ, _, _, _⟩ := B.trivializations s
  let p : FrameAt B s := ⟨σ s, hσ s hs⟩
  obtain ⟨g, hg⟩ := h p.val
  let q := translateFrame B p g
  have hq : pull B Y wX.val q.val = wY.val := by
    funext t
    change pull B Y wX.val (B.right p.val g) t = wY.val t
    rw [pull_translated B Y wX.val p.val g t, hg]
    apply congrArg wY.val
    refine push_left_inverse Y (fun y : Y.carrier => g • y)
      (fun y : Y.carrier => g⁻¹ • y) (hslice g) (hslice g⁻¹) ?_ t
    funext y
    exact inv_smul_smul g y
  refine ⟨q, ?_⟩
  unfold IsometricFrame
  refine ⟨hq, ?_⟩
  intro r
  refine ⟨?_, ?_, ?_⟩
  · rw [transition B Y r q]
    exact hslice (frameElement B r q)
  · rw [transition B Y q r]
    exact hslice (frameElement B q r)
  · intro t
    exact (pull_in_frame B Y wX.val r q t).symm.trans (congrFun hq t)

end NzLean.RelativelyKahlerFibrations.Definition418

end
