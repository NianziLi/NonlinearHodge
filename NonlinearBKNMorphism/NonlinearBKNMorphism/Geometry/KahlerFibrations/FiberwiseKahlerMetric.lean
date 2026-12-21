import NonlinearBKNMorphism.Geometry.ComplexBundles.ComplexFiberBundle

open TopologicalSpace Set
open NzLean.DifferentialGeometry.Bundle214
open NzLean.ComplexGeometry.Definition21
open scoped Manifold ContDiff

namespace NzLean.RelativelyKahlerFibrations.Definition42

/- Li–Sheng, arXiv:2602.13838v3, §4, Definition 4.2, line 1512.

The domain is Definition 2.1, line 398, and its preceding paragraph.
A complex fiber bundle consists of a smooth fiber bundle over a complex
manifold and an integrable complex structure on its real relative tangent
bundle. The paper identifies the relative holomorphic tangent bundle with
the positive imaginary eigenspace of the smooth endomorphism J.

We use the project's ComplexFiberBundleOver directly, with its finite
 dimensional Hausdorff second countable manifolds, smooth surjective
projection and common smooth typical fiber Y. The complex structure of
the fibers can vary with the base point. -/

universe u v w z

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

/-- The underlying smooth bundle of Definition 2.1, including the
common typical fiber and a trivialization around every base point. -/
theorem projectionLaws :
    Function.Surjective P.f ∧
    ContMDiff 𝓘(ℝ, B × V) 𝓘(ℝ, B) ∞ P.f ∧
    (∀ s : S, ∃ (U : Set S) (e : OpenPartialHomeomorph X (S × Y)),
      s ∈ U ∧ SmoothTrivialization (B := B) (V := V) P.f U e) :=
  ⟨P.surjective, P.smooth, P.locallyTrivial⟩

/-- Unpack the actual SmoothTrivialization from Lemma214, line 553.
Both maps are smooth on the full intersections of their domains with
the product coordinate patches. The source and target describe the
entire inverse image of U and the entire product with Y. -/
theorem smoothTrivialization_iff (U : Set S)
    (e : OpenPartialHomeomorph X (S × Y)) :
    SmoothTrivialization (B := B) (V := V) P.f U e ↔
      IsOpen U ∧
      e.source = P.f ⁻¹' U ∧
      e.target = U ×ˢ (Set.univ : Set Y) ∧
      (∀ x ∈ e.source, (e x).1 = P.f x) ∧
      (∀ (a : S) (b : Y),
        ContMDiffOn 𝓘(ℝ, B × V) 𝓘(ℝ, B × V) ∞
          (fun x : X => ((chartAt B a) ((e x).1), (chartAt V b) ((e x).2)))
          {x : X | x ∈ e.source ∧ (e x).1 ∈ (chartAt B a).source ∧
            (e x).2 ∈ (chartAt V b).source}) ∧
      (∀ (a : S) (b : Y),
        ContMDiffOn 𝓘(ℝ, B × V) 𝓘(ℝ, B × V) ∞
          (fun w : B × V => e.symm ((chartAt B a).symm w.1, (chartAt V b).symm w.2))
          {w : B × V | w.1 ∈ (chartAt B a).target ∧ w.2 ∈ (chartAt V b).target ∧
            ((chartAt B a).symm w.1, (chartAt V b).symm w.2) ∈ e.target}) := by
  constructor
  · intro h
    exact ⟨h.open_base, h.source_eq, h.target_eq, h.over_base,
      h.forward_smooth, h.inverse_smooth⟩
  · rintro ⟨hU, hs, ht, hf, hforward, hinverse⟩
    exact ⟨hU, hs, ht, hf, hforward, hinverse⟩

/-- The restriction of a bundle trivialization to the actual fiber.
The inverse is the parametrization obtained by fixing the base point. -/
theorem fiberCoordinates (U : Set S) (e : OpenPartialHomeomorph X (S × Y))
    (he : SmoothTrivialization (B := B) (V := V) P.f U e)
    (s : S) (hs : s ∈ U) :
    ∃ φ : {x : X // P.f x = s} ≃ Y,
      (∀ x, φ x = (e x.val).2) ∧
      (∀ y : Y, (φ.symm y).val = e.symm (s, y)) := by
  have ht (y : Y) : (s, y) ∈ e.target := by
    rw [he.target_eq]
    exact ⟨hs, Set.mem_univ y⟩
  have hf (y : Y) : P.f (e.symm (s, y)) = s := by
    have h := he.over_base _ (e.symm.map_source (ht y))
    exact h.symm.trans (congrArg Prod.fst (e.right_inv (ht y)))
  let φ : {x : X // P.f x = s} ≃ Y :=
    { toFun := fun x => (e x.val).2
      invFun := fun y => ⟨e.symm (s, y), hf y⟩
      left_inv := by
        intro x
        have hx : x.val ∈ e.source := by
          rw [he.source_eq]
          change P.f x.val ∈ U
          rw [x.property]
          exact hs
        have hp : (s, (e x.val).2) = e x.val :=
          Prod.ext ((he.over_base _ hx).trans x.property).symm rfl
        apply Subtype.ext
        exact (congrArg (fun t : S × Y => e.symm t) hp).trans (e.left_inv hx)
      right_inv := by
        intro y
        exact congrArg Prod.snd (e.right_inv (ht y)) }
  exact ⟨φ, fun _ => rfl, fun _ => rfl⟩

/-- The real relative tangent in the exact sequence preceding Definition
2.1 is the kernel of the real manifold differential. -/
theorem realVerticalTangent_iff (x : X)
    (v : TangentSpace 𝓘(ℝ, B × V) x) :
    (∃ r : verticalSpace B V P.f x, r.val = v) ↔
      mfderiv 𝓘(ℝ, B × V) 𝓘(ℝ, B) P.f x v = 0 := by
  constructor
  · intro h
    obtain ⟨r, hr⟩ := h
    rw [← hr]
    exact r.property
  · intro h
    exact ⟨⟨v, h⟩, rfl⟩

/-- In the imported complexification convention the graph (r,-Jr)
represents (r-iJr)/2, giving the relative positive imaginary eigenspace. -/
theorem verticalEigen10_iff (x : X) (t : ComplexTangent B V x) :
    t ∈ eigen10 (B := B) (V := V) P.f P.J P.square x ↔
      ∃ r : verticalSpace B V P.f x,
        t = vec r.val ((-(P.J x)) r).val := Iff.rfl

/-- The endomorphism squares to minus the identity, preserves smooth
vertical germs, and has involutive positive imaginary eigendistribution.
BracketIn tests the commutator on smooth scalar germs, as in the
integrability condition immediately preceding Definition 2.1. -/
theorem verticalComplexLaws :
    (∀ (x : X) (r : verticalSpace B V P.f x), P.J x (P.J x r) = -r) ∧
    (∀ (r : (y : X) → verticalSpace B V P.f y) (x : X),
      SmoothTangentAt B V (fun y : X => (r y).val) x →
      SmoothTangentAt B V (fun y : X => (P.J y (r y)).val) x) ∧
    (∀ (a b : (y : X) → eigen10 (B := B) (V := V) P.f P.J P.square y)
        (x : X),
      SmoothComplexAt B V (fun y : X => (a y).val) x →
      SmoothComplexAt B V (fun y : X => (b y).val) x →
      BracketIn B V (fun y : X => (a y).val) (fun y : X => (b y).val)
        x (eigen10 (B := B) (V := V) P.f P.J P.square x)) := by
  refine ⟨P.square, ?_⟩
  change SmoothVerticalEnd (B := B) (V := V) P.f P.J ∧
    BracketClosed (B := B) (V := V)
      (eigen10 (B := B) (V := V) P.f P.J P.square)
  exact ⟨P.smooth_J, P.integrable⟩

/-- Jointly smooth coefficients of a relative form in product coordinates.
The fiber coordinate differential D acts on ker(df). Its inverse there
is the differential of z ↦ e.symm (P.f x, (chartAt V b).symm z).
Indeed the projection of this parametrization is locally fixed.
Differentiating the two coordinate inverse identities gives the inverse
on vertical vectors because the base derivative vanishes on ker(df).
Thus the equation below expresses the form on all vertical arguments. -/
def SmoothProductCoefficients
    (wRel : (x : X) → verticalSpace B V P.f x →ₗ[ℝ]
      verticalSpace B V P.f x →ₗ[ℝ] ℝ)
    (U : Set S) (e : OpenPartialHomeomorph X (S × Y))
    (a : S) (b : Y) (A : B × V → (V →L[ℝ] V →L[ℝ] ℝ)) : Prop :=
  ∀ x : X, P.f x ∈ U → P.f x ∈ (chartAt B a).source →
    (e x).2 ∈ (chartAt V b).source →
      let p : B × V := ((chartAt B a) (P.f x), (chartAt V b) (e x).2)
      let D := mfderiv 𝓘(ℝ, B × V) 𝓘(ℝ, V)
        (fun t : X => (chartAt V b) (e t).2) x
      ContDiffAt ℝ ∞ A p ∧
        ∀ r t : verticalSpace B V P.f x,
          wRel x r t = A p (D r.val) (D t.val)

/-- A smooth real section of the relative (1,1)-forms. Alternation makes
the bilinear pairing a two-form. Simultaneous J-invariance characterizes
real forms of type (1,1). The coefficient function is jointly smooth in
the base and fiber variables in every smooth product trivialization. -/
structure SmoothRelativeOneOneForm where
  form : (x : X) → verticalSpace B V P.f x →ₗ[ℝ]
    verticalSpace B V P.f x →ₗ[ℝ] ℝ
  alternating : ∀ (x : X) (r : verticalSpace B V P.f x), form x r r = 0
  invariant : ∀ (x : X) (r t : verticalSpace B V P.f x),
    form x (P.J x r) (P.J x t) = form x r t
  smooth : ∀ (U : Set S) (e : OpenPartialHomeomorph X (S × Y)),
    SmoothTrivialization (B := B) (V := V) P.f U e →
      ∀ (a : S) (b : Y), ∃ A, SmoothProductCoefficients P form U e a b A

/-- Every fiber has a product neighborhood with smooth coefficient
representatives and the indicated identification with the typical fiber. -/
theorem existsProductCoefficients (wRel : SmoothRelativeOneOneForm P) (s : S) :
    ∃ (U : Set S) (e : OpenPartialHomeomorph X (S × Y)),
      s ∈ U ∧ SmoothTrivialization (B := B) (V := V) P.f U e ∧
      (∃ φ : {x : X // P.f x = s} ≃ Y,
        (∀ x, φ x = (e x.val).2) ∧
        (∀ y : Y, (φ.symm y).val = e.symm (s, y))) ∧
      ∀ (a : S) (b : Y), ∃ A,
        SmoothProductCoefficients P wRel.form U e a b A := by
  obtain ⟨U, e, hs, he⟩ := P.locallyTrivial s
  exact ⟨U, e, hs, he, fiberCoordinates P U e he s hs, wRel.smooth U e he⟩

/-- The restriction to the actual fiber over s is Kähler. Alternation
and type (1,1) are inherited from the relative form. Positivity follows
the paper's convention g(r,r) = ω(r,Jr). Fixing the base coordinate
restricts the smooth coefficients to the fiber. The cyclic sum of their
directional derivatives is the exterior derivative of this restriction
on three constant coordinate vectors. Only fiber directions enter it. -/
def IsKahlerOnFiber (wRel : SmoothRelativeOneOneForm P) (s : S) : Prop :=
  ∀ x : {p : X // P.f p = s},
    (∀ r : verticalSpace B V P.f x.val, r ≠ 0 →
      0 < wRel.form x.val r (P.J x.val r)) ∧
    ∀ (U : Set S) (e : OpenPartialHomeomorph X (S × Y)),
      SmoothTrivialization (B := B) (V := V) P.f U e → s ∈ U →
      ∀ (a : S) (b : Y), s ∈ (chartAt B a).source →
        (e x.val).2 ∈ (chartAt V b).source →
        ∀ A, SmoothProductCoefficients P wRel.form U e a b A →
          let F : V → (V →L[ℝ] V →L[ℝ] ℝ) :=
            fun y => A ((chartAt B a) s, y)
          let q : V := (chartAt V b) (e x.val).2
          ContDiffAt ℝ ∞ F q ∧
            ∀ i j k : V,
              (fderiv ℝ F q i) j k + (fderiv ℝ F q j) k i +
                (fderiv ℝ F q k) i j = 0

/-- Definition 4.2. A fiberwise Kähler metric on the complex fiber
bundle P is a smooth relative (1,1)-form whose restriction to every
fiber is a Kähler metric. This allows varying complex structures and
imposes closedness solely along the fibers. -/
structure FiberwiseKahlerMetric where
  omegaRel : SmoothRelativeOneOneForm P
  kahler : ∀ s : S, IsKahlerOnFiber P omegaRel s

end NzLean.RelativelyKahlerFibrations.Definition42