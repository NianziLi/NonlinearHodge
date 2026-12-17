import ComplexFiberBundle.Geometry.ComplexBundles.IsotrivialComplexStructure

/- Li–Sheng, arXiv:2602.13838v3, §6, Definition 6.2, following
   Lemma 6.1. We use the equivalent real description of a twisting map.
   The relative tangent fibers are the kernels of the real manifold
   differential of the smooth bundle projection.

   The parent Theorem 1.16 (= 6.32) still requires the moduli spaces
   for an arbitrary curve family and the nonabelian Hodge comparison. -/

namespace NzLean.VariationNonabelianHodgeStructure.Definition62

open scoped Manifold ContDiff
open NzLean.ComplexGeometry.Lemma22

universe u

variable (E F V X S Y : Type u)
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V]
  [TopologicalSpace X] [ChartedSpace E X]
  [TopologicalSpace S] [ChartedSpace F S]
  [TopologicalSpace Y] [ChartedSpace V Y]

/-- The smooth fiber bundle over the complex manifold S at the start
    of §6. Its typical fiber Y carries only a smooth manifold atlas.
    The same charts on S describe its underlying real manifold. -/
structure SmoothFamily [IsScalarTower ℝ ℂ F] [IsScalarTower ℝ ℂ V]
    [IsManifold 𝓘(ℝ,E) ∞ X] [IsManifold 𝓘(ℂ,F) ∞ S]
    [IsManifold 𝓘(ℝ,F) ∞ S] [IsManifold 𝓘(ℝ,V) ∞ Y] where
  f : X → S
  smooth : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ f
  products : ∀ s : S, ∃ a : NzLean.ComplexGeometry.Lemma22.Frame E F V Y f,
    IsOpen a.base ∧ s ∈ a.base

variable {E F V X S Y}
  [IsScalarTower ℝ ℂ F] [IsScalarTower ℝ ℂ V]
  [IsManifold 𝓘(ℝ,E) ∞ X] [IsManifold 𝓘(ℂ,F) ∞ S]
  [IsManifold 𝓘(ℝ,F) ∞ S] [IsManifold 𝓘(ℝ,V) ∞ Y]

/-- Unpack the imported FullUnitaryFrame used by Lemma22.Frame.
    These data are exactly smooth local product trivializations over
    open neighborhoods in S. Both directions are jointly smooth in
    the base and fiber variables. Conversely every such collection
    gives the required family, without any metric or holomorphic
    condition on the product coordinates. -/
theorem smoothFamily_iff (f : X → S) :
    (∃ q : SmoothFamily E F V X S Y, q.f = f) ↔
      ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ f ∧
      ∀ s : S, ∃ (U : Set S) (e : OpenPartialHomeomorph X (S × Y)),
        IsOpen U ∧ s ∈ U ∧
        (∀ x : X, x ∈ e.source ↔ f x ∈ U) ∧
        (∀ p : S × Y, p ∈ e.target ↔ p.1 ∈ U) ∧
        (∀ x ∈ e.source, (e x).1 = f x) ∧
        ContMDiffOn 𝓘(ℝ,E) (ModelWithCorners.prod 𝓘(ℝ,F) 𝓘(ℝ,V)) ∞
          e e.source ∧
        ContMDiffOn (ModelWithCorners.prod 𝓘(ℝ,F) 𝓘(ℝ,V)) 𝓘(ℝ,E) ∞
          e.symm e.target := by
  constructor
  · rintro ⟨q, rfl⟩
    refine ⟨q.smooth, ?_⟩
    intro s
    obtain ⟨a, ho, hs⟩ := q.products s
    exact ⟨a.base, a.map, ho, hs, a.source_iff, a.target_iff,
      a.over, a.smooth, a.inverse_smooth⟩
  · rintro ⟨hf, h⟩
    refine ⟨⟨f, hf, ?_⟩, rfl⟩
    intro s
    obtain ⟨U, e, ho, hs, hsrc, htgt, hover, he, hinv⟩ := h s
    exact ⟨⟨e, U, hsrc, htgt, hover, he, hinv⟩, ho, hs⟩

variable (q : SmoothFamily E F V X S Y)

/-- Smoothness on the relative tangent bundle tested on smooth
    parametrizations. The differential of the fixed chart centered at
    g p supplies ambient tangent coordinates near p. -/
def SmoothVerticalMap
    (L : ∀ x : X, vertical E F q.f x → vertical E F q.f x) : Prop :=
  ∀ (P : Type u) [NormedAddCommGroup P] [NormedSpace ℝ P]
      (g : P → X) (v : ∀ t : P, vertical E F q.f (g t)) (p : P),
    let D : P → (E →L[ℝ] E) := fun t =>
      realD 𝓘(ℝ,E) 𝓘(ℝ,E) (fun x : X => chartAt E (g p) x) (g t)
    ContMDiffAt 𝓘(ℝ,P) 𝓘(ℝ,E) ∞ g p →
    ContMDiffAt 𝓘(ℝ,P) 𝓘(ℝ,E) ∞ (fun t => D t (v t).val) p →
    ContMDiffAt 𝓘(ℝ,P) 𝓘(ℝ,E) ∞
      (fun t => D t (L (g t) (v t)).val) p

/-- Integrability is witnessed by a complex manifold atlas on the
    actual fiber. The real differential of its inclusion identifies
    multiplication by I with the given vertical endomorphism. -/
def IntegrableOnFiber (J : VerticalEnd E F q.f) (s : S) : Prop :=
  let Z : Type u := {x : X // q.f x = s}
  let i : Z → X := Subtype.val
  ∃ c : ChartedSpace V Z,
    letI : ChartedSpace V Z := c
    IsManifold 𝓘(ℂ,V) ∞ Z ∧
    ContMDiff 𝓘(ℝ,V) 𝓘(ℝ,E) ∞ i ∧
    ∀ z : Z, ∃ d : V ≃L[ℝ] vertical E F q.f (i z),
      (∀ w : V, (d w).val = realD 𝓘(ℝ,V) 𝓘(ℝ,E) i z w) ∧
      ∀ w : V, d (Complex.I • w) = J (i z) (d w)

/-- A smooth integrable fiberwise complex structure on the common
    real relative tangent bundle. -/
structure FiberwiseComplexStructure where
  J : VerticalEnd E F q.f
  square : ∀ (x : X) (v : vertical E F q.f x), J x (J x v) = -v
  smooth : SmoothVerticalMap q (fun x v => J x v)
  integrable : ∀ s : S, IntegrableOnFiber q J s

variable {q}

/-- In the real representation of the complex tangent fibers, scalar
    multiplication by z is the real part times the identity plus the
    imaginary part times J. Intertwining J is exactly complex linearity
    in this representation, as in Lemma 6.1. -/
theorem intertwining_iff_complex_linearity
    (A B : FiberwiseComplexStructure q)
    (b : ∀ x : X, vertical E F q.f x ≃L[ℝ] vertical E F q.f x) :
    (∀ (x : X) (v : vertical E F q.f x),
      b x (A.J x v) = B.J x (b x v)) ↔
    (∀ (x : X) (z : ℂ) (v : vertical E F q.f x),
      b x (z.re • v + z.im • A.J x v) =
        z.re • b x v + z.im • B.J x (b x v)) := by
  constructor
  · intro h x z v
    rw [map_add, map_smul, map_smul, h x v]
  · intro h x v
    simpa only [Complex.I_re, Complex.I_im, zero_smul, one_smul, zero_add]
      using h x Complex.I v

/-- Definition 6.2. A twisting map from A to B is a smooth real
    vector bundle isomorphism over the identity of X intertwining
    the two complex structures. Its forward and inverse maps act on
    the vertical tangent fibers of the same smooth projection. -/
structure RelativeTwistingMap (A B : FiberwiseComplexStructure q) where
  toReal : ∀ x : X, vertical E F q.f x ≃L[ℝ] vertical E F q.f x
  smooth : SmoothVerticalMap q (fun x v => toReal x v)
  smoothInverse : SmoothVerticalMap q (fun x v => (toReal x).symm v)
  intertwines : ∀ (x : X) (v : vertical E F q.f x),
    toReal x (A.J x v) = B.J x (toReal x v)

/-- Effectiveness in Definition 6.2. Equality of the two complex
    structures is global. In that case the twisting map must be the
    identity. In the distinct case their difference must be a nonzero
    endomorphism at every point of X. -/
def RelativeTwistingMap.Effective {A B : FiberwiseComplexStructure q}
    (β : RelativeTwistingMap A B) : Prop :=
  (A.J = B.J ∧ ∀ (x : X) (v : vertical E F q.f x), β.toReal x v = v) ∨
  (A.J ≠ B.J ∧ ∀ x : X, A.J x - B.J x ≠ 0)

end NzLean.VariationNonabelianHodgeStructure.Definition62