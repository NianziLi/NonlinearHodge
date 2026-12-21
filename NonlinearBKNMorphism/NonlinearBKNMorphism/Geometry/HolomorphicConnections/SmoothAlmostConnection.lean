import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic.Abel
import NonlinearBKNMorphism.Geometry.ComplexBundles.ComplexFiberBundle
import NonlinearBKNMorphism.Geometry.DolbeaultOperators.DolbeaultSplittingEquivalence

/-!
Li–Sheng, arXiv:2602.13838v3, §2, Definition 2.16, line 646.

The quotient exact sequence of Definition 2.3 is
  0 → T_{X/S} → TX^ℂ / conjugate(T_{X/S}) → f^*TS^ℂ → 0.
An almost connection splits its projection over f^*TS.

We use the complex fiber bundle of Definition 2.1. Its vertical complex
structure is defined on the kernel of the real manifold differential.
The lemmas below expose the smooth local products, both vertical graphs
and the induced quotient projection directly from these bundle data.

For the parent Theorem 1.16 (= 6.32), the geometry of arbitrary curve
families, the moduli spaces and the nonabelian Hodge comparison remain
separate problems.
-/

namespace NzLean.DifferentialGeometry.Definition216

noncomputable section

open Set TopologicalSpace
open NzLean.DifferentialGeometry.Bundle214
open NzLean.Foundations.Proposition26
open NzLean.ComplexGeometry.Definition21
open scoped Manifold ContDiff

universe u uX uS uY

variable {B V : Type u}
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
  [IsScalarTower ℝ ℂ B]

/-- In the imported convention the pair (r,t) represents (r+i t)/2.
The positive imaginary eigenspace inclusion sends b to (b,-ib). -/
def holomorphicInclusion : B →ₗ[ℂ] CVec B where
  toFun := incl10
  map_add' b d := by
    apply vec_ext
    · rfl
    · change -(Complex.I • (b + d)) = -(Complex.I • b) + -(Complex.I • d)
      rw [smul_add]
      abel
  map_smul' a b := by
    have ha : a = a.re • (1 : ℂ) + a.im • Complex.I := by
      apply Complex.ext <;> simp [smul_eq_mul]
    have act (t : B) : a • t = a.re • t + a.im • (Complex.I • t) := by
      calc
        a • t = (a.re • (1 : ℂ) + a.im • Complex.I) • t :=
          congrArg (fun c : ℂ => c • t) ha
        _ = _ := by rw [add_smul, smul_assoc, one_smul, smul_assoc]
    apply vec_ext
    · change a • b = a.re • b - a.im • (-(Complex.I • b))
      rw [smul_neg, sub_neg_eq_add, act b]
    · change -(Complex.I • (a • b)) =
        a.re • (-(Complex.I • b)) + a.im • b
      rw [smul_smul, mul_comm Complex.I a, mul_smul, act (Complex.I • b),
        smul_smul Complex.I Complex.I, Complex.I_mul_I, neg_one_smul,
        smul_neg, smul_neg]
      abel

theorem holomorphicInclusion_apply (b : B) :
    holomorphicInclusion b = vec b (-(Complex.I • b)) := rfl

variable [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {X : Type uX} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
  {S : Type uS} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  {Y : Type uY} [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]
  (P : ComplexFiberBundleOver B V X S Y)

/-- Unpack the imported SmoothTrivialization in both directions.
The entire inverse image of each base neighborhood is identified with
its product with the fixed typical fiber. The inverse also lies over
the specified base point. Both coordinate expressions are smooth. -/
theorem localProducts :
    Function.Surjective P.f ∧
    ContMDiff 𝓘(ℝ, B × V) 𝓘(ℝ, B) ∞ P.f ∧
    ∀ s : S, ∃ (U : Set S) (e : OpenPartialHomeomorph X (S × Y)),
      s ∈ U ∧ IsOpen U ∧
      e.source = P.f ⁻¹' U ∧
      e.target = U ×ˢ (Set.univ : Set Y) ∧
      (∀ x ∈ e.source, (e x).1 = P.f x) ∧
      (∀ q ∈ U, ∀ y : Y, P.f (e.symm (q, y)) = q) ∧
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
  refine ⟨P.surjective, P.smooth, ?_⟩
  intro s
  obtain ⟨U, e, hs, he⟩ := P.locallyTrivial s
  refine ⟨U, e, hs, he.open_base, he.source_eq, he.target_eq,
    he.over_base, ?_, he.forward_smooth, he.inverse_smooth⟩
  intro q hq y
  have h : (q, y) ∈ e.target := by
    rw [he.target_eq]
    exact ⟨hq, Set.mem_univ y⟩
  exact (he.over_base _ (e.symm.map_source h)).symm.trans
    (congrArg Prod.fst (e.right_inv h))

/-- The differential used throughout the quotient construction is the
real manifold differential of the actual bundle projection. -/
theorem differential_eq (x : X) :
    bundleD (B := B) (V := V) P.f x =
      (mfderiv 𝓘(ℝ, B × V) 𝓘(ℝ, B) P.f x).toLinearMap := rfl

/-- The imported vertical space consists precisely of the real tangent
vectors killed by Df, with a unique subtype representative. -/
theorem verticalKernel (x : X) (r : RealT B V x) :
    (∃! k : verticalSpace B V P.f x, k.val = r) ↔
      mfderiv 𝓘(ℝ, B × V) 𝓘(ℝ, B) P.f x r = 0 := by
  constructor
  · rintro ⟨k, hk, _⟩
    rw [← hk]
    exact k.property
  · intro hr
    refine ⟨⟨r, hr⟩, rfl, ?_⟩
    intro k hk
    exact Subtype.ext hk

/-- The relative complex structure of Definition 2.1 squares to minus
the identity, preserves smooth vertical germs and has involutive
positive imaginary eigendistribution. -/
theorem verticalComplexStructure :
    (∀ (x : X) (k : verticalSpace B V P.f x), P.J x (P.J x k) = -k) ∧
    SmoothVerticalEnd B V P.f P.J ∧
    BracketClosed B V (fun x : X => P.T10 x) :=
  ⟨P.square, P.smooth_J, P.integrable⟩

/-- Unfolding T10 and T01, including antiVertical, gives the two
oppositely signed graphs of J on the actual differential kernel.
Thus T10 represents (k-iJk)/2 and T01 represents (k+iJk)/2. -/
theorem verticalGraphs (x : X) (z : CVec (RealT B V x)) :
    (z ∈ P.T10 x ↔
      ∃ k : verticalSpace B V P.f x,
        z = vec k.val ((-(P.J x)) k).val) ∧
    (z ∈ P.T01 x ↔
      ∃ k : verticalSpace B V P.f x,
        z = vec k.val (P.J x k).val) :=
  ⟨Iff.rfl, Iff.rfl⟩

/-- The holomorphic tangent pulled back to x along f. -/
abbrev PullbackTS (x : X) := TangentSpace 𝓘(ℂ, B) (P.f x)

/-- The middle term of eq:quot_exact_seq at x. -/
abbrev RelativeQuotient (x : X) :=
  CVec (RealT B V x) ⧸ P.T01 x

/-- The quotient kills exactly the antiholomorphic graph (k,Jk). -/
theorem quotientZero_iff (x : X) (z : CVec (RealT B V x)) :
    (P.T01 x).mkQ z = 0 ↔
      ∃ k : verticalSpace B V P.f x, z = vec k.val (P.J x k).val := by
  have hk : z ∈ LinearMap.ker ((P.T01 x).mkQ) ↔ z ∈ P.T01 x := by
    rw [Submodule.ker_mkQ]
  exact hk.trans (verticalGraphs P x z).2

/-- Complex conjugation exchanges the two vertical summands. -/
theorem conjugation_on_pairs (x : X) (r t : RealT B V x) :
    barV (vec r t) = vec r (-t) ∧
    (vec r t ∈ P.T10 x ↔ vec r (-t) ∈ P.T01 x) :=
  ⟨rfl, P.conjugate_mem x (vec r t)⟩

/-- The complexification of the real differential descends through
T01 by the vertical decomposition of Definition 2.1. -/
def quotientToComplexBase (x : X) : RelativeQuotient P x →ₗ[ℂ] CVec B :=
  (P.T01 x).liftQ (cMap (bundleD (B := B) (V := V) P.f x)) (by
    intro a ha
    change cMap (bundleD (B := B) (V := V) P.f x) a = 0
    exact (P.vertical_decomposition x a).mpr
      ⟨0, (P.T10 x).zero_mem, a, ha, (zero_add a).symm⟩)

/-- The quotient projection composed with the quotient map is Df^ℂ. -/
theorem quotientToComplexBase_mk (x : X) (a : CVec (RealT B V x)) :
    quotientToComplexBase P x ((P.T01 x).mkQ a) =
      cMap (bundleD (B := B) (V := V) P.f x) a := rfl

/-- The kernel of the descended projection is the image of T10. -/
theorem quotientToComplexBase_zero_iff (x : X) (z : CVec (RealT B V x)) :
    quotientToComplexBase P x ((P.T01 x).mkQ z) = 0 ↔
      ∃ a ∈ P.T10 x, (P.T01 x).mkQ a = (P.T01 x).mkQ z := by
  constructor
  · intro h
    rw [quotientToComplexBase_mk] at h
    obtain ⟨a, ha, b, hb, he⟩ := (P.vertical_decomposition x z).mp h
    have hzero : (P.T01 x).mkQ b = 0 :=
      (quotientZero_iff P x b).mpr ((verticalGraphs P x b).2.mp hb)
    refine ⟨a, ha, ?_⟩
    rw [he, map_add, hzero, add_zero]
  · rintro ⟨a, ha, he⟩
    rw [← he, quotientToComplexBase_mk]
    exact (P.vertical_decomposition x a).mpr
      ⟨a, ha, 0, (P.T01 x).zero_mem, (add_zero a).symm⟩

/-- The restricted splitting equation in real tangent components. -/
theorem quotientToComplexBase_pair_iff (x : X) (r t : RealT B V x) (b : B) :
    quotientToComplexBase P x ((P.T01 x).mkQ (vec r t)) =
        holomorphicInclusion b ↔
      bundleD (B := B) (V := V) P.f x r = b ∧
      bundleD (B := B) (V := V) P.f x t = -(Complex.I • b) := by
  rw [quotientToComplexBase_mk, holomorphicInclusion_apply]
  change vec (bundleD (B := B) (V := V) P.f x r)
      (bundleD (B := B) (V := V) P.f x t) =
    vec b (-(Complex.I • b)) ↔ _
  constructor
  · intro h
    exact ⟨congrArg vr h, congrArg vi h⟩
  · rintro ⟨hr, ht⟩
    rw [hr, ht]

/-- Tangent coordinates obtained by differentiating the fixed chart
centered at p at the varying point x. -/
def chartVector (𝕜 : Type*) [NontriviallyNormedField 𝕜]
    (E : Type*) [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
    (p x : M) (v : TangentSpace 𝓘(𝕜, E) x) : E :=
  mfderiv 𝓘(𝕜, E) 𝓘(𝕜, E) (chartAt E p : M → E) x v

/-- Coordinates on the total space of the pullback f^*TS. -/
def inputCoordinates (p x : X) (b : PullbackTS P x) : (B × V) × B :=
  (chartAt (B × V) p x, chartVector ℂ B (P.f p) (P.f x) b)

/-- Smoothness into the quotient bundle is expressed by local smooth
representatives around every input. A local frame extending a frame of
the smooth subbundle T01 identifies the quotient projection with
forgetting the T01 coordinates. Setting these coordinates to zero gives
local smooth representatives of a smooth quotient map. Conversely the
smooth quotient projection sends any such representative to a smooth
map. The representatives may be chosen independently on neighborhoods.

L records the two real tangent vectors in ordinary tangent coordinates
on X. Its input uses the pulled-back holomorphic tangent chart of S. -/
def SmoothQuotientMap
    (s : (x : X) → PullbackTS P x →ₗ[ℂ] RelativeQuotient P x) : Prop :=
  ∀ (p : X) (v : PullbackTS P p),
    ∃ (W : Set ((B × V) × B))
      (L : (B × V) × B → (B × V) × (B × V)),
      IsOpen W ∧ inputCoordinates P p p v ∈ W ∧
      ContDiffOn ℝ ∞ L W ∧
      ∀ (x : X), x ∈ (chartAt (B × V) p).source →
        P.f x ∈ (chartAt B (P.f p)).source →
        ∀ b : PullbackTS P x, inputCoordinates P p x b ∈ W →
          ∃ r t : RealT B V x,
            s x b = (P.T01 x).mkQ (vec r t) ∧
            L (inputCoordinates P p x b) =
              (chartVector ℝ (B × V) p x r, chartVector ℝ (B × V) p x t)

/-- Li–Sheng, Definition 2.16. An almost connection is a smooth
complex-linear splitting of the quotient tangent sequence restricted
to the holomorphic summand f^*TS. The projection of each lifted vector
is its holomorphic inclusion in f^*TS^ℂ. The subsequent lifting and
curvature conditions are separate properties. -/
structure AlmostConnection (F : ComplexFiberBundleOver B V X S Y) where
  sectionMap : (x : X) → PullbackTS F x →ₗ[ℂ] RelativeQuotient F x
  rightInverse : ∀ (x : X) (b : PullbackTS F x),
    quotientToComplexBase F x (sectionMap x b) = holomorphicInclusion (B := B) b
  smooth : SmoothQuotientMap F sectionMap

/-- Every representative of the lift has the prescribed components
under the real manifold differential of f. -/
theorem AlmostConnection.onRepresentative (A : AlmostConnection P)
    (x : X) (b : B) (r t : RealT B V x)
    (h : A.sectionMap x b = (P.T01 x).mkQ (vec r t)) :
    (mfderiv 𝓘(ℝ, B × V) 𝓘(ℝ, B) P.f x r : B) = b ∧
    (mfderiv 𝓘(ℝ, B × V) 𝓘(ℝ, B) P.f x t : B) = -(Complex.I • b) := by
  have he := A.rightInverse x b
  rw [h] at he
  exact (quotientToComplexBase_pair_iff P x r t b).mp he

end

end NzLean.DifferentialGeometry.Definition216
