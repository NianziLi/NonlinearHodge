import NonlinearBKNMorphism.Geometry.Sections.FirstOrderComplex
import NonlinearBKNMorphism.Geometry.DolbeaultOperators.DolbeaultAffineSpace

/-!
# Quotient operators acting on sections

Li–Sheng, §2.2. The dbar operator and the almost connection are exactly
the smooth quotient splittings from the first paper. A vertical class in
the quotient has a unique representative in the (1,0) vertical space.
We apply this inverse to the difference of splittings, which makes the
answer independent of any chosen inducing connection.
-/

noncomputable section

namespace NonlinearBKNMorphism.Sections

open TopologicalSpace
open scoped Manifold ContDiff
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates

set_option maxHeartbeats 900000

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
  (u : SmoothSection B V P.f)

open ComplexFiberBundle.Geometry.DolbeaultOperators
open ComplexFiberBundle.Geometry.ComplexBundles.VerticalContraction

/-! ## The two descriptions of the quotient used in the first paper -/

theorem barred_eq (x : X) : barred (P.T10 x) = P.T01 x := by
  ext a
  change barV a ∈ P.T10 x ↔ _
  rw [P.conjugate_mem, barV_barV]

/-- Identify the quotient by the conjugate of T10 with the quotient by T01. -/
def identifyQuotient (x : X) : QuotientFiber P x →ₗ[ℂ] RelativeQuotient P x :=
  (barred (P.T10 x)).liftQ (P.T01 x).mkQ (by rw [Submodule.ker_mkQ, barred_eq])

theorem identifyQuotient_class (x : X) (a : ComplexTangent B V x) :
    identifyQuotient P x ((barred (P.T10 x)).mkQ a) = (P.T01 x).mkQ a := rfl

theorem identifyQuotient_proj (x : X) (q : QuotientFiber P x) :
    quotientToComplexBase P x (identifyQuotient P x q) = baseProjection P x q := by
  obtain ⟨a, rfl⟩ := (barred (P.T10 x)).mkQ_surjective q
  rfl

/-- The canonical inclusion of the relative tangent into the quotient. -/
def includeVertical (x : X) : P.T10 x →ₗ[ℂ] RelativeQuotient P x :=
  (P.T01 x).mkQ.comp (P.T10 x).subtype

theorem includeVertical_injective (x : X) : Function.Injective (includeVertical P x) := by
  intro a b h
  have hv := (quotient_eq_iff (P.T01 x) a.val b.val).mp h
  exact Subtype.ext (sub_eq_zero.mp
    (P.intersection_zero x _ ((P.T10 x).sub_mem a.property b.property) hv))

theorem includeVertical_zero (x : X) (a : P.T10 x) :
    quotientToComplexBase P x (includeVertical P x a) = 0 :=
  (P.vertical_decomposition x a.val).mpr
    ⟨a.val, a.property, 0, (P.T01 x).zero_mem, (add_zero _).symm⟩

/-- Exactness at the middle term, as a linear equivalence. -/
def verticalKernelEquiv (x : X) :
    P.T10 x ≃ₗ[ℂ] LinearMap.ker (quotientToComplexBase P x) :=
  LinearEquiv.ofBijective
    ((includeVertical P x).codRestrict (LinearMap.ker (quotientToComplexBase P x))
      (includeVertical_zero P x)) (by
      constructor
      · intro a b h
        exact includeVertical_injective P x (congrArg Subtype.val h)
      · rintro ⟨q, hq⟩
        obtain ⟨a, rfl⟩ := (P.T01 x).mkQ_surjective q
        obtain ⟨t, ht, htq⟩ := (quotientToComplexBase_zero_iff P x a).mp hq
        exact ⟨⟨t, ht⟩, Subtype.ext htq⟩)

/-- Lift a vertical-valued quotient map back to T10. -/
def recoverVertical {A : Type*} [AddCommGroup A] [Module ℂ A] (x : X)
    (F : A →ₗ[ℂ] RelativeQuotient P x)
    (h : ∀ a, quotientToComplexBase P x (F a) = 0) : A →ₗ[ℂ] P.T10 x :=
  (verticalKernelEquiv P x).symm.toLinearMap.comp (F.codRestrict _ h)

theorem include_recover {A : Type*} [AddCommGroup A] [Module ℂ A] (x : X)
    (F : A →ₗ[ℂ] RelativeQuotient P x)
    (h : ∀ a, quotientToComplexBase P x (F a) = 0) (a : A) :
    includeVertical P x (recoverVertical P x F h a) = F a :=
  congrArg Subtype.val ((verticalKernelEquiv P x).apply_symm_apply ⟨F a, h a⟩)

/-- Projection to the relative (1,0) tangent along the (0,1) vertical space. -/
def project10 (x : X) : verticalC P x →ₗ[ℂ] P.T10 x :=
  recoverVertical P x ((P.T01 x).mkQ.comp (verticalC P x).subtype) (fun a => a.property)

theorem project10_class (x : X) (a : verticalC P x) :
    includeVertical P x (project10 P x a) = (P.T01 x).mkQ a.val :=
  include_recover P x ((P.T01 x).mkQ.comp (verticalC P x).subtype) (fun t => t.property) a

theorem project10_remainder (x : X) (a : verticalC P x) :
    a.val - (project10 P x a).val ∈ P.T01 x :=
  (quotient_eq_iff (P.T01 x) _ _).mp (project10_class P x a).symm

/-! ## First-order operators -/

/-- The dbar splitting written in the quotient used by almost connections. -/
def dbarLift (D : QuotientDbar P) (x : X) : antiSpace B →ₗ[ℂ] RelativeQuotient P x :=
  (identifyQuotient P x).comp (D.val x)

theorem dbarLift_right (D : QuotientDbar P) (x : X) (a : antiSpace B) :
    quotientToComplexBase P x (dbarLift P D x a) = a.val := by
  obtain ⟨_, hid⟩ := D.property.2 x
  exact (identifyQuotient_proj P x (D.val x a)).trans
    (congrArg (fun b : antiSpace B => b.val) (LinearMap.congr_fun hid a))

def sectionClass (s : S) : CVec B →ₗ[ℂ] RelativeQuotient P (u.map s) :=
  (P.T01 (u.map s)).mkQ.comp (cMap (du u s))

theorem sectionClass_right (s : S) (a : CVec B) :
    quotientToComplexBase P (u.map s) (sectionClass P u s a) = a :=
  du_complex_right P u s a

/-- Definition 2.5, as an actual T10-valued form. -/
def dbar (D : QuotientDbar P) (s : S) : antiSpace B →ₗ[ℂ] P.T10 (u.map s) :=
  recoverVertical P (u.map s)
    ((sectionClass P u s).comp (antiSpace B).subtype - dbarLift P D (u.map s))
    (fun a => by rw [LinearMap.sub_apply, LinearMap.comp_apply, map_sub,
      sectionClass_right, dbarLift_right, Submodule.subtype_apply, sub_self])

theorem dbar_class (D : QuotientDbar P) (s : S) (a : antiSpace B) :
    includeVertical P (u.map s) (dbar P u D s a) =
      sectionClass P u s a.val - dbarLift P D (u.map s) a := by
  unfold dbar
  rw [include_recover]
  rfl

/-- In manifold tangent coordinates the pulled-back base tangent is B. -/
def almostLift (A : AlmostConnection P) (x : X) : B →ₗ[ℂ] RelativeQuotient P x :=
  A.sectionMap x

theorem almostLift_right (A : AlmostConnection P) (x : X) (b : B) :
    quotientToComplexBase P x (almostLift P A x b) = holomorphicInclusion b :=
  A.rightInverse x b

/-- Definition 2.7. The almost connection acts on the other type. -/
def partialOp (A : AlmostConnection P) (s : S) : B →ₗ[ℂ] P.T10 (u.map s) :=
  recoverVertical P (u.map s)
    ((sectionClass P u s).comp holomorphicInclusion - almostLift P A (u.map s))
    (fun b => by rw [LinearMap.sub_apply, LinearMap.comp_apply, map_sub,
      sectionClass_right, almostLift_right, sub_self])

theorem partialOp_class (A : AlmostConnection P) (s : S) (b : B) :
    includeVertical P (u.map s) (partialOp P u A s b) =
      sectionClass P u s (incl10 b) - A.sectionMap (u.map s) b := by
  unfold partialOp
  rw [include_recover]
  rfl

/-- The first paper's quotient splitting agrees with projection from
every inducing (0,1) lift, even if the representative is only local. -/
theorem dbar_of_representative (D : QuotientDbar P) (s : S) (a : antiSpace B)
    (z : ComplexTangent B V (u.map s))
    (hz : (P.T01 (u.map s)).mkQ z = dbarLift P D (u.map s) a) :
    (dbar P u D s a).val - (cMap (du u s) a.val - z) ∈ P.T01 (u.map s) := by
  apply (quotient_eq_iff _ _ _).mp
  rw [map_sub, hz]
  exact dbar_class P u D s a

theorem partialOp_of_representative (A : AlmostConnection P) (s : S) (b : B)
    (z : ComplexTangent B V (u.map s))
    (hz : (P.T01 (u.map s)).mkQ z = A.sectionMap (u.map s) b) :
    (partialOp P u A s b).val - (cMap (du u s) (incl10 b) - z) ∈ P.T01 (u.map s) := by
  apply (quotient_eq_iff _ _ _).mp
  rw [map_sub, hz]
  exact partialOp_class P u A s b

theorem dbar_eq_project10 (D : QuotientDbar P) (H : ComplexConnection P)
    (h : ∀ x (a : antiSpace B), (P.T01 x).mkQ (H.lift x a.val) = dbarLift P D x a)
    (s : S) :
    dbar P u D s = (project10 P (u.map s)).comp (covariant01 P u H s) := by
  ext a : 1
  apply includeVertical_injective P (u.map s)
  rw [LinearMap.comp_apply, project10_class, covariant01_apply, map_sub, h]
  exact dbar_class P u D s a

theorem partialOp_eq_project10 (A : AlmostConnection P) (H : ComplexConnection P)
    (h : ∀ x b, (P.T01 x).mkQ (H.lift x (incl10 b)) = A.sectionMap x b)
    (s : S) :
    partialOp P u A s = (project10 P (u.map s)).comp (covariant10 P u H s) := by
  ext b : 1
  apply includeVertical_injective P (u.map s)
  rw [LinearMap.comp_apply, project10_class, covariant10_apply, map_sub, h]
  exact partialOp_class P u A s b

/-! ## Affine dependence on the operator -/

/-- Definition of the displacement by the intrinsic quotient splitting. -/
def partialDifference (A A₀ : AlmostConnection P) (x : X) : B →ₗ[ℂ] P.T10 x :=
  recoverVertical P x (almostLift P A x - almostLift P A₀ x) (fun b => by
    rw [LinearMap.sub_apply, map_sub, almostLift_right, almostLift_right, sub_self])

theorem partialDifference_class (A A₀ : AlmostConnection P) (x : X) (b : B) :
    includeVertical P x (partialDifference P A A₀ x b) = A.sectionMap x b - A₀.sectionMap x b := by
  unfold partialDifference
  rw [include_recover]
  rfl

/-- Lemma 2.8, (1,0) part. -/
theorem partialOp_affine (A A₀ : AlmostConnection P) (s : S) :
    partialOp P u A s - partialOp P u A₀ s = -(partialDifference P A A₀ (u.map s)) := by
  apply LinearMap.ext
  intro b
  apply includeVertical_injective P (u.map s)
  rw [LinearMap.sub_apply, LinearMap.neg_apply, map_sub, map_neg, partialOp_class,
    partialOp_class, partialDifference_class]
  abel

/-- The unique smooth tensor translating D₀ to D in the affine space of
the first paper, whose contraction is the pointwise difference of the lifts. -/
def dbarDifference (D D₀ : QuotientDbar P) : ↥(tensorSections P) :=
  Classical.choose (uniqueTensorTranslation P D₀ D).exists

theorem dbarDifference_spec (D D₀ : QuotientDbar P) :
    tensorTranslate P (dbarDifference P D D₀) D₀ = D :=
  Classical.choose_spec (uniqueTensorTranslation P D₀ D).exists

def dbarDifferenceMap (D D₀ : QuotientDbar P) (x : X) : antiSpace B →ₗ[ℂ] P.T10 x :=
  contractTensor ((dbarDifference P D D₀).val x)

theorem dbarDifference_class (D D₀ : QuotientDbar P) (x : X) (a : antiSpace B) :
    includeVertical P x (dbarDifferenceMap P D D₀ x a) =
      dbarLift P D x a - dbarLift P D₀ x a := by
  have he := congrArg (fun F : QuotientDbar P => F.val x a) (dbarDifference_spec P D D₀)
  change D₀.val x a + verticalInclusion P x
    (contractTensor ((dbarDifference P D D₀).val x) a) = D.val x a at he
  change _ = identifyQuotient P x (D.val x a) - identifyQuotient P x (D₀.val x a)
  rw [← he, map_add, add_sub_cancel_left]
  rfl

/-- Lemma 2.8, (0,1) part, with the displacement a smooth tensor in the
actual affine space of the first paper. -/
theorem dbar_affine (D D₀ : QuotientDbar P) (s : S) :
    dbar P u D s - dbar P u D₀ s =
      -(dbarDifferenceMap P D D₀ (u.map s)) := by
  apply LinearMap.ext
  intro a
  apply includeVertical_injective P (u.map s)
  rw [LinearMap.sub_apply, LinearMap.neg_apply, map_sub, map_neg, dbar_class, dbar_class,
    dbarDifference_class]
  abel

/-- Lemma 2.8 for both types of connection. -/
theorem section_affine (D D₀ : QuotientDbar P) (A A₀ : AlmostConnection P) :
    (∀ s : S, dbar P u D s - dbar P u D₀ s =
      -(dbarDifferenceMap P D D₀ (u.map s))) ∧
    (∀ s : S, partialOp P u A s - partialOp P u A₀ s =
      -(partialDifference P A A₀ (u.map s))) :=
  ⟨dbar_affine P u D D₀, partialOp_affine P u A A₀⟩

end NonlinearBKNMorphism.Sections
