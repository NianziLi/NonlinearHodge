import NonlinearBKNMorphism.Geometry.ComplexBundles.ComplexFiberBundle
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

/-!
# First derivatives of sections

Li–Sheng, arXiv:2607.13450, §2.1. The differential of a section is
the real manifold derivative. We express the smoothness of an Ehresmann
splitting by smoothness of the associated vertical projector on TX.
-/

noncomputable section
namespace NonlinearBKNMorphism.Sections

open TopologicalSpace
open scoped Manifold ContDiff
open NzLean.DifferentialGeometry.Bundle214
open NzLean.ComplexGeometry.Definition21

universe u v w z

section Real

variable (B V : Type u)
  [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {X : Type v} [TopologicalSpace X] [ChartedSpace (B × V) X]
  {S : Type w} [TopologicalSpace S] [ChartedSpace B S]
  (f : X → S)

/-- A smooth right inverse of the bundle projection. -/
structure SmoothSection where
  map : S → X
  smooth : ContMDiff 𝓘(ℝ, B) 𝓘(ℝ, B × V) ∞ map
  right : ∀ s, f (map s) = s

/-- An Ehresmann connection. We use the canonical identification of the
tangent space at `f x` with the model in Mathlib's definition of tangent space. -/
structure RealConnection [IsManifold 𝓘(ℝ, B × V) ∞ X] where
  smoothProjection : ContMDiff 𝓘(ℝ, B × V) 𝓘(ℝ, B) ∞ f
  lift : (x : X) → B →ₗ[ℝ] RealT B V x
  right : ∀ x b, bundleD (B := B) (V := V) f x (lift x b) = b
  smooth : ContMDiff (𝓘(ℝ, B × V).prod 𝓘(ℝ, B × V))
    (𝓘(ℝ, B × V).prod 𝓘(ℝ, B × V)) ∞
    (fun p : TangentBundle 𝓘(ℝ, B × V) X =>
      (⟨p.1, p.2 - lift p.1 (bundleD (B := B) (V := V) f p.1 p.2)⟩ :
        TangentBundle 𝓘(ℝ, B × V) X))

variable {B V f} (u : SmoothSection B V f)

/-- The actual differential of the section in the pullback tangent bundle. -/
def du (s : S) : B →ₗ[ℝ] RealT B V (u.map s) :=
  (mfderiv 𝓘(ℝ, B) 𝓘(ℝ, B × V) u.map s).toLinearMap

/-- The section splits the pulled-back tangent sequence. -/
theorem du_right (hf : ContMDiff 𝓘(ℝ, B × V) 𝓘(ℝ, B) ∞ f) (s : S) (b : B) :
    bundleD (B := B) (V := V) f (u.map s) (du u s b) = b := by
  have he : f ∘ u.map = id := funext u.right
  have hc := mfderiv_comp s ((hf _).mdifferentiableAt (by simp))
    ((u.smooth _).mdifferentiableAt (by simp))
  have hi : mfderiv 𝓘(ℝ, B) 𝓘(ℝ, B) (f ∘ u.map) s =
      ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, B) s) := by
    rw [he]
    exact mfderiv_id
  exact DFunLike.congr_fun (hc.symm.trans hi) b

variable [IsManifold 𝓘(ℝ, B × V) ∞ X] (H : RealConnection B V f)

/-- The vertical projection determined by the splitting. -/
def verticalProjection (x : X) : RealT B V x →ₗ[ℝ] verticalSpace B V f x :=
  (LinearMap.id - (H.lift x).comp (bundleD (B := B) (V := V) f x)).codRestrict
    (verticalSpace B V f x) (fun a => by
      change bundleD (B := B) (V := V) f x
        (a - H.lift x (bundleD (B := B) (V := V) f x a)) = 0
      rw [map_sub, H.right, sub_self])

theorem verticalProjection_vertical (x : X) (v : verticalSpace B V f x) :
    verticalProjection H x v.val = v := by
  apply Subtype.ext
  change v.val - H.lift x (bundleD (B := B) (V := V) f x v.val) = v.val
  rw [show bundleD (B := B) (V := V) f x v.val = 0 from v.property, map_zero, sub_zero]

theorem verticalProjection_horizontal (x : X) (b : B) :
    verticalProjection H x (H.lift x b) = 0 := by
  apply Subtype.ext
  change H.lift x b - H.lift x (bundleD (B := B) (V := V) f x (H.lift x b)) = 0
  rw [H.right, sub_self]

/-- Definition 2.1. A genuinely vertical-valued one-form along the section. -/
def realDerivative (s : S) : B →ₗ[ℝ] verticalSpace B V f (u.map s) :=
  (verticalProjection H (u.map s)).comp (du u s)

/-- Equation (2.2), obtained by differentiating the section equation. -/
theorem realDerivative_apply (s : S) (b : B) :
    (realDerivative u H s b).val = du u s b - H.lift (u.map s) b := by
  change du u s b - H.lift (u.map s)
    (bundleD (B := B) (V := V) f (u.map s) (du u s b)) = _
  rw [du_right u H.smoothProjection]

/-- Smoothness in the ambient tangent bundle, with verticality encoded
by the codomain of `realDerivative`. -/
theorem smooth_realDerivative [IsManifold 𝓘(ℝ, B) ∞ S] :
    ContMDiff (𝓘(ℝ, B).prod 𝓘(ℝ, B))
      (𝓘(ℝ, B × V).prod 𝓘(ℝ, B × V)) ∞
      (fun p : TangentBundle 𝓘(ℝ, B) S =>
        (⟨u.map p.1, (realDerivative u H p.1 p.2).val⟩ :
          TangentBundle 𝓘(ℝ, B × V) X)) :=
  H.smooth.comp (u.smooth.contMDiff_tangentMap (m := ∞) (by simp))

/-- Flatness of this section, with no curvature assumption on H. -/
def IsFlat : Prop := ∀ s, realDerivative u H s = 0

theorem isFlat_iff :
    IsFlat u H ↔ ∀ s b, du u s b = H.lift (u.map s) b := by
  constructor
  · intro h s b
    apply sub_eq_zero.mp
    rw [← realDerivative_apply, h s]
    rfl
  · intro h s
    apply LinearMap.ext
    intro b
    apply Subtype.ext
    rw [realDerivative_apply, h, sub_self]
    rfl

/-- Along every base curve, the velocity defect is exactly evaluation
of the covariant derivative. This also applies to arbitrary differentiable
curves at individual times. -/
theorem curveDerivative (γ : ℝ → S) (t : ℝ)
    (hγ : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ, B) γ t) :
    (show RealT B V (u.map (γ t)) from
      mfderiv 𝓘(ℝ) 𝓘(ℝ, B × V) (u.map ∘ γ) t (1 : ℝ)) -
      H.lift (u.map (γ t)) (mfderiv 𝓘(ℝ) 𝓘(ℝ, B) γ t (1 : ℝ)) =
    (realDerivative u H (γ t) (mfderiv 𝓘(ℝ) 𝓘(ℝ, B) γ t (1 : ℝ))).val := by
  have he := mfderiv_comp t ((u.smooth _).mdifferentiableAt (by simp)) hγ
  exact (congrArg (fun a : RealT B V (u.map (γ t)) =>
    a - H.lift (u.map (γ t)) (mfderiv 𝓘(ℝ) 𝓘(ℝ, B) γ t (1 : ℝ)))
    (DFunLike.congr_fun he (1 : ℝ))).trans (realDerivative_apply u H _ _).symm

end Real

section Complex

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
  (u : SmoothSection B V P.f) (H : RealConnection B V P.f)

/-- The complex-linear part of the real derivative. -/
def partialReal (s : S) (b : B) : verticalSpace B V P.f (u.map s) :=
  (2 : ℝ)⁻¹ • (realDerivative u H s b - P.J (u.map s) (realDerivative u H s (Complex.I • b)))

/-- The conjugate-linear part of the real derivative. -/
def dbarReal (s : S) (b : B) : verticalSpace B V P.f (u.map s) :=
  (2 : ℝ)⁻¹ • (realDerivative u H s b + P.J (u.map s) (realDerivative u H s (Complex.I • b)))

theorem derivative_decomposition (s : S) (b : B) :
    partialReal P u H s b + dbarReal P u H s b = realDerivative u H s b := by
  unfold partialReal dbarReal
  rw [← smul_add, show ∀ a c : verticalSpace B V P.f (u.map s), a - c + (a + c) = a + a
    from fun _ _ => by abel, half_real]

theorem partialReal_complex (s : S) (b : B) :
    partialReal P u H s (Complex.I • b) = P.J (u.map s) (partialReal P u H s b) := by
  unfold partialReal
  rw [map_smul (P.J (u.map s)), map_sub, P.square, smul_smul, Complex.I_mul_I, neg_one_smul,
    map_neg, map_neg, sub_neg_eq_add, sub_neg_eq_add, add_comm]

theorem dbarReal_conjugate (s : S) (b : B) :
    dbarReal P u H s (Complex.I • b) = -(P.J (u.map s) (dbarReal P u H s b)) := by
  unfold dbarReal
  rw [map_smul (P.J (u.map s)), map_add, P.square, smul_smul, Complex.I_mul_I, neg_one_smul,
    map_neg, map_neg, ← smul_neg, neg_add_rev, neg_neg]

end Complex

end NonlinearBKNMorphism.Sections
