import NonlinearBKNMorphism.Geometry.Sections.FirstOrder
import NonlinearBKNMorphism.Geometry.HolomorphicConnections.SmoothAlmostConnection
import NonlinearBKNMorphism.Geometry.ComplexBundles.SmoothVerticalAndBaseFrames
import NonlinearBKNMorphism.Geometry.ComplexBundles.QuotientFrameBlocks

/-!
# Complex covariant derivatives and adapted coordinates

Li–Sheng, §2.1, Definition 2.3 and Lemma 2.4. The two components
take values in the full complexification of the vertical tangent.
The coordinate identity is proved for any differentiable coordinate
function, before imposing the Cauchy–Riemann equation in the fiber.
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

/-- Smooth complex-linear splitting of the complexified differential. -/
structure ComplexConnection where
  lift : (x : X) → CVec B →ₗ[ℂ] ComplexTangent B V x
  right : ∀ x a, cMap (bundleD (B := B) (V := V) P.f x) (lift x a) = a
  smooth : ∀ (a : X → CVec B) (x : X), SmoothBaseAt B V P.f a x →
    SmoothComplexAt B V (fun y => lift y (a y)) x

abbrev verticalC (x : X) := LinearMap.ker (cMap (bundleD (B := B) (V := V) P.f x))

theorem du_complex_right (s : S) (a : CVec B) :
    cMap (bundleD (B := B) (V := V) P.f (u.map s)) (cMap (du u s) a) = a :=
  vec_ext (du_right u P.smooth s (vr a)) (du_right u P.smooth s (vi a))

variable (H : ComplexConnection P)

/-- The section derivative is the vertical part of its complexified tangent map. -/
def complexDerivative (s : S) : CVec B →ₗ[ℂ] verticalC P (u.map s) :=
  (cMap (du u s) - H.lift (u.map s)).codRestrict (verticalC P (u.map s)) (fun a => by
    change cMap (bundleD (B := B) (V := V) P.f (u.map s))
      (cMap (du u s) a - H.lift (u.map s) a) = 0
    rw [map_sub, du_complex_right, H.right, sub_self])

/-- The two pieces use the actual holomorphic and antiholomorphic tangent spaces. -/
def covariant10 (s : S) : B →ₗ[ℂ] verticalC P (u.map s) :=
  (complexDerivative P u H s).comp holomorphicInclusion

def covariant01 (s : S) : antiSpace B →ₗ[ℂ] verticalC P (u.map s) :=
  (complexDerivative P u H s).comp (antiSpace B).subtype

theorem covariant10_apply (s : S) (b : B) :
    (covariant10 P u H s b).val =
      cMap (du u s) (incl10 b) - H.lift (u.map s) (incl10 b) := rfl

theorem covariant01_apply (s : S) (b : antiSpace B) :
    (covariant01 P u H s b).val =
      cMap (du u s) b.val - H.lift (u.map s) b.val := rfl

/-- Recombination uses the sum of the two graph inclusions.
The pair `vec (b + b) 0` represents b in the convention of the first paper. -/
theorem covariant_recombine (s : S) (b : B) :
    covariant10 P u H s b + covariant01 P u H s ⟨incl01 b, b, rfl⟩ =
      complexDerivative P u H s (vec (b + b) 0) := by
  change complexDerivative P u H s (incl10 b) + complexDerivative P u H s (incl01 b) = _
  rw [← map_add]
  apply congrArg
  apply vec_ext
  · rfl
  · exact neg_add_cancel (Complex.I • b)

/-- For a complexified real connection the derivative complexifies as well. -/
theorem complexDerivative_of_real (K : RealConnection B V P.f)
    (h : ∀ x, H.lift x = cMap (K.lift x)) (s : S) (a : CVec B) :
    (complexDerivative P u H s a).val =
      vec (realDerivative u K s (vr a)).val (realDerivative u K s (vi a)).val := by
  change cMap (du u s) a - H.lift (u.map s) a = _
  rw [h, realDerivative_apply, realDerivative_apply]
  rfl

section Coordinates

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedSpace ℂ W]

/-- Evaluation against dz and the conjugate coordinate d(bar z).
The second component uses the conjugate vector-space convention. -/
def coordPair {E : Type*} [AddCommGroup E] [Module ℝ E]
    (L : E →ₗ[ℝ] W) (a : CVec E) :
    W × NonlinearHodge.PaperGeometry.ComplexConnections.Conj W :=
  (readCoord L a, NonlinearHodge.PaperGeometry.ComplexConnections.toConj (readCoord L (barV a)))

private theorem read_sub {E : Type*} [AddCommGroup E] [Module ℝ E]
    (L : E →ₗ[ℝ] W) (a c : CVec E) :
    readCoord L (a - c) = readCoord L a - readCoord L c := by
  unfold readCoord
  rw [vr_sub, vi_sub, map_sub, map_sub, smul_sub Complex.I, ← smul_sub ((2 : ℂ)⁻¹)]
  congr 1
  abel

theorem coordPair_sub {E : Type*} [AddCommGroup E] [Module ℝ E]
    (L : E →ₗ[ℝ] W) (a c : CVec E) :
    coordPair L (a - c) = coordPair L a - coordPair L c := by
  apply Prod.ext
  · exact read_sub L a c
  · change readCoord L (barV (a - c)) = readCoord L (barV a) - readCoord L (barV c)
    rw [barV_sub, read_sub]

def fiberComponentD (B V : Type u) [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {X : Type v} [TopologicalSpace X] [ChartedSpace (B × V) X]
    (g : X → W) (x : X) : RealT B V x →ₗ[ℝ] W :=
  (mfderiv 𝓘(ℝ, B × V) 𝓘(ℝ, W) g x).toLinearMap

def baseComponentD (g : X → W) (s : S) : B →ₗ[ℝ] W :=
  (mfderiv 𝓘(ℝ, B) 𝓘(ℝ, W) (g ∘ u.map) s).toLinearMap

omit [NormedSpace ℂ W] in
/-- This is dz ∘ du = d(z ∘ u) for the genuine real differentials. -/
theorem fiberCoordinate_chain (g : X → W) (s : S)
    (hg : MDifferentiableAt 𝓘(ℝ, B × V) 𝓘(ℝ, W) g (u.map s)) :
    (baseComponentD P u g s) =
      ((fiberComponentD B V g (u.map s))).comp (du u s) := by
  apply LinearMap.ext
  intro b
  exact DFunLike.congr_fun (mfderiv_comp s hg ((u.smooth s).mdifferentiableAt (by simp))) b

theorem coordPair_derivative (g : X → W) (s : S)
    (hg : MDifferentiableAt 𝓘(ℝ, B × V) 𝓘(ℝ, W) g (u.map s)) (a : CVec B) :
    coordPair (fiberComponentD B V g (u.map s))
        (complexDerivative P u H s a).val =
      coordPair (baseComponentD P u g s) a -
        coordPair (fiberComponentD B V g (u.map s))
          (H.lift (u.map s) a) := by
  change coordPair _ (cMap (du u s) a - H.lift (u.map s) a) = _
  rw [coordPair_sub, fiberCoordinate_chain P u g s hg]
  congr 1
  apply Prod.ext
  · rfl
  · unfold coordPair
    rw [← cMap_barV]
    rfl

/-- Lemma 2.4. Evaluating the two equations on coordinate vectors gives all
four coefficient blocks. The lemma applies to each component zᵅ of any
adapted chart, and also to the entire tuple of fiber coordinates. -/
theorem covariantDerivative_local (g : X → W) (s : S)
    (hg : MDifferentiableAt 𝓘(ℝ, B × V) 𝓘(ℝ, W) g (u.map s)) (b : B) :
    let dz := (fiberComponentD B V g (u.map s))
    let dz_u := (baseComponentD P u g s)
    coordPair dz (covariant10 P u H s b).val =
      coordPair dz_u (incl10 b) - coordPair dz (H.lift (u.map s) (incl10 b)) ∧
    coordPair dz (covariant01 P u H s ⟨incl01 b, b, rfl⟩).val =
      coordPair dz_u (incl01 b) - coordPair dz (H.lift (u.map s) (incl01 b)) :=
  ⟨coordPair_derivative P u H g s hg (incl10 b),
   coordPair_derivative P u H g s hg (incl01 b)⟩

end Coordinates

end NonlinearBKNMorphism.Sections
