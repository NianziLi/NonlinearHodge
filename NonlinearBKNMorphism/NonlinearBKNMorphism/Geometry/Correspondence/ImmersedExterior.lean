import NonlinearBKNMorphism.Geometry.Correspondence.ImmersedDegree
import NonlinearBKNMorphism.Geometry.Correspondence.ImmersedMeasure
import NonlinearBKNMorphism.Analysis.Bochner.UnitaryVolume

/-!
# Exterior degree of an immersed family

The tangential correction is expressed as an alternating real bilinear
form. Its contraction in any unitary frame is the signed sum of the
four tangential energies. The resulting integral is computed with
the top exterior power of the Hermitian form on the source.
-/

noncomputable section

namespace NonlinearBKNMorphism.Frame.Operators

variable {D M : Type*} [AddCommGroup D] [Module ℝ D] [Module ℂ D] [IsScalarTower ℝ ℂ D]
    [NormedAddCommGroup M] [InnerProductSpace ℂ M]
    (A : Operators D M) (T : Submodule ℂ M) [T.HasOrthogonalProjection]

private def projectForm {σ : ℂ →+* ℂ} (L : D →ₛₗ[σ] M)
    (hs : ∀ r : ℝ, σ r = r) : LinearMap.BilinForm ℝ D :=
  LinearMap.mk₂ ℝ (fun a b => (inner ℂ (T.starProjection (L a)) (T.starProjection (L b))).im)
    (by intros; rw [map_add, map_add, inner_add_left, Complex.add_im])
    (by
      intro r a b
      have he : L (r • a) = (r : ℂ) • (L a) := by
        rw [← IsScalarTower.algebraMap_smul ℂ r a, show algebraMap ℝ ℂ r = (r : ℂ) from rfl, map_smulₛₗ, hs]
      rw [he, map_smul, inner_smul_left, Complex.conj_ofReal, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        add_zero, smul_eq_mul])
    (by intros; rw [map_add, map_add, inner_add_right, Complex.add_im])
    (by
      intro r a b
      have he : L (r • b) = (r : ℂ) • (L b) := by
        rw [← IsScalarTower.algebraMap_smul ℂ r b, show algebraMap ℝ ℂ r = (r : ℂ) from rfl, map_smulₛₗ, hs]
      rw [he, map_smul, inner_smul_right, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        add_zero, smul_eq_mul])

private theorem projectForm_alt {σ : ℂ →+* ℂ} (L : D →ₛₗ[σ] M) (hs : ∀ r : ℝ, σ r = r) :
    (projectForm T L hs).IsAlt := fun v => inner_self_im (𝕜 := ℂ) (T.starProjection (L v))

private theorem projectForm_linear (L : D →ₗ[ℂ] M) (v : D) :
    projectForm T L (fun _ => rfl) v (Complex.I • v) = ‖T.starProjection (L v)‖ ^ 2 := by
  change (inner ℂ (T.starProjection (L v)) (T.starProjection (L (Complex.I • v)))).im = _
  rw [map_smul, map_smul, inner_smul_right]
  simp only [Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add]
  rw [← RCLike.re_to_complex, inner_self_eq_norm_sq]

private theorem projectForm_anti (L : D →ₗ⋆[ℂ] M) (v : D) :
    projectForm T L Complex.conj_ofReal v (Complex.I • v) = -‖T.starProjection (L v)‖ ^ 2 := by
  change (inner ℂ (T.starProjection (L v)) (T.starProjection (L (Complex.I • v)))).im = _
  rw [map_smulₛₗ, Complex.conj_I, map_smul, inner_smul_right, neg_mul, Complex.neg_im]
  simp only [Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add]
  rw [← RCLike.re_to_complex, inner_self_eq_norm_sq]

/-- The sign of each anti-linear term is reversed upon contraction. -/
def tangentialForm : LinearMap.BilinForm ℝ D :=
  -projectForm T A.p (fun _ => rfl) - projectForm T A.q Complex.conj_ofReal +
    (projectForm T A.t (fun _ => rfl) + projectForm T A.b Complex.conj_ofReal)

theorem tangentialForm_alt : (A.tangentialForm T).IsAlt := by
  intro v
  simp only [tangentialForm, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.neg_apply,
    projectForm_alt T A.p (fun _ => rfl) v, projectForm_alt T A.q Complex.conj_ofReal v,
    projectForm_alt T A.t (fun _ => rfl) v, projectForm_alt T A.b Complex.conj_ofReal v,
    neg_zero, sub_zero, add_zero]

theorem tangentialForm_diag (v : D) :
    A.tangentialForm T v (Complex.I • v) = (A.atVector v).correction T := by
  simp only [tangentialForm, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.neg_apply,
    projectForm_linear, projectForm_anti, sub_neg_eq_add, ← sub_eq_add_neg]
  rfl

end NonlinearBKNMorphism.Frame.Operators

open scoped Manifold ContDiff
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open MeasureTheory
namespace NonlinearBKNMorphism.Subfibrations
open Graphs Graphs.SmoothMorphism Transgression Coupling Bochner

universe u v w z d t

variable {B V : Type u} {X : Type v} {S : Type w} {Y : Type z}
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
    [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ,B × V) ∞ X]
    [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
    [ChartedSpace B S] [IsManifold 𝓘(ℂ,B) 1 S]
    [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
    [ChartedSpace V Y] [IsManifold 𝓘(ℝ,V) ∞ Y]
    {P : ComplexFiberBundleOver B V X S Y}
    {D : Type d} [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedSpace ℂ D]
    [IsScalarTower ℝ ℂ D] {T : Type t} [TopologicalSpace T] [ChartedSpace D T]
    {I : TotalJ P}


namespace ImmersedFamily
open Coupling.Global Graphs.Hamiltonian

variable {m : (x : X) → Graphs.Hermitian _ (P.J x)}
    (F : ImmersedFamily I D T)
    (θ : HiggsTensor P) (H : Horizontal P)
    (e : (x : X) → Graphs.Hermitian.Model (m x) (firstDim P x))
    (Ω : Subfibrations.TwoForm (B × V) X) (ζ : Subfibrations.TwoForm B S)

local notation "J₀" => F.jet θ H e
local notation "Ω₀" => (fun y => bilinear (Global.val Ω y))
local notation "ζ₀" => (fun s => bilinear (Global.val ζ s))

/-- The two pullbacks and the tangential corrections of Definition 5.22. -/
def degreeForm (x : T) : LinearMap.BilinForm ℝ D :=
  ((Ω₀) (F.u x)).compl₁₂ (F.du x) (F.du x) -
    ((ζ₀) (P.f (F.u x))).compl₁₂ ((F.π x).restrictScalars ℝ) ((F.π x).restrictScalars ℝ) +
    ((J₀) x).op.tangentialForm ((J₀) x).tangent

theorem degreeForm_alt (x : T) : (F.degreeForm θ H e Ω ζ x).IsAlt := by
  intro v
  simp only [degreeForm, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.compl₁₂_apply,
    bilinear_isAlt _ _, Frame.Operators.tangentialForm_alt _ _ _, sub_zero, add_zero]
  exact bilinear_isAlt (Global.val Ω (F.u x)) (F.du x v)

theorem degreeForm_diag (x : T) (v : D) :
    F.degreeForm θ H e Ω ζ x v (Complex.I • v) =
      (Ω₀) (F.u x) (F.du x v) (F.du x (Complex.I • v)) -
      (ζ₀) (P.f (F.u x)) (F.π x v) (Complex.I • F.π x v) +
      (((J₀) x).op.atVector v).correction ((J₀) x).tangent := by
  simp only [degreeForm, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.compl₁₂_apply,
    LinearMap.restrictScalars_apply, map_smul, Frame.Operators.tangentialForm_diag]
  rfl

variable [FiniteDimensional ℂ D] [IsManifold 𝓘(ℂ,D) 1 T] [SecondCountableTopology T]
    [MeasurableSpace D] [BorelSpace D] [MeasurableSpace T] [BorelSpace T]
    (ωT : Subfibrations.TwoForm D T) (h : Subfibrations.Hermitian (baseComplex D T) ωT)

/-- Integral of the corrected two-form against the penultimate power. -/
def exteriorDegree : ℝ :=
  Bochner.wedgeDegree ωT h (fun x v w => F.degreeForm θ H e Ω ζ x v w)

/-- In particular the exterior degree is independent of the pointwise
choice of unitary frame used to compute the normal energies. -/
theorem exteriorDegree_eq (hn : 0 < Module.finrank ℂ D)
    (f : T → Module.Basis (Fin (Module.finrank ℂ D)) ℂ D) (hu : Unitary ωT f) :
    F.exteriorDegree θ H e Ω ζ ωT h = F.degree f (wedgeVolume ωT h) θ H e Ω₀ ζ₀ := by
  unfold exteriorDegree
  rw [wedgeDegree_in_unitary_frame h hn f hu (F.degreeForm θ H e Ω ζ)
    (F.degreeForm_alt θ H e Ω ζ)]
  unfold Bochner.degree degree
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  exact congrArg (fun v : ℝ => v / Module.finrank ℂ D)
    (Finset.sum_congr rfl fun i _ => F.degreeForm_diag θ H e Ω ζ x (f x i))

end ImmersedFamily
end NonlinearBKNMorphism.Subfibrations
