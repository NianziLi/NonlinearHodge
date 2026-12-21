import NonlinearBKNMorphism.Examples.ProjectiveRatio
import NonlinearBKNMorphism.Examples.ProjectiveAmbient

/-!
# The dual tautological form from intrinsic affine coordinates

The projective point is smooth in the standard affine charts and holomorphic
in the fibre variables. Normalizing one nonzero coordinate supplies the
local representatives. Their projected connection defines the curvature
without an additional two-form or a choice of a lifted section.
-/

noncomputable section
namespace NonlinearBKNMorphism.Subfibrations.ImmersedFamily.Projective

open Filter Complex Coupling.Global Subbundles Subbundles.Projective537
open Subbundles.Projective537.Affine
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open scoped Topology Manifold ContDiff LinearAlgebra.Projectivization

universe v w z

variable {B V : Type} {X : Type v} {S : Type w} {Y : Type z}
    [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ,B × V) ∞ X]
    [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
    [ChartedSpace B S] [IsManifold 𝓘(ℂ,B) 1 S]
    [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
    [ChartedSpace V Y] [IsManifold 𝓘(ℝ,V) ∞ Y]
    {P : ComplexFiberBundleOver B V X S Y}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {m : ℕ}

local notation "X₀" => B × V
local notation "W₀" => Model m
local notation "Fr" => Ambient m ≃ₗᵢ[ℂ] E

/-- Ordinary affine regularity of a map to the projective fibres. -/
structure AffineLines (P : ComplexFiberBundleOver B V X S Y) (m : ℕ) (E : Type*)
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] where
  rank : Module.finrank ℂ E = m+1
  point : S → X → ℙ ℂ E
  continuous : ∀ s x, P.f x = s → ContinuousAt (point s) x
  smooth : ∀ s x, P.f x = s → ∀ e : Ambient m ≃ₗᵢ[ℂ] E, point s x ∈ (affineChart e).source →
    ContMDiffAt 𝓘(ℝ,X₀) 𝓘(ℝ,Model m) ∞ (affineChart e ∘ point s) x
  vertical : ∀ s x, P.f x = s → ∀ e : Ambient m ≃ₗᵢ[ℂ] E, point s x ∈ (affineChart e).source →
    ∀ v : verticalSpace B V P.f x,
    D X₀ (Model m) (affineChart e ∘ point s) x (P.J x v).val =
      I • D X₀ (Model m) (affineChart e ∘ point s) x v.val

namespace AffineLines

variable (C : AffineLines P m E) (K : S → Gauge B E)

def frame (s : S) (x : X) : Fr := (chart_cover C.rank (C.point s x)).choose

theorem mem (s : S) (x : X) : C.point s x ∈ (affineChart (C.frame s x)).source :=
  (chart_cover C.rank (C.point s x)).choose_spec

def realize (e : Fr) (z : W₀) : E := e (Affine.representative z)

omit [FiniteDimensional ℂ E] in
theorem realize_smooth (e : Fr) : ContDiff ℂ ∞ (realize e) := by
  let J := e.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (WithLp.linearEquiv 2 ℂ (ℂ × Model m)).symm.toContinuousLinearMap
  exact J.contDiff.comp ((contDiff_const (c := (1 : ℂ))).prodMk contDiff_id)

omit [FiniteDimensional ℂ E] in
theorem realize_deriv (e : Fr) (z v : W₀) :
    fderiv ℝ (realize e) z v = e (direction v) := by
  let J := e.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (WithLp.linearEquiv 2 ℂ (ℂ × Model m)).symm.toContinuousLinearMap
  have hd := J.hasFDerivAt.comp z ((hasFDerivAt_const (1 : ℂ) z).prodMk (hasFDerivAt_id z))
  exact DFunLike.congr_fun (hd.restrictScalars ℝ).fderiv v

def lift (s : S) (x : X) : X → E :=
  realize (C.frame s x) ∘ affineChart (C.frame s x) ∘ C.point s

theorem reads {s : S} {x : X} (hx : P.f x = s) :
    ∀ᶠ y in 𝓝 x, ∃ h : C.lift s x y ≠ 0,
      C.point s y = Projectivization.mk ℂ (C.lift s x y) h := by
  let e := C.frame s x
  filter_upwards [(C.continuous s _ hx).eventually
    ((affineChart e).open_source.eventually_mem (C.mem s x))] with y hy
  exact ⟨(map_ne_zero_iff e e.injective).mpr (representative_ne_zero _),
    ((affineChart e).left_inv hy).symm⟩

theorem smooth_lift {s : S} {x : X} (hx : P.f x = s) :
    ContMDiffAt 𝓘(ℝ,X₀) 𝓘(ℝ,E) ∞ (C.lift s x) x :=
  ((realize_smooth (C.frame s x)).restrict_scalars ℝ).contDiffAt.contMDiffAt.comp x
    (C.smooth _ _ hx _ (C.mem s x))

theorem lift_deriv {s : S} {x : X} (hx : P.f x = s) (v : X₀) :
    D X₀ E (C.lift s x) x v =
      C.frame s x (direction (D X₀ W₀ (affineChart (C.frame s x) ∘ C.point s) x v)) := by
  let e := C.frame s x
  have hr := ((realize_smooth e).restrict_scalars ℝ).contDiffAt
    (x := (affineChart e ∘ C.point s) x)
  have hd := mfderiv_comp x (hr.contMDiffAt.mdifferentiableAt (by simp))
    ((C.smooth _ _ hx _ (C.mem s x)).mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv] at hd
  exact (DFunLike.congr_fun hd v).trans (realize_deriv e ((affineChart e ∘ C.point s) x)
    (D X₀ W₀ (affineChart e ∘ C.point s) x v))

theorem vertical_lift {s : S} {x : X} (hx : P.f x = s) (v : verticalSpace B V P.f x) :
    D X₀ E (C.lift s x) x (P.J x v).val = I • D X₀ E (C.lift s x) x v.val := by
  erw [C.lift_deriv hx,C.lift_deriv hx,C.vertical s x hx _ (C.mem s x),← map_smul (C.frame s x) I]
  apply congrArg (C.frame s x)
  apply WithLp.ofLp_injective
  change ((0 : ℂ),I • _) = (I • (0 : ℂ),I • _)
  rw [smul_zero]
  rfl

private def tangent (s : S) (x : X) : X₀ →L[ℝ] B × E :=
  (D X₀ B P.f x).prod (D X₀ E (C.lift s x) x)

/-- Curvature of the dual of the tautological line. -/
def dual : Subfibrations.TwoForm X₀ X := fun x =>
  let s := P.f x
  let d := extDeriv ((-1 : ℝ) • coefficient (K s)) (0,C.lift s x x)
  (-(2 * Real.pi)⁻¹) • (imCLM.compContinuousAlternatingMap d).compContinuousLinearMap
    (C.tangent s x)

theorem dual_eval {x : X} {s : S} (hx : P.f x = s) (a b : X₀) :
    val (C.dual K) x ![a,b] =
      chernForm ((-1 : ℝ) • coefficient (K s)) (0,C.lift s x x)
        (D X₀ B P.f x a,D X₀ E (C.lift s x) x a)
        (D X₀ B P.f x b,D X₀ E (C.lift s x) x b) := by
  subst s
  have he : C.tangent (P.f x) x ∘ ![a,b] =
      ![C.tangent (P.f x) x a,C.tangent (P.f x) x b] := by
    funext i
    fin_cases i <;> rfl
  let d := extDeriv ((-1 : ℝ) • coefficient (K (P.f x))) (0,C.lift (P.f x) x x)
  change -(2 * Real.pi)⁻¹ * (d (C.tangent (P.f x) x ∘ ![a,b])).im =
    -(d ![C.tangent (P.f x) x a,C.tangent (P.f x) x b]).im / (2 * Real.pi)
  rw [he, div_eq_inv_mul,neg_mul,mul_neg]

def ambient (hd : ∀ s, DifferentiableAt ℝ (K s) 0)
    (hu : ∀ s, unitaryAt (K s) 0) : AmbientLines P K (C.dual K) where
  diff := hd
  unitary := hu
  point := C.point
  lift := C.lift
  reads _ _ := C.reads
  smooth _ _ := C.smooth_lift
  vertical _ _ := C.vertical_lift
  curvature _ _ := C.dual_eval K

end AffineLines
end NonlinearBKNMorphism.Subfibrations.ImmersedFamily.Projective
