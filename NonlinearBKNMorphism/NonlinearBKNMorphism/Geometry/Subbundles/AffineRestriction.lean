import NonlinearBKNMorphism.Geometry.Subbundles.AffineInduces
import NonlinearBKNMorphism.Geometry.Subfibrations.RestrictedMetric

/-!
# Vertical restriction of the hyperplane curvature

Removing scaling directions gives the normalized Fubini–Study expression.
The vertical positivity test requires only an injective affine differential.
-/

noncomputable section
open scoped Manifold ContDiff
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
namespace NonlinearBKNMorphism.Subfibrations
open Graphs Graphs.SmoothMorphism Transgression Coupling Bochner Subbundles.Projective537

universe v w z d t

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
namespace ImmersedFamily.Projective
open Coupling.Global Graphs.Hamiltonian Sections
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.DolbeaultOperators
open NzLean.RelativelyKahlerFibrations.Definition42

open Coupling.Global MeasureTheory MetricTensor


open Subbundles Filter
open scoped LinearAlgebra.Projectivization InnerProductSpace Topology


namespace AffineLines

open Affine

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] {K : S → Gauge B E}
    {m : ℕ} (C : AffineLines P m E)

local notation "W₀" => Affine.Model m
local notation "X₀" => B × V

open private radial from NonlinearBKNMorphism.Geometry.Subbundles.AffineInduces

variable (hd : ∀ s, DifferentiableAt ℝ (K s) 0)

include hd in
theorem dual_vertical (x : X) (u v : verticalSpace B V P.f x) :
    let q := C.coord (P.f x) x
    val (C.dual K) x ![u.val,v.val] =
      (⟪Affine.tangent (q x) (D X₀ W₀ q x u.val),
        Affine.tangent (q x) (D X₀ W₀ q x v.val)⟫_ℂ).im / (Real.pi * scale (q x)) := by
  let s := P.f x
  let e := C.frame s x
  let q := C.coord s x
  let z := q x
  let l := C.lift s x
  let w (a : verticalSpace B V P.f x) := Affine.tangent z (D X₀ W₀ q x a.val)
  have hw (a : verticalSpace B V P.f x) : ⟪l x,e (w a)⟫_ℂ = 0 :=
    (e.inner_map_map (Affine.representative z) (w a)).trans (tangent_orthogonal z _)
  obtain ⟨a,ha⟩ := radial C x u
  obtain ⟨b,hb⟩ := radial C x v
  have hn : l x ≠ 0 := frame_ne_zero e z
  have he := chern_radial (K s) (hd s) hn (0,D X₀ E l x u.val) (0,D X₀ E l x v.val) a b
  erw [ha,hb] at he
  refine (C.dual_eval K (x := x) rfl u.val v.val).trans ?_
  erw [show D X₀ B P.f x u.val = 0 from u.property,
    show D X₀ B P.f x v.val = 0 from v.property]
  refine he.symm.trans ((vertical_fs (K s) (hd s) hn _ _ (hw u) (hw v)).trans ?_)
  have hw' : ‖l x‖ ^ 2 = scale z := by
    change ‖e (Affine.representative z)‖ ^ 2 = _
    rw [e.norm_map,norm_representative]
  rw [hw',e.inner_map_map]

private theorem tangent_ne_zero (z u : W₀) (hu : u ≠ 0) : Affine.tangent z u ≠ 0 := by
  intro h
  let a := ⟪z,u⟫_ℂ / scale z
  have he : direction u = a • Affine.representative z := sub_eq_zero.mp h
  have e : ((0 : ℂ),u) = (a * 1,a • z) := congrArg WithLp.ofLp he
  have ha : a = 0 := by simpa using (congrArg Prod.fst e).symm
  exact hu (by simpa [ha] using congrArg Prod.snd e)

private theorem coord_complex (x : X) (v : verticalSpace B V P.f x) :
    let q := C.coord (P.f x) x
    D X₀ W₀ q x (P.J x v).val = Complex.I • D X₀ W₀ q x v.val :=
  C.vertical (P.f x) x rfl _ (C.mem _ _) v

include hd in
theorem dual_invariant (x : X) (u v : verticalSpace B V P.f x) :
    val (C.dual K) x ![(P.J x u).val,(P.J x v).val] =
      val (C.dual K) x ![u.val,v.val] := by
  rw [C.dual_vertical hd x (P.J x u) (P.J x v), C.dual_vertical hd x u v]
  simp only [C.coord_complex,tangent_smul,inner_smul_left,inner_smul_right]
  rw [← mul_assoc, Complex.conj_I, mul_neg, Complex.I_mul_I, neg_neg, one_mul]

include hd in
theorem dual_positive (x : X) (v : verticalSpace B V P.f x)
    (hv : D X₀ W₀ (C.coord (P.f x) x) x v.val ≠ 0) :
    0 < val (C.dual K) x ![v.val,(P.J x v).val] := by
  rw [C.dual_vertical hd x v (P.J x v)]
  simp only [C.coord_complex,tangent_smul,inner_smul_right,inner_self_eq_norm_sq_to_K]
  apply div_pos _ (mul_pos Real.pi_pos (scale_pos _))
  simpa [← Complex.ofReal_pow] using sq_pos_of_ne_zero (norm_ne_zero_iff.mpr
    (tangent_ne_zero (C.coord (P.f x) x x) _ hv))

end AffineLines
end ImmersedFamily.Projective
end NonlinearBKNMorphism.Subfibrations

