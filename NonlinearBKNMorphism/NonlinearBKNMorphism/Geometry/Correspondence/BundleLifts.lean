import NonlinearBKNMorphism.Geometry.Correspondence.FactorDegree
import NonlinearBKNMorphism.Geometry.Sections.TotalConnection

/-!
# Splittings on the original bundles

A real connection gives a complex structure on the total tangent space
by the horizontal and vertical decomposition. We use the real form of
the Higgs field and the actual total connection in the graph equations.
-/

noncomputable section

namespace NonlinearBKNMorphism.Graphs

open Sections
open TopologicalSpace
open scoped Manifold ContDiff
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates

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

open ComplexFiberBundle.Geometry.DolbeaultOperators

variable (H : RealConnection B V P.f)
  (θ : AlmostHiggsField P) (θbar : (x : X) → antiSpace B →ₗ[ℂ] P.T10 x)

def realHorizontal : Horizontal P := ⟨H.lift, H.right⟩

/-- Projection along the horizontal distribution. -/
def verticalPart (x : X) : RealT B V x →ₗ[ℝ] verticalSpace B V P.f x :=
  (LinearMap.id - (H.lift x).comp (bundleD (B := B) (V := V) P.f x)).codRestrict
    (verticalSpace B V P.f x) (fun a => by
      rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply,
        LinearMap.comp_apply, map_sub, H.right, sub_self])

@[simp] theorem verticalPart_lift (x : X) (b : B) :
    verticalPart P H x (H.lift x b) = 0 := by
  apply Subtype.ext
  change H.lift x b - H.lift x (bundleD (B := B) (V := V) P.f x (H.lift x b)) = 0
  rw [H.right, sub_self]

@[simp] theorem verticalPart_vertical (x : X) (v : verticalSpace B V P.f x) :
    verticalPart P H x v.val = v := by
  apply Subtype.ext
  change v.val - H.lift x (bundleD (B := B) (V := V) P.f x v.val) = v.val
  rw [show bundleD (B := B) (V := V) P.f x v.val = 0 from v.property, map_zero, sub_zero]

def splitJ (x : X) : RealT B V x →ₗ[ℝ] RealT B V x :=
  (verticalSpace B V P.f x).subtype.comp ((P.J x).comp (verticalPart P H x)) +
  (H.lift x).comp (Complex.I • bundleD (B := B) (V := V) P.f x)

theorem splitJ_apply (x : X) (a : RealT B V x) :
    splitJ P H x a = (P.J x (verticalPart P H x a)).val +
      H.lift x (Complex.I • bundleD (B := B) (V := V) P.f x a) := rfl

theorem splitJ_vertical (x : X) (v : verticalSpace B V P.f x) :
    splitJ P H x v.val = (P.J x v).val := by
  rw [splitJ_apply, verticalPart_vertical,
    show bundleD (B := B) (V := V) P.f x v.val = 0 from v.property, smul_zero, map_zero, add_zero]

theorem splitJ_lift (x : X) (b : B) :
    splitJ P H x (H.lift x b) = H.lift x (Complex.I • b) := by
  rw [splitJ_apply, verticalPart_lift, map_zero, Submodule.coe_zero, zero_add, H.right]

/-- The pointwise almost complex structure induced by the connection. -/
def inducedJ : TotalJ P where
  J := splitJ P H
  square x a := by
    rw [splitJ_apply P H x a, map_add, splitJ_vertical, P.square, splitJ_lift,
      smul_smul, Complex.I_mul_I, neg_one_smul, map_neg, Submodule.coe_neg]
    change -(a - H.lift x (bundleD (B := B) (V := V) P.f x a)) + _ = _
    abel
  vertical := splitJ_vertical P H
  base x a := by
    rw [splitJ_apply, map_add, H.right, show bundleD (B := B) (V := V) P.f x
      (P.J x (verticalPart P H x a)).val = 0 from (P.J x (verticalPart P H x a)).property,
      zero_add]

theorem inducedJ_unique (I : TotalJ P) (h : ∀ x b, I.J x (H.lift x b) =
    H.lift x (Complex.I • b)) (x : X) (a : RealT B V x) :
    I.J x a = (inducedJ P H).J x a := by
  have eq := I.vertical x (verticalPart P H x a)
  change I.J x (a - H.lift x (bundleD (B := B) (V := V) P.f x a)) = _ at eq
  rw [map_sub, h] at eq
  exact sub_eq_iff_eq_add.mp eq

/-- Taking the real part of the (1,0) representative identifies it
with a real vertical vector. -/
def realVertical (x : X) (v : P.T10 x) : verticalSpace B V P.f x :=
  ⟨vr v.val, by obtain ⟨k,hk⟩ := v.property; rw [hk]; exact k.property⟩

theorem realVertical_I (x : X) (v : P.T10 x) :
    realVertical P x (Complex.I • v) = P.J x (realVertical P x v) := by
  apply Subtype.ext
  change vr (Complex.I • v.val) = _
  rw [vr_smul, Complex.I_re, Complex.I_im, zero_smul, one_smul, zero_sub]
  obtain ⟨k,hk⟩ := v.property
  have hv : realVertical P x v = k := Subtype.ext (by change vr v.val = _; rw [hk]; rfl)
  rw [hv,hk]
  exact neg_neg _

/-- The original almost Higgs field as a real vertical tensor. -/
def realHiggs : HiggsTensor P where
  theta x :=
    { toFun := fun b => realVertical P x (θ.field x b)
      map_add' := by
        intro b c
        apply Subtype.ext
        simp only [realVertical, map_add, Submodule.coe_add, vr_add]
      map_smul' := by
        intro a b
        apply Subtype.ext
        have hs : a • b = (a : ℂ) • b := RCLike.real_smul_eq_coe_smul (K := ℂ) a b
        change vr (θ.field x (a • b)).val = a • vr (θ.field x b).val
        rw [hs, map_smul]
        change vr ((a : ℂ) • (θ.field x b).val) = _
        rw [vr_smul, Complex.ofReal_re, Complex.ofReal_im, zero_smul, sub_zero] }
  linear_I x b := by
    change realVertical P x (θ.field x (Complex.I • b)) = _
    rw [map_smul, realVertical_I]
    rfl

def shiftedHorizontal (hs : SmoothConjugateField P θbar) : Horizontal P :=
  realHorizontal P (totalConnection P H θ θbar hs)

theorem shifted_anti (hs : SmoothConjugateField P θbar) (x : X) (b : B) :
    (shiftedHorizontal P H θ θbar hs).anti (inducedJ P H) x b =
      realVertical P x (θbar x (baseBar b)) := by
  apply Subtype.ext
  change (2 : ℝ)⁻¹ • ((H.lift x b + realShift P θ θbar x b) +
    splitJ P H x (H.lift x (Complex.I • b) + realShift P θ θbar x (Complex.I • b))) = _
  let a := realVertical P x (θ.field x b)
  let c := realVertical P x (θbar x (baseBar b))
  have rot : realShift P θ θbar x (Complex.I • b) = (P.J x a).val - (P.J x c).val := by
    change vr (θ.field x (Complex.I • b)).val +
      vr (θbar x (baseBar (Complex.I • b))).val = _
    rw [map_smul, map_smulₛₗ, map_smul, Complex.conj_I, neg_smul]
    change (realVertical P x (Complex.I • θ.field x b)).val +
      vr (-(Complex.I • θbar x (baseBar b)).val) = _
    rw [vr_neg, realVertical_I]
    change _ + -(realVertical P x (Complex.I • θbar x (baseBar b))).val = _
    rw [realVertical_I, sub_eq_add_neg]
  rw [rot, map_add, splitJ_lift, map_sub, splitJ_vertical, splitJ_vertical,
    P.square, P.square, Submodule.coe_neg, Submodule.coe_neg, smul_smul, Complex.I_mul_I,
    neg_one_smul, map_neg]
  change (2 : ℝ)⁻¹ • ((H.lift x b + (a.val + c.val)) +
    (-H.lift x b + (-a.val - -c.val))) = c.val
  module

theorem shifted_unshift (hs : SmoothConjugateField P θbar) (x : X) (b : B) :
    ((shiftedHorizontal P H θ θbar hs).unshift (inducedJ P H) (realHiggs P θ)).lift x b =
      H.lift x b := by
  have h := (shiftedHorizontal P H θ θbar hs).decomposition (inducedJ P H) (realHiggs P θ) x b
  rw [shifted_anti] at h
  let a := ((realHiggs P θ).theta x b).val
  let c := (realVertical P x (θbar x (baseBar b))).val
  change H.lift x b + (a + c) = _ + a + c at h
  rw [add_assoc] at h
  exact (add_right_cancel h).symm

end NonlinearBKNMorphism.Graphs
