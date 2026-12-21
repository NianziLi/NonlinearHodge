import NonlinearBKNMorphism.Geometry.Subfibrations.CartesianDolbeault
import NonlinearBKNMorphism.Geometry.Correspondence.HiggsTensorLift

/-!
# The canonical vertical isomorphism of a base change

The complex isomorphism is induced by the derivative of the forgetful
map. A family of vertical vectors along any map into the pullback is
smooth exactly when its image in the old vertical bundle is smooth.
-/

noncomputable section
namespace NonlinearBKNMorphism.Subfibrations
open NonlinearBKNMorphism.Sections NonlinearBKNMorphism.Graphs.Hamiltonian
open NonlinearBKNMorphism.Graphs.ComplexCoordinates
open Filter
open scoped Manifold ContDiff Topology
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open ComplexFiberBundle.Geometry.ComplexBundles

universe u v w z

variable {B V : Type u} {X : Type v} {S : Type w} {Y : Type z}
  [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℝ V]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]
  (P : ComplexFiberBundleOver B V X S Y)


namespace Cartesian

universe a

variable {D : Type u} {M : Type a} [NormedAddCommGroup D] [NormedSpace ℂ D]
  [FiniteDimensional ℂ D] [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace D M] [IsManifold 𝓘(ℂ,D) 1 M]
  (p : M → S) (hp : ContMDiff 𝓘(ℝ,D) 𝓘(ℝ,B) ∞ p)

local notation "E" => D × V
attribute [local instance] baseChangeRank baseChangeReal

open Graphs
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.DolbeaultOperators

local notation "C" => Cartesian p P.f
local notation "IM" => 𝓘(ℝ,D)
local notation "IX" => 𝓘(ℝ,B × V)
local notation "IE" => 𝓘(ℝ,D × V)
local notation "IS" => 𝓘(ℝ,B)

set_option maxHeartbeats 1200000

local notation "Q" => bundle P p hp

omit [T2Space M] [SecondCountableTopology M] in
theorem vertical_iff {N L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    [TopologicalSpace N] [ChartedSpace L N] (q : N → C) (x : N) :
    letI := atlas P p hp
    letI := manifold P p hp
    ∀ a : (y : N) → verticalSpace D V («over» p P.f) (q y),
      ContMDiffAt 𝓘(ℝ,L) IE ∞ q x →
      (ContMDiffAt 𝓘(ℝ,L) (ModelWithCorners.tangent IE) ∞
        (fun y => (⟨q y,(a y).val⟩ : TangentBundle IE C)) x ↔
      ContMDiffAt 𝓘(ℝ,L) (ModelWithCorners.tangent IX) ∞
        (fun y => (⟨(q y).val.2,(fiberEquiv P p hp (q y) (a y)).val⟩ : TangentBundle IX X)) x) := by
  let _ := atlas P p hp
  let _ := manifold P p hp
  intro a hq
  have h := smooth P p hp
  constructor
  · exact fun ha => ((h.right.contMDiff_tangentMap (m := ∞) (by simp)) _).comp x ha
  · intro ha
    apply tangent_smooth_at P p hp _ x _ ha
    apply ((Bundle.contMDiff_zeroSection ℝ (TangentSpace IM : M → Type _)
      _).comp x ((h.left _).comp x hq)).congr_of_eventuallyEq
    filter_upwards with y
    exact congrArg (fun b : D => (⟨(q y).val.1,b⟩ : TangentBundle IM M))
      (show realD E D («over» p P.f) (q y) (a y).val = 0 from (a y).property)

def push10 (t : C) :
    letI := atlas P p hp
    letI := manifold P p hp
    (Q).T10 t →ₗ[ℂ] P.T10 t.val.2 := by
  let _ := atlas P p hp
  let _ := manifold P p hp
  let A := fiberEquiv P p hp t
  let R := fun b => graph10 P t.val.2 (A (realVertical (Q) t b))
  refine { toFun := R, map_add' := ?_, map_smul' := ?_ }
  · intro a b
    apply realVertical_injective P _
    change A (realVertical (Q) t (a + b)) = _
    have he : realVertical (Q) t (a+b) = realVertical (Q) t a + realVertical (Q) t b :=
      Subtype.ext (vr_add a.val b.val)
    erw [he,map_add A]
    apply Subtype.ext
    exact (vr_add (R a).val (R b).val).symm
  · intro c a
    have split (b : (Q).T10 t) : realVertical (Q) t (c • b) =
        c.re • realVertical (Q) t b + c.im • (Q).J t (realVertical (Q) t b) := by
      rw [← realVertical_I]
      apply Subtype.ext
      change vr (c • b.val) = c.re • vr b.val + c.im • vr (Complex.I • b.val)
      rw [vr_smul, vr_smul, Complex.I_re, Complex.I_im, zero_smul, one_smul,
        zero_sub, smul_neg, sub_eq_add_neg]
    apply realVertical_injective P _
    change A (realVertical (Q) t (c • a)) = realVertical P t.val.2 (c • R a)
    erw [split,map_add A,map_smul A,map_smul A]
    have he := fiberEquiv_complex P p hp t (realVertical (Q) t a)
    change A ((Q).J t _) = _ at he
    rw [he]
    apply Subtype.ext
    change c.re • vr (R a).val + c.im • (P.J t.val.2 (A (realVertical (Q) t a))).val =
      vr (c • (R a).val)
    rw [vr_smul]
    change _ = c.re • vr (R a).val - c.im • -(P.J t.val.2 (A (realVertical (Q) t a))).val
    rw [smul_neg,sub_neg_eq_add]

def vertical10 (t : C) :
    letI := atlas P p hp
    letI := manifold P p hp
    (Q).T10 t ≃ₗ[ℂ] P.T10 t.val.2 := by
  let _ := atlas P p hp
  let _ := manifold P p hp
  apply LinearEquiv.ofBijective (push10 P p hp t)
  constructor
  · intro a b h
    apply realVertical_injective (Q) t
    apply (fiberEquiv P p hp t).injective
    exact congrArg (realVertical P t.val.2) h
  · intro b
    refine ⟨graph10 (Q) t ((fiberEquiv P p hp t).symm (realVertical P t.val.2 b)),?_⟩
    apply realVertical_injective P t.val.2
    exact (fiberEquiv P p hp t).apply_symm_apply _

theorem vertical10_real (t : C) :
    letI := atlas P p hp
    letI := manifold P p hp
    ∀ a : (Q).T10 t, realVertical P t.val.2 (vertical10 P p hp t a) =
      fiberEquiv P p hp t (realVertical (Q) t a) := by
  intro a
  rfl

end Cartesian
end NonlinearBKNMorphism.Subfibrations
