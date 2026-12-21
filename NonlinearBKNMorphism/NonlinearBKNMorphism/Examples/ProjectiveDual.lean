import NonlinearBKNMorphism.Examples.ProjectiveAmbient
import NonlinearBKNMorphism.Cohomology.Sections.ChernDegree

/-!
# Gluing the dual tautological metric and its curvature

Changes of unitary frame preserve norms. A scalar relating two
holomorphic representatives is the transition of their dual frames.
The scalar cocycle, metric law, and global Chern form follow from
the corresponding vector identities.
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
    {k : ℕ}
    {T : Type t} [TopologicalSpace T] [ChartedSpace (B × (Affine.Model k)) T] [IsManifold 𝓘(ℂ,B × (Affine.Model k)) 1 T]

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

variable {E G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    [FiniteDimensional ℂ G]
    {K : S → Gauge B E} {j : S → G →ₗᵢ[ℂ] E}
    {g : FiberwiseKahlerMetric P} {R : RealConnection B V P.f}
    {F : ImmersedFamily (inducedJ P R) (B × Affine.Model k) T}
    {Ω : Subfibrations.TwoForm (B × V) X}

local notation "W₀" => Affine.Model k
local notation "D₀" => B × Affine.Model k
local notation "X₀" => B × V
local notation "π₀" => P.f ∘ F.u
local notation "J₀" => F.fiberInclusion

namespace HolomorphicLines

variable [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V]

def sectionAt (H : HolomorphicLines P K) (i : X) := H.lift (P.f i) i

/-- The vector bundle transition changes coordinates from frame j to
frame i, and the scalar identifies the chosen tautological lifts. -/
structure Transitions (H : HolomorphicLines P K) where
  U : X → Set X
  opened : ∀ i, IsOpen (U i)
  center : ∀ i, i ∈ U i
  nonzero : ∀ i x, x ∈ U i → H.sectionAt i x ≠ 0
  smooth : ∀ i x, x ∈ U i → ContMDiffAt 𝓘(ℝ,X₀) 𝓘(ℝ,E) ∞ (H.sectionAt i) x
  frame : X → X → X → E ≃ₗᵢ[ℂ] E
  compose : ∀ i j k x, x ∈ U i → x ∈ U j → x ∈ U k → ∀ z,
    frame i j x (frame j k x z) = frame i k x z
  scalar : X → X → X → ℂ
  regular : ∀ i j x, x ∈ U i → x ∈ U j → Bochner.Line.Regular (B := X₀) (scalar i j) x
  change : ∀ i j x, x ∈ U i → x ∈ U j →
    H.sectionAt i x = scalar i j x • frame i j x (H.sectionAt j x)

namespace Transitions

variable {H : HolomorphicLines P K} (D : H.Transitions)

omit [FiniteDimensional ℂ E] [IsScalarTower ℝ ℂ V] in
theorem scalar_ne (i j x : X) (hi : x ∈ D.U i) (hj : x ∈ D.U j) :
    D.scalar i j x ≠ 0 := by
  intro h
  apply D.nonzero i x hi
  rw [D.change i j x hi hj,h,zero_smul]

omit [FiniteDimensional ℂ E] [IsScalarTower ℝ ℂ V] in
theorem cocycle (i j k x : X) (hi : x ∈ D.U i) (hj : x ∈ D.U j) (hk : x ∈ D.U k) :
    D.scalar i j x * D.scalar j k x = D.scalar i k x := by
  have hn := (map_ne_zero_iff (D.frame i k x) (D.frame i k x).injective).mpr
    (D.nonzero k x hk)
  apply (smul_left_injective ℂ hn)
  dsimp only
  rw [← D.change i k x hi hk,← smul_smul,← D.compose i j k x hi hj hk,← map_smul,← D.change j k x hj hk,
    ← D.change i j x hi hj]

def atlas : Bochner.Line.Atlas X₀ X where
  U := D.U
  opened := D.opened
  center := D.center
  g := D.scalar
  reg := D.regular
  diag i x hi := mul_right_cancel₀ (D.scalar_ne i i x hi hi)
    ((D.cocycle i i i x hi hi hi).trans (one_mul _).symm)
  cocycle := D.cocycle
  h i x := (‖H.sectionAt i x‖ ^ 2)⁻¹
  pos i x hi := inv_pos.mpr (pow_pos (norm_pos_iff.mpr (D.nonzero i x hi)) _)
  smooth i x hi := by
    have h : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ (fun z : E => (‖z‖ ^ 2)⁻¹) (H.sectionAt i x) :=
      contMDiffAt_iff_contDiffAt.mpr ((contDiffAt_id.norm_sq ℂ).inv
        (pow_ne_zero _ (norm_ne_zero_iff.mpr (D.nonzero i x hi))))
    exact h.comp x (D.smooth i x hi)
  metric i j x hi hj := by
    rw [D.change i j x hi hj,norm_smul,LinearIsometryEquiv.norm_map,mul_pow,
      mul_inv_rev, mul_assoc,inv_mul_cancel₀ (pow_ne_zero _
        (norm_ne_zero_iff.mpr (D.scalar_ne i j x hi hj))),mul_one]

private theorem levi_neg {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedSpace ℂ A] [IsScalarTower ℝ ℂ A] {f : A → ℝ} {x : A}
    (h : ContDiffAt ℝ ∞ f x) : levi (-f) x = -levi f x := by
  apply two_ext
  intro a b
  have he : fderiv ℝ (-f) = -fderiv ℝ f := funext fun _ => fderiv_neg
  have hh : ContDiffAt ℝ ∞ (-f) x := h.neg
  rw [levi_apply hh,he,fderiv_neg,ContinuousAlternatingMap.neg_apply,levi_apply h]
  simp only [neg_apply]
  ring

omit [FiniteDimensional ℂ E] in
theorem chern : D.atlas.c₁ = H.omega := by
  funext x
  let c := chartAt X₀ x
  let f := logWeight (centered P x (H.sectionAt x))
  have h : ContDiffAt ℝ ∞ f (c x) := by
    have hn : (centered P x (H.sectionAt x) (c x)).2 ≠ 0 := by
      rw [show c = chartAt X₀ x from rfl,centered_value]
      exact D.nonzero x x (D.center x)
    exact ((centered_smooth (P := P) x (H.smooth _ _ rfl)).snd.norm_sq ℂ).log
      (pow_ne_zero _ (norm_ne_zero_iff.mpr hn))
  have he : D.atlas.weightChart x x = -f := by
    funext z
    exact Real.log_inv _
  change (-(4 * Real.pi)⁻¹) • levi (D.atlas.weightChart x x) (c x) =
    (4 * Real.pi)⁻¹ • levi f (c x)
  rw [he,levi_neg h]
  apply two_ext
  intro a b
  let w := levi f (c x) ![a,b]
  change (-(4 * Real.pi)⁻¹) * (-w) = (4 * Real.pi)⁻¹ * w
  exact neg_mul_neg _ _

variable [FiniteDimensional ℂ V] [IsManifold 𝓘(ℂ,B × V) 1 X]

omit [FiniteDimensional ℂ E] in
include D in
theorem smooth_closed : SmoothTwo H.omega ∧ ClosedTwo H.omega ∧
    TypeEleven (baseComplex X₀ X) H.omega := by
  rw [← D.chern]
  exact ⟨D.atlas.smooth_c₁,D.atlas.closed_c₁,D.atlas.type_c₁⟩

end Transitions

end HolomorphicLines

end ImmersedFamily.Projective
end NonlinearBKNMorphism.Subfibrations
