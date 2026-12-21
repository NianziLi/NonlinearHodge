import NonlinearBKNMorphism.Geometry.Correspondence.ComomentForms

/-!
# Moment functions in a single local base frame

The coordinate representative used to differentiate the field can be
chosen separately at every point. Only its value at the central point
uses the identification with the model tangent space.
-/

noncomputable section
namespace NonlinearBKNMorphism.Graphs

open Coupling Sections
open scoped Manifold ContDiff
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.DolbeaultOperators
open NzLean.RelativelyKahlerFibrations.Definition42

universe u v w z

namespace Hamiltonian

variable {B V F : Type u} {X : Type v} {S : Type w} {Y : Type z}
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
  [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]
  {P : ComplexFiberBundleOver B V X S Y}
  {g : FiberwiseKahlerMetric P} {H : RealConnection B V P.f}
  {θ : AlmostHiggsField P} {θbar : (x : X) → antiSpace B →ₗ[ℂ] P.T10 x}

variable {L : X → Type*} [∀ x, LieRing (L x)] [∀ x, LieAlgebra ℂ (L x)]
    [∀ x, Module ℝ (L x)] [∀ x, IsScalarTower ℝ ℂ (L x)]
    {E ι : X → Type*} [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
    (c : (x : X) → Presentation g H θ θbar x F (L x) (E x) (ι x))
    (hs : SmoothConjugateField P θbar)

    [FiniteDimensional ℝ B]

open SmoothMorphism Transgression


open Filter
open scoped Topology

/-- Parallelism tested in a local frame, normalized at the central
point. The vertical differential is the fiber Hamiltonian equation. -/
structure ParallelGerm (x : X) (u : X → B →L[ℝ] ℝ) : Prop where
  at_center : u x = obs c x
  regular : ContMDiffAt 𝓘(ℝ,B × V) 𝓘(ℝ,B →L[ℝ] ℝ) 1 u x
  vertical : ∀ z : verticalSpace B V P.f x, ∀ t : B,
    mvfderiv 𝓘(ℝ,B × V) u x z.val t =
      g.omegaRel.form x z (realVertical P x ((c x).ev ((c x).U t).val))
  horizontal : ∀ r t : B, mvfderiv 𝓘(ℝ,B × V) u x (H.lift x r) t =
    (c x).μ ⁅real (c x).A (c x).D r, ((c x).U t).val⁆

variable {c} {x : X}

namespace ParallelGerm

variable {u : X → B →L[ℝ] ℝ} (h : ParallelGerm c x u)
    {T : S → B →L[ℝ] B} {k : X → B →L[ℝ] ℝ}
    (hd : ContMDiffAt 𝓘(ℝ,B) 𝓘(ℝ,B →L[ℝ] B) 1 T (P.f x))
    (heq : ∀ᶠ y in 𝓝 x, k y = -((u y).comp (T (P.f y)) + (u y).comp (T (P.f y))))

include h hd heq in
theorem regularity : ContMDiffAt 𝓘(ℝ,B × V) 𝓘(ℝ,B →L[ℝ] ℝ) 1 k x := by
  have hm := h.regular.clm_comp (hd.comp x ((P.smooth x).of_le (by simp)))
  exact (hm.add hm).neg.congr_of_eventuallyEq heq

include h hd heq in
theorem derivative (w : B) (z : RealT B V x) :
    let t := T (P.f x) w
    let q := bundleD (B := B) (V := V) P.f x z
    let l := obs c x (mvfderiv 𝓘(ℝ,B) T (P.f x) q w) +
      mvfderiv 𝓘(ℝ,B × V) u x z t
    mvfderiv 𝓘(ℝ,B × V) (fun y => k y w) x z = -(l + l) := by
  have hdiff := h.regular.mdifferentiableAt (by simp)
  have hT := hd.mdifferentiableAt (by simp)
  let f (y : X) := T (P.f y) w
  have hf : MDifferentiableAt 𝓘(ℝ,B × V) 𝓘(ℝ,B) f x :=
    (hT.comp x (P.smooth.mdifferentiable (by decide) x)).clm_apply mdifferentiableAt_const
  have he : mvfderiv 𝓘(ℝ,B × V) f x z =
      mvfderiv 𝓘(ℝ,B) T (P.f x) (bundleD (B := B) (V := V) P.f x z) w := by
    let a : (B →L[ℝ] B) →L[ℝ] B := ContinuousLinearMap.apply ℝ B w
    have hg := mfderiv_comp x (mdifferentiableAt_iff_differentiableAt.mpr
      (a.differentiableAt (x := T (P.f x))))
      (hT.comp x (P.smooth.mdifferentiable (by decide) x))
    rw [mfderiv_eq_fderiv, a.hasFDerivAt.fderiv,
      mfderiv_comp x hT (P.smooth.mdifferentiable (by decide) x)] at hg
    exact DFunLike.congr_fun hg z
  let o (y : X) := u y (f y)
  have ho : MDifferentiableAt 𝓘(ℝ,B × V) 𝓘(ℝ) o x := hdiff.clm_apply hf
  have hfun : (fun y => k y w) =ᶠ[𝓝 x] -(o + o) := by
    filter_upwards [heq] with y hy
    rw [hy]
    rfl
  rw [show mvfderiv 𝓘(ℝ,B × V) (fun y => k y w) x = mvfderiv 𝓘(ℝ,B × V) (-(o+o)) x from
    hfun.mfderiv_eq (I := 𝓘(ℝ,B × V)) (I' := 𝓘(ℝ))]
  rw [mvfderiv_neg, mvfderiv_add ho ho, neg_apply, add_apply]
  unfold o
  rw [eval_derivative hdiff hf, he, h.at_center]

include h hd heq in
theorem jet (hs : SmoothConjugateField P θbar)
    (m : Hermitian.Model (fiberHermitian P g x) (firstDim P x))
    (r s w : B) :
    let u := ((c x).U (T (P.f x) w)).val
    let v := obs c x (mvfderiv 𝓘(ℝ,B) T (P.f x) s w)
    HamiltonianJet ((shiftedHorizontal P H θ θbar hs).unshift (inducedJ P H) (realHiggs P θ))
      x s (fiberHermitian P g x) m (((c x).direction r).inModel m) (-(u + u))
      ((c x).μ ⁅real (c x).A (c x).D s,-(u + u)⁆ + -(v + v)) (fun y => k y w) := by
  dsimp only
  constructor
  · rw [heq.self_of_nhds, h.at_center]
    change -(obs c x _ + obs c x _) = (c x).μ _
    rw [obs_eq, map_neg, map_add]
    rfl
  · exact ((h.regularity hd heq).mdifferentiableAt (by simp)).clm_apply mdifferentiableAt_const
  · rw [shifted_unshift, h.derivative hd heq]
    rw [show bundleD (B := B) (V := V) P.f x (H.lift x s) = s from H.right x s,
      h.horizontal, lie_neg, lie_add, map_neg, map_add]
    ring
  · intro z
    rw [h.derivative hd heq]
    have hz : bundleD (B := B) (V := V) P.f x z.val = 0 := z.property
    have hz' : mvfderiv 𝓘(ℝ,B) T (P.f x) (bundleD (B := B) (V := V) P.f x z.val) = 0 :=
      (congrArg (mvfderiv 𝓘(ℝ,B) T (P.f x)) (show (bundleD (B := B) (V := V) P.f x z.val :
        TangentSpace 𝓘(ℝ,B) (P.f x)) = 0 from hz)).trans (map_zero _)
    rw [hz', zero_apply, map_zero, zero_add, h.vertical]
    rw [map_neg, map_add, symp, inner_neg_right, inner_add_right, Complex.neg_im, Complex.add_im]
    have key (u : L x) :
        (inner ℂ (m.toEuclidean z) (((c x).direction r).inModel m |>.ev u)).im =
          g.omegaRel.form x z (realVertical P x ((c x).ev u)) := by
      change (inner ℂ (m.toEuclidean z)
        (m.toEuclidean (realVertical P x ((c x).ev u)))).im = _
      rw [m.isometric, fiberHermitian_im]
    rw [key]

include h hd heq in
/-- Parallelism on U implies the two graph tests in every compatible
coordinate system. The correction is the comoment of the common
second derivative applied to the two coordinate directions. -/
theorem chartTests (hs : SmoothConjugateField P θbar)
    (m : Hermitian.Model (fiberHermitian P g x) (firstDim P x))
    (r v w : B)
    (hv : T (P.f x) v = r) (hw : T (P.f x) w = Complex.I • r)
    (symm : mvfderiv 𝓘(ℝ,B) T (P.f x) r w =
      mvfderiv 𝓘(ℝ,B) T (P.f x) (Complex.I • r) v) :
    ChartTests ((shiftedHorizontal P H θ θbar hs).unshift (inducedJ P H) (realHiggs P θ))
      x r k (fiberHermitian P g x) m (((c x).direction r).inModel m) v w := by
  let u := obs c x (mvfderiv 𝓘(ℝ,B) T (P.f x) r w)
  refine ⟨-(u + u), ?_, ?_⟩
  · have e := h.jet hd heq hs m r r w
    dsimp only at e
    rw [hw, neg_add] at e
    exact e
  · have e := h.jet hd heq hs m r (Complex.I • r) v
    dsimp only at e
    rw [hv, real_rotated, ← symm] at e
    exact e

end ParallelGerm
end Hamiltonian
end NonlinearBKNMorphism.Graphs
