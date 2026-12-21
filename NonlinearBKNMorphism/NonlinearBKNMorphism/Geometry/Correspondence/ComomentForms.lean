import NonlinearBKNMorphism.Geometry.Correspondence.HamiltonianDirection
import NonlinearBKNMorphism.Geometry.Correspondence.GraphStokes
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# The comoment one-form in different base charts

The input is the parallel comoment on the real part U of the Higgs
field. In the two real directions K is given by −2U. The coordinate
change contributes an extra term to each horizontal derivative.
Symmetry of the second derivative cancels these terms.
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

/-- The differential of a parameter-dependent linear observable. -/
theorem eval_derivative {T D R : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]
    [TopologicalSpace D] [ChartedSpace T D] [NormedAddCommGroup R] [NormedSpace ℝ R]
    {h : D → R →L[ℝ] ℝ} {u : D → R} {x : D}
    (hh : MDifferentiableAt 𝓘(ℝ,T) 𝓘(ℝ,R →L[ℝ] ℝ) h x)
    (hu : MDifferentiableAt 𝓘(ℝ,T) 𝓘(ℝ,R) u x)
    (v : TangentSpace 𝓘(ℝ,T) x) :
    mvfderiv 𝓘(ℝ,T) (fun y => h y (u y)) x v =
      h x (mvfderiv 𝓘(ℝ,T) u x v) + mvfderiv 𝓘(ℝ,T) h x v (u x) := by
  let e (p : (R →L[ℝ] ℝ) × R) := p.1 p.2
  let p (y : D) := (h y, u y)
  have he : DifferentiableAt ℝ e (p x) := differentiableAt_fst.clm_apply differentiableAt_snd
  have hp := hh.prodMk hu
  have eq := mfderiv_prodMk hh hu
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at hp eq
  have h' := mfderiv_comp x (mdifferentiableAt_iff_differentiableAt.mpr he) hp
  rw [mfderiv_eq_fderiv, eq] at h'
  have l := (hasFDerivAt_fst (𝕜 := ℝ) (p := p x)).clm_apply hasFDerivAt_snd
  change HasFDerivAt e _ (p x) at l
  rw [l.fderiv] at h'
  exact DFunLike.congr_fun h' v

/-- Comoment applied to U in the chosen local identification. -/
def obs (x : X) : B →L[ℝ] ℝ :=
  ((c x).comoment.comp
    (((c x).k.inclusion (c x).inclusion).comp (c x).U)).toContinuousLinearMap

theorem obs_eq (x : X) (v : B) : obs c x v = (c x).μ ((c x).U v).val :=
  ((c x).mu_on _ ((c x).inclusion ((c x).U v).property)).symm

/-- The vertical Hamiltonian equation and parallelism on the generators
U(t). They involve no graph, degree, or derivatives of base frames. -/
structure ParallelAt (x : X) : Prop where
  diff : MDifferentiableAt 𝓘(ℝ,B × V) 𝓘(ℝ,B →L[ℝ] ℝ) (obs c) x
  vertical : ∀ z : verticalSpace B V P.f x, ∀ t : B,
    mvfderiv 𝓘(ℝ,B × V) (obs c) x z.val t =
      g.omegaRel.form x z (realVertical P x ((c x).ev ((c x).U t).val))
  horizontal : ∀ r t : B, mvfderiv 𝓘(ℝ,B × V) (obs c) x (H.lift x r) t =
    (c x).μ ⁅real (c x).A (c x).D r, ((c x).U t).val⁆

/-- The local comoment of K in coordinates with change of frame T. -/
def kForm (T : S → B →L[ℝ] B) (x : X) : B →L[ℝ] ℝ :=
  -((obs c x).comp (T (P.f x)) + (obs c x).comp (T (P.f x)))

variable {c} {x : X}

namespace ParallelAt

variable (h : ParallelAt c x)
    {T : S → B →L[ℝ] B}
    (hd : MDifferentiableAt 𝓘(ℝ,B) 𝓘(ℝ,B →L[ℝ] B) T (P.f x))

include h hd in
theorem derivative (w : B) (z : RealT B V x) :
    let t := T (P.f x) w
    let q := bundleD (B := B) (V := V) P.f x z
    let l := obs c x (mvfderiv 𝓘(ℝ,B) T (P.f x) q w) +
      mvfderiv 𝓘(ℝ,B × V) (obs c) x z t
    mvfderiv 𝓘(ℝ,B × V) (fun y => kForm c T y w) x z = -(l + l) := by
  let f (y : X) := T (P.f y) w
  have hf : MDifferentiableAt 𝓘(ℝ,B × V) 𝓘(ℝ,B) f x :=
    (hd.comp x (P.smooth.mdifferentiable (by decide) x)).clm_apply mdifferentiableAt_const
  have he : mvfderiv 𝓘(ℝ,B × V) f x z =
      mvfderiv 𝓘(ℝ,B) T (P.f x) (bundleD (B := B) (V := V) P.f x z) w := by
    let a : (B →L[ℝ] B) →L[ℝ] B := ContinuousLinearMap.apply ℝ B w
    have hg := mfderiv_comp x (mdifferentiableAt_iff_differentiableAt.mpr
      (a.differentiableAt (x := T (P.f x))))
      (hd.comp x (P.smooth.mdifferentiable (by decide) x))
    rw [mfderiv_eq_fderiv, a.hasFDerivAt.fderiv,
      mfderiv_comp x hd (P.smooth.mdifferentiable (by decide) x)] at hg
    exact DFunLike.congr_fun hg z
  let o (y : X) := obs c y (f y)
  have ho : MDifferentiableAt 𝓘(ℝ,B × V) 𝓘(ℝ) o x := h.diff.clm_apply hf
  change mvfderiv 𝓘(ℝ,B × V) (-(o + o)) x z = _
  rw [mvfderiv_neg, mvfderiv_add ho ho, neg_apply, add_apply]
  unfold o
  rw [eval_derivative h.diff hf, he]

include h hd in
theorem jet (hs : SmoothConjugateField P θbar)
    (m : Hermitian.Model (fiberHermitian P g x) (firstDim P x))
    (r s w : B) :
    let u := ((c x).U (T (P.f x) w)).val
    let v := obs c x (mvfderiv 𝓘(ℝ,B) T (P.f x) s w)
    HamiltonianJet ((shiftedHorizontal P H θ θbar hs).unshift (inducedJ P H) (realHiggs P θ))
      x s (fiberHermitian P g x) m (((c x).direction r).inModel m) (-(u + u))
      ((c x).μ ⁅real (c x).A (c x).D s,-(u + u)⁆ + -(v + v)) (fun y => kForm c T y w) := by
  dsimp only
  constructor
  · change -(obs c x _ + obs c x _) = (c x).μ _
    rw [obs_eq, map_neg, map_add]
    rfl
  · have ht := (hd.comp x (P.smooth.mdifferentiable (by decide) x)).clm_apply
      (mdifferentiableAt_const (c := w))
    exact ((h.diff.clm_apply ht).add (h.diff.clm_apply ht)).neg
  · rw [shifted_unshift, h.derivative hd]
    rw [show bundleD (B := B) (V := V) P.f x (H.lift x s) = s from H.right x s,
      h.horizontal, lie_neg, lie_add, map_neg, map_add]
    ring
  · intro z
    rw [h.derivative hd]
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

/-- Parallelism on U implies the two graph tests in every compatible
coordinate system. The correction is the comoment of the common
second derivative applied to the two coordinate directions. -/
theorem chartTests (h : ParallelAt c x) (hs : SmoothConjugateField P θbar)
    (m : Hermitian.Model (fiberHermitian P g x) (firstDim P x))
    (T : S → B →L[ℝ] B) (r v w : B)
    (hd : MDifferentiableAt 𝓘(ℝ,B) 𝓘(ℝ,B →L[ℝ] B) T (P.f x))
    (hv : T (P.f x) v = r) (hw : T (P.f x) w = Complex.I • r)
    (symm : mvfderiv 𝓘(ℝ,B) T (P.f x) r w =
      mvfderiv 𝓘(ℝ,B) T (P.f x) (Complex.I • r) v) :
    ChartTests ((shiftedHorizontal P H θ θbar hs).unshift (inducedJ P H) (realHiggs P θ))
      x r (kForm c T) (fiberHermitian P g x) m (((c x).direction r).inModel m) v w := by
  let u := obs c x (mvfderiv 𝓘(ℝ,B) T (P.f x) r w)
  refine ⟨-(u + u), ?_, ?_⟩
  · have e := h.jet hd hs m r r w
    dsimp only at e
    rw [hw, neg_add] at e
    exact e
  · have e := h.jet hd hs m r (Complex.I • r) v
    dsimp only at e
    rw [hv, real_rotated, ← symm] at e
    exact e

end ParallelAt
end Hamiltonian
end NonlinearBKNMorphism.Graphs
