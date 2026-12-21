import NonlinearBKNMorphism.Geometry.Correspondence.BundleLifts
import NonlinearBKNMorphism.Analysis.Bochner.Operators

/-!
# Hermitian coordinates of the original fiberwise Kähler metric

The metric and its coordinates are used both for the smooth-section
criterion and for forming the direct sum of the two vertical spaces.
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

open NzLean.RelativelyKahlerFibrations.Definition42

variable (g : FiberwiseKahlerMetric P)

theorem realVertical_eq (x : X) (a : P.T10 x) :
    realVertical P x a = Bochner.realRepresentative x a := by
  apply Subtype.ext
  change vr a.val = _
  rw [Classical.choose_spec a.property]
  rfl

private theorem form_flip (x : X) (a b : verticalSpace B V P.f x) :
    g.omegaRel.form x b a = -g.omegaRel.form x a b := by
  have h := g.omegaRel.alternating x (a+b)
  simp only [map_add, LinearMap.add_apply, g.omegaRel.alternating] at h
  linarith

/-- The convention is complex linearity in the second entry. -/
def fiberHermitian (x : X) : Hermitian _ (P.J x) where
  form := LinearMap.mk₂ ℝ (fun a b =>
    (g.omegaRel.form x a (P.J x b) : ℂ) + (g.omegaRel.form x a b : ℂ) * Complex.I)
    (by intros; simp; ring) (by intros; simp; ring)
    (by intros; simp; ring) (by intros; simp; ring)
  linear_I a b := by
    simp only [LinearMap.mk₂_apply, P.square, map_neg, Complex.ofReal_neg]
    rw [mul_add, mul_left_comm Complex.I _ Complex.I, Complex.I_mul_I]
    ring
  symm a b := by
    have eq := g.omegaRel.invariant x (P.J x a) b
    rw [P.square, map_neg, LinearMap.neg_apply, form_flip P g x b (P.J x a)] at eq
    have hx : g.omegaRel.form x a (P.J x b) = g.omegaRel.form x b (P.J x a) :=
      by linarith only [eq]
    simp only [LinearMap.mk₂_apply, hx, star_add, star_mul, Complex.star_def, Complex.conj_ofReal,
      Complex.conj_I, map_neg, form_flip P g x a b, Complex.ofReal_neg]
    ring
  pos a ha := by
    simpa using (g.kahler (P.f x) ⟨x,rfl⟩).1 a ha

@[simp] theorem fiberHermitian_im (x : X) (a b : verticalSpace B V P.f x) :
    ((fiberHermitian P g x).form a b).im = g.omegaRel.form x a b := by
  simp [fiberHermitian]

theorem fiberHermitian_re (x : X) (a b : verticalSpace B V P.f x) :
    ((fiberHermitian P g x).form a b).re = g.omegaRel.form x a (P.J x b) := by
  simp [fiberHermitian]

variable {P} {g : FiberwiseKahlerMetric P} {n : ℕ} {x : X}

/-- Complex-linear coordinates of the actual (1,0) vertical tangent. -/
def fiberCoordinates (m : Hermitian.Model (fiberHermitian P g x) n) :
    P.T10 x →ₗ[ℂ] EuclideanSpace ℂ (Fin n) where
  toFun a := m.toEuclidean (realVertical P x a)
  map_add' a b := by
    rw [← map_add]
    apply congrArg m.toEuclidean
    apply Subtype.ext
    exact vr_add _ _
  map_smul' c a := by
    have eq : realVertical P x (c • a) = c.re • realVertical P x a +
        c.im • P.J x (realVertical P x a) := by
      rw [← realVertical_I]
      apply Subtype.ext
      change vr (c • a.val) = c.re • vr a.val + c.im • vr (Complex.I • a.val)
      rw [vr_smul, vr_smul, Complex.I_re, Complex.I_im, zero_smul, one_smul,
        zero_sub, smul_neg, sub_eq_add_neg]
    rw [eq, map_add, map_smul, map_smul, m.complex, RingHom.id_apply,
      ← Complex.coe_smul, ← Complex.coe_smul, smul_smul, ← add_smul, Complex.re_add_im]

theorem fiberCoordinates_norm (m : Hermitian.Model (fiberHermitian P g x) n) (a : P.T10 x) :
    ‖fiberCoordinates m a‖ ^ 2 = Bochner.verticalNormSq g x a := by
  change ‖m.toEuclidean (realVertical P x a)‖ ^ 2 = _
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), m.isometric]
  change ((fiberHermitian P g x).form (realVertical P x a) (realVertical P x a)).re = _
  rw [fiberHermitian_re, realVertical_eq]
  rfl

/-- The coordinates identify the whole holomorphic vertical tangent. -/
def fiberEquiv (m : Hermitian.Model (fiberHermitian P g x) n) :
    P.T10 x ≃ₗ[ℂ] EuclideanSpace ℂ (Fin n) :=
  LinearEquiv.ofBijective (fiberCoordinates m) (by
    constructor
    · intro a b h
      have he : realVertical P x a = realVertical P x b := m.toEuclidean.injective h
      rw [realVertical_eq, realVertical_eq] at he
      exact (Bochner.graph10_representative x a).symm.trans
        ((congrArg (graph10 P x) he).trans (Bochner.graph10_representative x b))
    · intro y
      refine ⟨graph10 P x (m.toEuclidean.symm y), ?_⟩
      change m.toEuclidean (realVertical P x _) = _
      rw [realVertical_eq, Bochner.realRepresentative_graph10, LinearEquiv.apply_symm_apply])

open Coupling
open SmoothMorphism

/-- Local lifts and Hamiltonian fields evaluated in the (1,0) vertical
tangent of the bundle. The real comoment is tested against the given
relative form. No Euclidean coordinates enter these data. -/
structure BundleDirection {P : ComplexFiberBundleOver B V X S Y}
    (g : FiberwiseKahlerMetric P) (x : X) (L : Type*)
    [LieRing L] [LieAlgebra ℂ L] [Module ℝ L] where
  A : L
  B : L
  U : L
  V : L
  k : Submodule ℝ L
  totallyReal : ∀ z ∈ k, Complex.I • z ∈ k → z = 0
  u_mem : U ∈ k
  v_mem : V ∈ k
  ev : L →ₗ[ℂ] P.T10 x
  μ : L →ₗ[ℝ] ℝ
  equivariant : ∀ p ∈ k, ∀ q ∈ k, μ ⁅p, q⁆ =
    g.omegaRel.form x (realVertical P x (ev p)) (realVertical P x (ev q))

def BundleDirection.inModel {L : Type*} [LieRing L] [LieAlgebra ℂ L] [Module ℝ L]
    (d : BundleDirection g x L) (m : Hermitian.Model (fiberHermitian P g x) n) :
    Direction (EuclideanSpace ℂ (Fin n)) L where
  A := d.A
  B := d.B
  X := d.U
  Y := d.V
  k := d.k
  totallyReal := d.totallyReal
  x_mem := d.u_mem
  y_mem := d.v_mem
  ev := (fiberCoordinates m).comp d.ev
  μ := d.μ
  equivariant p hp q hq := by
    change d.μ ⁅p,q⁆ = (inner ℂ (m.toEuclidean (realVertical P x (d.ev p)))
      (m.toEuclidean (realVertical P x (d.ev q)))).im
    rw [m.isometric, fiberHermitian_im, d.equivariant p hp q hq]

variable (g : FiberwiseKahlerMetric P) (H : RealConnection B V P.f)
  (θ : AlmostHiggsField P) (θbar : (x : X) → antiSpace B →ₗ[ℂ] P.T10 x)
  (Ω : (x : X) → RealT B V x →ₗ[ℝ] RealT B V x →ₗ[ℝ] ℝ)
  (ζ : S → B →ₗ[ℝ] B →ₗ[ℝ] ℝ)

/-- The original real connection and the two shifted splittings give
the Hamiltonian data used by the graph. In particular the two vertical
metric restrictions and the two orthogonality conditions come from the
same hypothesis as in the smooth-section identity. -/
def bundleFactorData {L : X → Type*}
    [∀ x, LieRing (L x)] [∀ x, LieAlgebra ℂ (L x)] [∀ x, Module ℝ (L x)]
    (hs : SmoothConjugateField P θbar) (hΩ : Bochner.Induces g H Ω)
    (d : (x : X) → B → BundleDirection g x (L x))
    (ht : ∀ x b, θ.field x b = (d x b).ev ((d x b).U + Complex.I • (d x b).V))
    (hb : ∀ x b, θbar x (baseBar b) = (d x b).ev (-(d x b).U + Complex.I • (d x b).V))
    (pr : ∀ x b z, z ∈ (d x b).k → ⁅(d x b).A + (d x b).B, z⁆ ∈ (d x b).k ∧
      ⁅Complex.I • ((d x b).A - (d x b).B), z⁆ ∈ (d x b).k)
    (flat : ∀ x b, ⁅(d x b).A + ((d x b).U + Complex.I • (d x b).V),
      (d x b).B + (-(d x b).U + Complex.I • (d x b).V)⁆ = 0)
    (pseudo : ∀ x b, ⁅(d x b).U + Complex.I • (d x b).V, (d x b).B⁆ = 0)
    (minimal : ∀ x b, Ω x (H.lift x b) (H.lift x (Complex.I • b)) =
      -(d x b).μ (diag ⁅(d x b).A, (d x b).B⁆) + ζ (P.f x) b (Complex.I • b))
    (m : (x : X) → Hermitian.Model (fiberHermitian P g x) (firstDim P x)) :
    FactorData (inducedJ P H) (realHiggs P θ) (shiftedHorizontal P H θ θbar hs)
      (fiberHermitian P g) m Ω ζ L where
  alt := hΩ.alternating
  res x v w := by rw [hΩ.restricts, fiberHermitian_im]
  orth x b v := by rw [shifted_unshift, hΩ.orthogonal]
  dir x b := (d x b).inModel (m x)
  theta x b := congrArg (fiberCoordinates (m x)) (ht x b)
  bar x b := by
    rw [shifted_anti]
    exact congrArg (fiberCoordinates (m x)) (hb x b)
  preserves := pr
  curvature := flat
  pseudo := pseudo
  coupling x b := by rw [shifted_unshift, shifted_unshift]; exact minimal x b

end NonlinearBKNMorphism.Graphs
