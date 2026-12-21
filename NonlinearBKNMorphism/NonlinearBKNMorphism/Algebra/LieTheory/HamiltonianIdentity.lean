import Mathlib.Algebra.Lie.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# The first nonlinear Kähler identity in a unitary direction

We work at the level of brackets of local lifts, modulo the vertical
antiholomorphic fields. In this description the lifts of the coordinate
fields commute on the base, so the curvature is the bracket of their lifts.
The use of a Lie algebra here is local. No Lie group integrating the
Hamiltonian fields, or global group presentation of the bundle, is needed.

The sign of the symplectic form is important. Mathlib's inner product
is linear in its second variable, hence ω(X,Y) = Im ⟪X,Y⟫.
-/

noncomputable section
namespace NonlinearBKNMorphism.Coupling

open Complex
open scoped InnerProductSpace

variable {E L : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [LieRing L] [LieAlgebra ℂ L]

/-- The norm identity in one direction. This applies to arbitrary tangent
vectors in the Hermitian fiber, without a finite dimensionality condition. -/
theorem higgs_norm_identity (x y : E) :
    ‖-x + I • y‖ ^ 2 - ‖x + I • y‖ ^ 2 = 4 * (⟪x, y⟫_ℂ).im := by
  rw [@norm_add_sq ℂ _ _ _ _ (-x), @norm_add_sq ℂ _ _ _ _ x, norm_neg,
    inner_neg_left, inner_smul_right]
  simp only [Complex.neg_re, Complex.I_mul_re, RCLike.re_to_complex]
  ring

/-- The (1,0) coefficient of the realification evaluated on the real pair
(e,Je), for Z the mixed coefficient on (∂,∂̄). -/
def diag (Z : L) : L := -(I • Z + I • Z)

theorem diag_add (x y : L) : diag (x + y) = diag x + diag y := by
  unfold diag
  rw [smul_add]
  abel

@[simp] theorem diag_zero : diag (0 : L) = 0 := by simp [diag]

/-- A complex bracket computation before taking the realification. -/
theorem theta_bracket (X Y : L) :
    ⁅X + I • Y, -X + I • Y⁆ = I • ⁅X, Y⁆ + I • ⁅X, Y⁆ := by
  simp only [add_lie, lie_add, lie_neg, lie_smul, smul_lie, lie_self,
    smul_zero, zero_add, add_zero, ← smul_neg, lie_skew X Y]

theorem diag_theta_bracket (X Y : L) :
    diag ⁅X + I • Y, -X + I • Y⁆ = ⁅X, Y⁆ + ⁅X, Y⁆ + (⁅X, Y⁆ + ⁅X, Y⁆) := by
  rw [theta_bracket]
  simp only [diag, smul_add, smul_smul, I_mul_I, neg_smul, one_smul]
  abel

/-- The two horizontal lifts are A, B. The real Hamiltonian fields X and Y
are identified with their (1,0) parts. Only these fields, their brackets,
and the curvature enter the comoment evaluation. The linear maps are
extended off their natural domains for bookkeeping, as justified below. -/
structure Direction (E L : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [LieRing L] [LieAlgebra ℂ L] [Module ℝ L] where
  A : L
  B : L
  X : L
  Y : L
  k : Submodule ℝ L
  totallyReal : ∀ z ∈ k, I • z ∈ k → z = 0
  x_mem : X ∈ k
  y_mem : Y ∈ k
  ev : L →ₗ[ℂ] E
  μ : L →ₗ[ℝ] ℝ
  equivariant : ∀ x ∈ k, ∀ y ∈ k, μ ⁅x, y⁆ = (⟪ev x, ev y⟫_ℂ).im

/-- Evaluation and comoment functionals on subspaces can indeed be used
in the unrestricted notation above, even in infinite dimension. -/
theorem extend_on_subspace {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] {p : Submodule K V} (f : p →ₗ[K] W) :
    ∃ g : V →ₗ[K] W, ∀ x : p, g x = f x := by
  obtain ⟨g, h⟩ := f.exists_extend
  exact ⟨g, fun x => LinearMap.congr_fun h x⟩

variable [Module ℝ L]

namespace Direction
variable (d : Direction E L)

def theta : L := d.X + I • d.Y
def thetaBar : L := -d.X + I • d.Y

def curvature : L := ⁅d.A + d.theta, d.B + d.thetaBar⁆
def pseudoPrime : L := ⁅d.A, d.thetaBar⁆
def pseudoDouble : L := ⁅d.theta, d.B⁆

/-- Preservation by the real lifts of ∂x and ∂y. -/
def Preserves : Prop :=
  ∀ v ∈ d.k, ⁅d.A + d.B, v⁆ ∈ d.k ∧ ⁅I • (d.A - d.B), v⁆ ∈ d.k

/-- The norm difference written as a comoment. -/
theorem higgs_comoment :
    ‖d.ev d.thetaBar‖ ^ 2 - ‖d.ev d.theta‖ ^ 2 =
      d.μ (diag ⁅d.theta, d.thetaBar⁆) := by
  simp only [theta, thetaBar, map_add, map_neg, map_smul, higgs_norm_identity,
    diag_theta_bracket, d.equivariant d.X d.x_mem d.Y d.y_mem]
  ring

/-- The mixed curvature decomposition for arbitrary local lifts. -/
theorem curvature_decomposition :
    d.curvature = ⁅d.A, d.B⁆ + d.pseudoPrime + d.pseudoDouble +
      ⁅d.theta, d.thetaBar⁆ := by
  simp only [curvature, pseudoPrime, pseudoDouble, add_lie, lie_add]
  abel

/-- The real form conjugation, expressed without choosing a basis. The
indices in the two terms are exchanged when the lifts belong to distinct
coordinate directions. Here A,B are the two lifts of one such pair,
X,Y the field components in the other direction. -/
theorem conjugate_components (h : d.Preserves) :
    d.pseudoPrime + d.pseudoDouble ∈ d.k ∧
    I • (d.pseudoPrime - d.pseudoDouble) ∈ d.k := by
  obtain ⟨hx, hx'⟩ := h d.X d.x_mem
  obtain ⟨hy, hy'⟩ := h d.Y d.y_mem
  constructor
  · have key : d.pseudoPrime + d.pseudoDouble =
        -⁅d.A + d.B, d.X⁆ + ⁅I • (d.A - d.B), d.Y⁆ := by
      simp only [pseudoPrime, pseudoDouble, thetaBar, theta, add_lie, lie_add,
        lie_neg, lie_smul, smul_lie, sub_lie, smul_sub, smul_neg,
        ← lie_skew d.X d.B, ← lie_skew d.Y d.B]
      abel
    rw [key]
    exact d.k.add_mem (d.k.neg_mem hx) hy'
  · have key : I • (d.pseudoPrime - d.pseudoDouble) =
        -⁅I • (d.A - d.B), d.X⁆ - ⁅d.A + d.B, d.Y⁆ := by
      simp only [pseudoPrime, pseudoDouble, thetaBar, theta, add_lie, lie_add,
        lie_neg, lie_smul, smul_lie, sub_lie, smul_sub, smul_add, smul_neg,
        ← lie_skew d.X d.B, ← lie_skew d.Y d.B, smul_smul, I_mul_I, neg_smul, one_smul]
      abel
    rw [key]
    exact d.k.sub_mem (d.k.neg_mem hx') hy

/-- The conjugate pair comes from a single pair of real coefficients. -/
theorem pseudocurvature_conjugate [IsScalarTower ℝ ℂ L] (h : d.Preserves) :
    ∃ x ∈ d.k, ∃ y ∈ d.k, d.pseudoDouble = x + I • y ∧
      d.pseudoPrime = x - I • y := by
  obtain ⟨hu, hv⟩ := d.conjugate_components h
  refine ⟨_, d.k.smul_mem (2 : ℝ)⁻¹ hu, _, d.k.smul_mem (2 : ℝ)⁻¹ hv, ?_⟩
  rw [smul_comm I (2 : ℝ)⁻¹, smul_smul, I_mul_I, neg_smul, one_smul]
  constructor <;> module

theorem pseudo_vanish_iff (h : d.Preserves) :
    d.pseudoDouble = 0 ↔ d.pseudoPrime = 0 := by
  obtain ⟨hu, hv⟩ := d.conjugate_components h
  constructor
  · intro h0
    rw [h0, add_zero] at hu
    rw [h0, sub_zero] at hv
    exact d.totallyReal _ hu hv
  · intro h0
    rw [h0, zero_add] at hu
    rw [h0, zero_sub, smul_neg, neg_mem_iff] at hv
    exact d.totallyReal _ hu hv

end Direction

/-- The real version of the first Kähler identity, one unitary direction.
The two geometric inputs are Proposition 3.1 and minimal coupling.
The Higgs term is computed from the bracket and equivariance. -/
theorem real_identity (p q t b : E) (U H Z : ℝ) (d : Direction E L)
    (ht : t = d.ev d.theta) (hb : b = d.ev d.thetaBar)
    (hBKN : ‖p‖^2 - ‖q‖^2 = U - H)
    (hMin : H = -d.μ (diag ⁅d.A, d.B⁆) + Z) :
    ‖p‖^2 + ‖b‖^2 - (‖q‖^2 + ‖t‖^2) =
      U + d.μ (diag (⁅d.A, d.B⁆ + ⁅d.theta, d.thetaBar⁆)) - Z := by
  rw [ht, hb, diag_add, map_add]
  calc
    _ = (‖p‖^2 - ‖q‖^2) + (‖d.ev d.thetaBar‖^2 - ‖d.ev d.theta‖^2) := by ring
    _ = _ := by rw [hBKN, hMin, d.higgs_comoment]; ring

/-- The version involving the total curvature and both pseudocurvatures. -/
theorem kahler_identity (p q t b : E) (U H Z : ℝ) (d : Direction E L)
    (ht : t = d.ev d.theta) (hb : b = d.ev d.thetaBar)
    (hBKN : ‖p‖^2 - ‖q‖^2 = U - H)
    (hMin : H = -d.μ (diag ⁅d.A, d.B⁆) + Z) :
    ‖p‖^2 + ‖b‖^2 - (‖q‖^2 + ‖t‖^2) =
      U + d.μ (diag (d.curvature - d.pseudoPrime - d.pseudoDouble)) - Z := by
  rw [real_identity p q t b U H Z d ht hb hBKN hMin]
  have h : d.curvature - d.pseudoPrime - d.pseudoDouble =
      ⁅d.A, d.B⁆ + ⁅d.theta, d.thetaBar⁆ := by rw [d.curvature_decomposition]; abel
  rw [h]

/-- Harmonic specialization. The vanishing of the conjugate
pseudocurvature is derived from preservation of the real form. -/
theorem harmonic_identity (p q t b : E) (U H Z : ℝ) (d : Direction E L)
    (ht : t = d.ev d.theta) (hb : b = d.ev d.thetaBar)
    (hBKN : ‖p‖^2 - ‖q‖^2 = U - H)
    (hMin : H = -d.μ (diag ⁅d.A, d.B⁆) + Z)
    (hpres : d.Preserves) (hflat : d.curvature = 0) (hhiggs : d.pseudoDouble = 0) :
    ‖p‖^2 + ‖b‖^2 - (‖q‖^2 + ‖t‖^2) = U - Z := by
  rw [kahler_identity p q t b U H Z d ht hb hBKN hMin, hflat,
    (d.pseudo_vanish_iff hpres).mp hhiggs, hhiggs]
  simp

end NonlinearBKNMorphism.Coupling
