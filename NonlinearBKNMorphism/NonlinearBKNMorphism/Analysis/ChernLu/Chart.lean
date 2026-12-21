module
public import NonlinearBKNMorphism.Analysis.ChernLu.Bochner
import all NonlinearBKNMorphism.Analysis.ChernLu.Bochner
public import NonlinearBKNMorphism.Analysis.Schwarz.OmoriYau
import all NonlinearBKNMorphism.Analysis.Schwarz.OmoriYau

/-!
# The extension class and the relative Chern–Lu formula

The extension calculation uses a holomorphic chart. For the second
derivative, the frame in the tensor product is unitary and need not be
holomorphic. Each computation only requires a germ at the point.
-/
public noncomputable section
open Filter Complex
open scoped Topology RealInnerProductSpace

namespace NonlinearBKNMorphism.ChernLu

variable {E W V : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- Antiholomorphic component in the direction v. -/
def dbar (f : E → V) (x v : E) : V :=
  (2 : ℝ)⁻¹ • (fderiv ℝ f x v + I • fderiv ℝ f x (I • v))

theorem dbar_of_hol {f : E → V} {x : E} (h : DifferentiableAt ℂ f x) (v : E) :
    dbar f x v = 0 := by
  rw [dbar, h.fderiv_restrictScalars ℝ]
  simp [smul_smul]

/-- In adapted coordinates write u=(id,φ) and H(e)=(e,Γ(e)).
Here Γ is the vertical component for one fixed coordinate vector e. -/
def partialSection (φ : E → V) (Γ : E × V → V) (e y : E) : V :=
  fderiv ℂ φ y e - Γ (y, φ y)

/-- Proposition 3.14. The minus sign comes from subtracting H. -/
theorem extension_defect {φ : E → V} {Γ : E × V → V} {x : E}
    (hφ : ContDiffAt ℂ 2 φ x) (hΓ : DifferentiableAt ℝ Γ (x, φ x)) (e v : E) :
    dbar (partialSection φ Γ e) x v = -dbar Γ (x, φ x) (v, fderiv ℂ φ x v) := by
  let u : E → E × V := fun y => (y, φ y)
  have hu : DifferentiableAt ℂ u x :=
    differentiableAt_id.prodMk (hφ.differentiableAt (by norm_num))
  have hd : DifferentiableAt ℂ (fun y => fderiv ℂ φ y e) x :=
    ((hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).clm_apply
      (differentiableAt_const _)
  have huv : fderiv ℂ u x v = (v, fderiv ℂ φ x v) := by
    rw [show fderiv ℂ u x = _ from (hasFDerivAt_id (𝕜 := ℂ) x |>.prodMk
      (hφ.differentiableAt (by norm_num)).hasFDerivAt).fderiv]
    rfl
  change dbar ((fun y => fderiv ℂ φ y e) - Γ ∘ u) x v = _
  rw [dbar, fderiv_sub (hd.restrictScalars ℝ) (hΓ.comp x (hu.restrictScalars ℝ)),
    fderiv_comp x hΓ (hu.restrictScalars ℝ), hu.fderiv_restrictScalars ℝ,
    hd.fderiv_restrictScalars ℝ, dbar]
  simp only [sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
    huv, map_smul, smul_sub, smul_smul, I_mul_I, neg_smul, one_smul]
  module

theorem partial_holomorphic {φ : E → V} {Γ : E × V → V} {x : E}
    (hφ : ContDiffAt ℂ 2 φ x) (hΓ : DifferentiableAt ℂ Γ (x, φ x)) (e : E) :
    DifferentiableAt ℂ (partialSection φ Γ e) x := by
  exact (((hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt
    (by norm_num)).clm_apply (differentiableAt_const _)).sub
      (hΓ.comp x (differentiableAt_id.prodMk (hφ.differentiableAt (by norm_num))))

local instance : InnerProductSpace ℝ W := InnerProductSpace.rclikeToReal ℂ W

/-- The tensor-product curvature formula, with the two connection
coefficients acting on the different tensor factors. -/
theorem tensor_curv {A B C D : E → W →L[ℝ] W} {x : E}
    (hA : DifferentiableAt ℝ A x) (hB : DifferentiableAt ℝ B x)
    (hC : DifferentiableAt ℝ C x) (hD : DifferentiableAt ℝ D x)
    (hAD : ∀ z, A x (D x z) = D x (A x z)) (hBC : ∀ z, B x (C x z) = C x (B x z))
    (v w : E) (z : W) :
    curv (A+C) (B+D) v w x z = curv A B v w x z + curv C D v w x z := by
  simp only [curv, fderiv_add hA hC, fderiv_add hB hD, Pi.add_apply, add_apply,
    map_add, hAD, hBC]
  abel

variable {M ι : Type*} [TopologicalSpace M] [ChartedSpace E M] [Fintype ι]

/-- A local presentation in the frame of a Hermitian vector bundle.
The coefficients X and Y correspond to ∂xᵢ and ∂yᵢ. Holomorphicity of
the section in this frame is the covariant Cauchy–Riemann equation. -/
structure HolomorphicAt (B : M → Module.Basis ι ℂ E) (p : M)
    (a : E → W) (X Y : ι → E → W →L[ℝ] W) : Prop where
  smooth : ContDiffAt ℝ 2 a (chartAt E p p)
  unitaryX : ∀ i, UnitaryAt (X i) (chartAt E p p)
  unitaryY : ∀ i, UnitaryAt (Y i) (chartAt E p p)
  cr : ∀ i, cov (Y i) (I • B p i) a =ᶠ[𝓝 (chartAt E p p)] I • cov (X i) (B p i) a

/-- Proposition 3.14, pointwise Bochner formula in a chart.
The local frame need only represent the norm on a neighbourhood. -/
theorem bochner {B : M → Module.Basis ι ℂ E} {p : M}
    {a : E → W} {X Y : ι → E → W →L[ℝ] W} (h : HolomorphicAt B p a X Y)
    {e : M → ℝ} (he : e ∘ (chartAt E p).symm =ᶠ[𝓝 (chartAt E p p)]
      fun x => ‖a x‖ ^ 2) :
    Schwarz.laplacian B e p =
      2 * ∑ i, ‖cov (X i) (B p i) a (chartAt E p p)‖ ^ 2 +
      ∑ i, ⟪(-I) • curv (X i) (Y i) (B p i) (I • B p i) (chartAt E p p) (a (chartAt E p p)),
        a (chartAt E p p)⟫ := by
  let x := chartAt E p p
  have hd (v : E) :
      deriv (deriv (e ∘ Schwarz.chartLine p v)) 0 = secondNorm a x v := by
    have line : Tendsto (fun s : ℝ => x + s • v) (𝓝 0) (𝓝 x) := by
      simpa using (show Continuous (fun s : ℝ => x + s • v) by fun_prop).tendsto 0
    exact (he.comp_tendsto line).deriv.deriv_eq
  rw [Schwarz.laplacian, Fintype.sum_prod_type, Finset.sum_div, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Fintype.sum_bool, Schwarz.axis, Bool.false_eq_true, ite_false, ite_true, hd]
  exact bochner_plane h.smooth (h.unitaryX i) (h.unitaryY i) (h.cr i)

end NonlinearBKNMorphism.ChernLu
