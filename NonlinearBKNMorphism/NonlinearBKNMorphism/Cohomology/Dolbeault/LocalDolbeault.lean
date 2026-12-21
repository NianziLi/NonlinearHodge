import Mathlib.Analysis.Complex.Conformal
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# The local Dolbeault differential in Theorem 3.5

In a holomorphic frame the tensor `γ = ∇ - σ` is represented by its coefficient
function Γ. Its Dolbeault derivative on a real tangent direction v is the
antilinear part of its real Fréchet derivative: (DΓ(v) + i DΓ(iv))/2.
All calculations are on coordinate spaces. On an open chart the functions can
be represented by arbitrary extensions, since the differential depends only on
the germ. The codomain may, for example, be a complex matrix space.
-/

noncomputable section

namespace NonlinearHodge.PaperGeometry.LocalDolbeault

open Complex ComplexConjugate

variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedSpace ℂ G] [IsScalarTower ℝ ℂ G]

/-- The antilinear summand of a real continuous linear map, as a real map. -/
def antiPart (L : E →L[ℝ] F) : E →L[ℝ] F :=
  (2 : ℂ)⁻¹ • (L + I • L.comp (I • ContinuousLinearMap.id ℝ E))

theorem antiPart_apply (L : E →L[ℝ] F) (v : E) :
    antiPart L v = (2 : ℂ)⁻¹ • (L v + I • L (I • v)) := rfl

/-- The coordinate Dolbeault derivative. Smoothness follows from the geometric
connection in its intended application. -/
def dbar (f : E → F) (x : E) : E →L[ℝ] F := antiPart (fderiv ℝ f x)

theorem antiPart_apply_I (L : E →L[ℝ] F) (v : E) :
    antiPart L (I • v) = -(I • antiPart L v) := by
  calc
    _ = (2 : ℂ)⁻¹ • (-(I • (L v + I • L (I • v)))) := by
      simp only [antiPart_apply, smul_add, smul_neg, smul_smul, I_mul_I, neg_one_smul,
        map_neg, neg_add_rev, neg_neg]
    _ = _ := by rw [smul_neg, smul_comm (2 : ℂ)⁻¹ I]; rfl


/-- The full complex-antilinearity law for the projected derivative. -/
theorem antiPart_smul (L : E →L[ℝ] F) (c : ℂ) (v : E) :
    antiPart L (c • v) = conj c • antiPart L v := by
  have realScalar (r : ℝ) (w : E) :
      antiPart L ((r : ℂ) • w) = (r : ℂ) • antiPart L w := by
    calc
      _ = antiPart L (r • w) := congrArg (antiPart L) (RCLike.real_smul_eq_coe_smul (K := ℂ) r w).symm
      _ = r • antiPart L w := (antiPart L).map_smul r w
      _ = _ := RCLike.real_smul_eq_coe_smul (K := ℂ) r (antiPart L w)
  calc
    _ = antiPart L (((c.re : ℂ) + (c.im : ℂ) * I) • v) := by rw [Complex.re_add_im]
    _ = conj ((c.re : ℂ) + (c.im : ℂ) * I) • antiPart L v := by
      simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I, add_smul,
        mul_smul, realScalar, antiPart_apply_I, smul_neg, neg_smul]
    _ = _ := by rw [Complex.re_add_im]

theorem antiPart_restrictScalars (L : E →L[ℂ] F) : antiPart (L.restrictScalars ℝ) = 0 := by
  ext v
  change (2 : ℂ)⁻¹ • (L v + I • L (I • v)) = 0
  rw [map_smul, smul_smul, I_mul_I, neg_one_smul, add_neg_cancel, smul_zero]

theorem dbar_eq_zero_of_differentiableAt {f : E → F} {x : E}
    (h : DifferentiableAt ℂ f x) : dbar f x = 0 := by
  rw [dbar, h.fderiv_restrictScalars ℝ, antiPart_restrictScalars]

theorem dbar_sub_holomorphic {f h : E → F} {x : E}
    (hf : DifferentiableAt ℝ f x) (hh : DifferentiableAt ℂ h x) :
    dbar (fun y => f y - h y) x = dbar f x := by
  ext v
  rw [dbar, fderiv_fun_sub hf (hh.restrictScalars ℝ)]
  have hz := congrArg (fun L : E →L[ℝ] F => L v) (dbar_eq_zero_of_differentiableAt hh)
  change antiPart (fderiv ℝ h x) v = 0 at hz
  change antiPart (fderiv ℝ f x - fderiv ℝ h x) v = antiPart (fderiv ℝ f x) v
  simp only [antiPart_apply, sub_apply, smul_sub] at hz ⊢
  rw [sub_add_sub_comm, smul_sub, hz, sub_zero]

/-- Holomorphic coordinate changes act on the direction of a (0,1)-form
through their complex differential. -/
theorem dbar_comp_holomorphic {f : F → G} {g : E → F} {x : E}
    (hf : DifferentiableAt ℝ f (g x)) (hg : DifferentiableAt ℂ g x) (v : E) :
    dbar (f ∘ g) x v = dbar f (g x) (fderiv ℂ g x v) := by
  rw [dbar, fderiv_comp x hf (hg.restrictScalars ℝ), hg.fderiv_restrictScalars ℝ]
  change (2 : ℂ)⁻¹ • (fderiv ℝ f (g x) (fderiv ℂ g x v) +
    I • fderiv ℝ f (g x) (fderiv ℂ g x (I • v))) = _
  rw [map_smul]
  rfl

/-- Partial antiholomorphic derivatives in the base and fiber directions add
to the full coefficient derivative. Both partials are evaluated at the same
point, in the layout (base, fiber). -/
theorem dbar_eq_base_add_vertical (f : E × F → G) (x v : E × F) :
    dbar f x v = dbar f x (v.1, 0) + dbar f x (0, v.2) := by
  rw [← map_add]
  congr 1
  ext <;> simp



/-- Holomorphic postcomposition commutes with ∂̄ by its complex differential. -/
theorem dbar_holomorphic_comp {f : E → F} {g : F → G} {x : E}
    (hg : DifferentiableAt ℂ g (f x)) (hf : DifferentiableAt ℝ f x) (v : E) :
    dbar (g ∘ f) x v = fderiv ℂ g (f x) (dbar f x v) := by
  rw [dbar, fderiv_comp x (hg.restrictScalars ℝ) hf, hg.fderiv_restrictScalars ℝ]
  change (2 : ℂ)⁻¹ • (fderiv ℂ g (f x) (fderiv ℝ f x v) +
    I • fderiv ℂ g (f x) (fderiv ℝ f x (I • v))) =
    fderiv ℂ g (f x) ((2 : ℂ)⁻¹ • (fderiv ℝ f x v + I • fderiv ℝ f x (I • v)))
  simp only [map_smul, map_add]

theorem dbar_prodMk {f : E → F} {g : E → G} {x : E}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (v : E) :
    dbar (fun y => (f y, g y)) x v = (dbar f x v, dbar g x v) := by
  unfold dbar
  rw [hf.fderiv_prodMk hg]
  rfl

/-- In a holomorphic coefficient frame, ∂̄ differentiates the coefficients.
A variable holomorphic frame change may be a rectangular matrix as well. -/
theorem dbar_frame {a : E → F →L[ℂ] G} {f : E → F} {x : E}
    (ha : DifferentiableAt ℂ a x) (hf : DifferentiableAt ℝ f x) (v : E) :
    dbar (fun y => a y (f y)) x v = a x (dbar f x v) := by
  have ev := (isBoundedBilinearMap_apply (𝕜 := ℂ) (E := F) (F := G)).hasFDerivAt (a x, f x)
  have h := dbar_holomorphic_comp (f := fun y => (a y, f y)) ev.differentiableAt
    ((ha.restrictScalars ℝ).prodMk hf) v
  rw [ev.fderiv, dbar_prodMk (ha.restrictScalars ℝ) hf, dbar_eq_zero_of_differentiableAt ha] at h
  simpa [Function.comp_def] using h

/-- A coefficient function may be replaced by any other extension of its germ. -/
theorem dbar_congr_germ {f g : E → F} {x : E} (h : f =ᶠ[nhds x] g) :
    dbar f x = dbar g x := by
  unfold dbar
  rw [h.fderiv_eq]

/-- The vertical coordinate derivative is the derivative of the actual fiber slice. -/
theorem dbar_verticalSlice {f : E × F → G} {b : E} {z : F}
    (hf : DifferentiableAt ℝ f (b,z)) (v : F) :
    dbar (fun w => f (b,w)) z v = dbar f (b,z) (0,v) := by
  have hg := hasFDerivAt_prodMk_right (𝕜 := ℂ) b z
  have h := dbar_comp_holomorphic (f := f) hf hg.differentiableAt v
  rw [hg.fderiv] at h
  exact h

/-- The base coordinate derivative is the derivative of the slice at fixed fiber coordinate. -/
theorem dbar_baseSlice {f : E × F → G} {b : E} {z : F}
    (hf : DifferentiableAt ℝ f (b,z)) (u : E) :
    dbar (fun s => f (s,z)) b u = dbar f (b,z) (u,0) := by
  have hg := hasFDerivAt_prodMk_left (𝕜 := ℂ) b z
  have h := dbar_comp_holomorphic (f := f) (g := fun s => (s,z)) hf hg.differentiableAt u
  rw [hg.fderiv] at h
  exact h

end NonlinearHodge.PaperGeometry.LocalDolbeault
