import NonlinearBKNMorphism.Cohomology.Dolbeault.LocalDolbeault
import NonlinearBKNMorphism.Geometry.ComplexBundles.TangentForms
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # The degree-one Dolbeault derivative in holomorphic coordinates -/

noncomputable section

open Complex
open scoped ContDiff

namespace NonlinearHodge.PaperGeometry.LocalDolbeault

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]

/-- Exterior Dolbeault derivative on constant coordinate vectors. -/
def dbarOne (A : E → E → F) (x u v : E) : F :=
  dbar (fun z => A z v) x u - dbar (fun z => A z u) x v

theorem dbarOne_congr_germ {A B : E → E → F} {x : E}
    (h : ∀ w, (fun z => A z w) =ᶠ[nhds x] (fun z => B z w)) (u v : E) :
    dbarOne A x u v = dbarOne B x u v := by
  unfold dbarOne
  rw [dbar_congr_germ (h u), dbar_congr_germ (h v)]

theorem dbar_add {g h : E → F} {x : E} (hg : DifferentiableAt ℝ g x)
    (hh : DifferentiableAt ℝ h x) (v : E) :
    dbar (g + h) x v = dbar g x v + dbar h x v := by
  unfold dbar
  rw [fderiv_add hg hh]
  simp only [antiPart_apply, add_apply, smul_add]
  abel

theorem dbar_const_smul {g : E → F} {x : E} (hg : DifferentiableAt ℝ g x) (c : ℂ) (v : E) :
    dbar (c • g) x v = c • dbar g x v := by
  unfold dbar
  rw [fderiv_const_smul hg c]
  simp only [antiPart_apply, smul_apply, smul_add, smul_comm c I,
    smul_comm c ((2 : ℂ)⁻¹)]

section Alternating

open TangentForms

/-- Differentiating a (0,1)-form in its position variable gives a
conjugate-bilinear function of two constant directions. -/
def antiJacobian (A : E → AntiOne E F) (x : E)
    (hA : ∀ v, DifferentiableAt ℝ (fun z => A z v) x) : AntiOne E (AntiOne E F) where
  toFun u := {
    toFun := fun v => dbar (fun z => A z v) x u
    map_add' := by
      intro v w
      simpa only [map_add, Pi.add_def] using dbar_add (hA v) (hA w) u
    map_smul' := by
      intro c v
      simpa only [LinearMap.map_smulₛₗ, Pi.smul_def] using dbar_const_smul (hA v) (starRingEnd ℂ c) u }
  map_add' u v := LinearMap.ext (fun w => (dbar (fun z => A z w) x).map_add u v)
  map_smul' c u := LinearMap.ext (fun w => antiPart_smul _ c u)

/-- The actual conjugate-bilinear alternating tensor of degree two. -/
def dbarOneForm (A : E → AntiOne E F) (x : E) (hA : ∀ v, DifferentiableAt ℝ (fun z => A z v) x) :
    ↥(alternating (W := E) (K := F)) :=
  let J := antiJacobian A x hA
  ⟨J - J.flip, fun _ => sub_self _⟩

theorem dbarOneForm_apply (A : E → AntiOne E F) (x : E) (hA : ∀ v, DifferentiableAt ℝ (fun z => A z v) x)
    (u v : E) : (dbarOneForm A x hA).val u v = dbarOne (fun z => A z) x u v := rfl

end Alternating

private theorem derivative_dbar_eval {f : E → F} {x : E} (hf : ContDiffAt ℝ 2 f x)
    (w v : E) :
    fderiv ℝ (fun z => dbar f z v) x w =
      (2 : ℂ)⁻¹ • (fderiv ℝ (fderiv ℝ f) x w v +
        I • fderiv ℝ (fderiv ℝ f) x w (I • v)) := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have ev (a : E) := (ContinuousLinearMap.apply ℝ F a).hasFDerivAt.comp x hd.hasFDerivAt
  have h := ((ev v).add ((ev (I • v)).const_smul I)).const_smul ((2 : ℂ)⁻¹)
  exact DFunLike.congr_fun h.fderiv w

/-- Symmetry of the real second derivative gives the local Dolbeault
complex identity on arbitrary complex normed spaces. -/
theorem dbarOne_dbar {f : E → F} {x : E} (hf : ContDiffAt ℝ 2 f x) (u v : E) :
    dbarOne (fun z w => dbar f z w) x u v = 0 := by
  apply sub_eq_zero.mpr
  change (2 : ℂ)⁻¹ • (fderiv ℝ (fun z => dbar f z v) x u + I • fderiv ℝ (fun z => dbar f z v) x (I • u)) =
    (2 : ℂ)⁻¹ • (fderiv ℝ (fun z => dbar f z u) x v + I • fderiv ℝ (fun z => dbar f z u) x (I • v))
  simp only [derivative_dbar_eval hf]
  have h := hf.isSymmSndFDerivAt (by simp)
  rw [h.eq v u, h.eq v (I • u), h.eq (I • v) u, h.eq (I • v) (I • u)]
  simp only [smul_add, smul_smul]
  module

end NonlinearHodge.PaperGeometry.LocalDolbeault
