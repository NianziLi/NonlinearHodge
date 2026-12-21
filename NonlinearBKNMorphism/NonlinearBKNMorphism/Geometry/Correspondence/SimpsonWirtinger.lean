import NonlinearBKNMorphism.Geometry.HiggsBundles.HiggsWirtingerCalculus
import NonlinearBKNMorphism.Geometry.Correspondence.GroupFlatAt

/-! # Principal Simpson curvature in Dolbeault coordinates

The original flat-frame correction is the negative antilinear part.
After translating its centre to the origin this gives the right
Maurer–Cartan sign for the equation solved by the gauge.
-/

noncomputable section
namespace NonlinearBKNMorphism.Dolbeault

open NonlinearHodge.PaperGeometry NonlinearHodge.PaperGeometry.LocalDolbeault
open NzLean.ComplexGeometry.AssociatedBundle NzLean.DifferentialGeometry.Lemma232
open NzLean.NonlinearHarmonicMetrics.Lemma54
open scoped ContDiff ComplexConjugate Topology

universe u

section Model
variable {E H : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedSpace ℂ H]

/-- Antilinear part of the self-adjoint one-form in the flat frame. -/
def form01 (α : E → E →L[ℝ] H) (x v : E) : H :=
  coeff01 (α x v) (α x (Complex.I • v))

/-- Complex-linear part of the self-adjoint one-form in the flat frame. -/
def form10 (α : E → E →L[ℝ] H) (x v : E) : H :=
  coeff10 (α x v) (α x (Complex.I • v))

variable [IsScalarTower ℝ ℂ E] [IsScalarTower ℝ ℂ H]

omit [IsScalarTower ℝ ℂ E] in
theorem form01_smooth {α : E → E →L[ℝ] H} {x : E}
    (hα : ContDiffAt ℝ ∞ α x) (v : E) : ContDiffAt ℝ ∞ (fun y => form01 α y v) x := by
  have hI : ContDiffAt ℝ ∞ (fun _ : E => Complex.I) x := contDiffAt_const
  have hhalf : ContDiffAt ℝ ∞ (fun _ : E => (2 : ℂ)⁻¹) x := contDiffAt_const
  exact hhalf.smul ((hα.clm_apply contDiffAt_const).add (hI.smul (hα.clm_apply contDiffAt_const)))

omit [IsScalarTower ℝ ℂ E] in
theorem form10_smooth {α : E → E →L[ℝ] H} {x : E}
    (hα : ContDiffAt ℝ ∞ α x) (v : E) : ContDiffAt ℝ ∞ (fun y => form10 α y v) x := by
  have hI : ContDiffAt ℝ ∞ (fun _ : E => Complex.I) x := contDiffAt_const
  have hhalf : ContDiffAt ℝ ∞ (fun _ : E => (2 : ℂ)⁻¹) x := contDiffAt_const
  exact hhalf.smul ((hα.clm_apply contDiffAt_const).sub (hI.smul (hα.clm_apply contDiffAt_const)))

theorem delta_shift {f : E → H} {x : E} (hf : DifferentiableAt ℝ f x) (v : E) :
    delta false (fun z => f (x + z)) 0 v = barD f x v := by
  have hi : HasFDerivAt (fun z => x + z) (ContinuousLinearMap.id ℝ E) 0 :=
    (hasFDerivAt_id (𝕜 := ℝ) (0 : E)).const_add x
  have h : DifferentiableAt ℝ f (x + 0) := by simpa
  have he : fderiv ℝ (fun z => f (x + z)) 0 = fderiv ℝ f x := by
    have hd := (h.hasFDerivAt.comp 0 hi).fderiv
    rw [add_zero] at hd
    exact hd
  rw [delta_normalization, he, barD_eq_dbar]
  rfl

end Model

section Signs
variable {H : Type u} [NormedAddCommGroup H] [NormedSpace ℂ H]

private theorem bracket_neg_left (m : H × H → H) (a b : H) :
    algebraBracket m (-a) b = -algebraBracket m a b := by
  simp only [algebraBracket, fieldBracket, map_neg, fderiv_fun_neg, neg_apply]
  abel

private theorem bracket_neg_right (m : H × H → H) (a b : H) :
    algebraBracket m a (-b) = -algebraBracket m a b := by
  simp only [algebraBracket, fieldBracket, map_neg, fderiv_fun_neg, neg_apply]
  abel

end Signs

variable (S G : ComplexManifold.{u}) [Group G.carrier]
    [NormedSpace ℝ S.model] [IsScalarTower ℝ ℂ S.model]
    [NormedSpace ℝ G.model] [IsScalarTower ℝ ℂ G.model]
    {α : S.model → S.model →L[ℝ] G.model} {x : S.model}

theorem groupFlatAt_of_principal02 (hα : ContDiffAt ℝ ∞ α x)
    (h02 : ∀ u v, principal02 S G (fun w z => -form01 α (x + z) w) u v = 0) :
    GroupFlatAt (algebraBracket (unitProduct G)) (form01 α) x := by
  refine ⟨form01_smooth hα, fun u v => (antiPart (α x)).map_add u v,
    fun c v => antiPart_smul (α x) c v, ?_⟩
  intro u v
  have hd (w t : S.model) :
      delta false (fun z => -form01 α (x + z) w) 0 t =
        -barD (fun y => form01 α y w) x t := by
    rw [delta_shift (f := fun y => -form01 α y w) (x := x)
      ((form01_smooth hα w).differentiableAt (by simp)).neg]
    simp only [barD, fderiv_fun_neg, neg_apply, smul_neg, ← neg_add]
  have h := h02 u v
  rw [principal02, hd, hd, add_zero, bracket_neg_left, bracket_neg_right, neg_neg] at h
  rw [← neg_sub', neg_add_eq_zero] at h
  exact h

theorem barD_form10_of_principal11 (hα : ContDiffAt ℝ ∞ α x)
    (h11 : ∀ u v, principal11 S G (fun w z => -form01 α (x + z) w)
      (fun w z => form10 α (x + z) w) u v = 0) (u v : S.model) :
    barD (fun y => form10 α y v) x u =
      algebraBracket (unitProduct G) (form01 α x u) (form10 α x v) := by
  have h := h11 v u
  rw [principal11, delta_shift (f := fun y => form10 α y v) (x := x)
    ((form10_smooth hα v).differentiableAt (by simp)), add_zero,
    bracket_neg_left, ← sub_eq_add_neg, neg_eq_zero, sub_eq_zero] at h
  exact h

end NonlinearBKNMorphism.Dolbeault
