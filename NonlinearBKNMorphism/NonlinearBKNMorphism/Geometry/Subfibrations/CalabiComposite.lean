import NonlinearBKNMorphism.Geometry.Subfibrations.LeviForm
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
# Real chain rules for the Calabi potential

We use the normalization dᶜf = −df ∘ J of the Levi form. Both real
derivatives of the squared radius enter the second derivative term.
-/

noncomputable section
namespace NonlinearBKNMorphism.Subfibrations.Calabi

open Filter Complex
open scoped Topology ContDiff Manifold

variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]

theorem hessian_comp {r : D → ℝ} {x : D} {f : ℝ → ℝ}
    (hr : ContDiffAt ℝ ∞ r x) (hf : ContDiffAt ℝ ∞ f (r x)) (v : D) :
    fderiv ℝ (fderiv ℝ (f ∘ r)) x v v =
      deriv f (r x) * fderiv ℝ (fderiv ℝ r) x v v +
        deriv (deriv f) (r x) * (fderiv ℝ r x v)^2 := by
  have he : fderiv ℝ (f ∘ r) =ᶠ[𝓝 x] (deriv f ∘ r) • fderiv ℝ r := by
    filter_upwards [(hr.of_le (m := 1) (by simp)).eventually (by simp),
      hr.continuousAt.eventually ((hf.of_le (m := 1) (by simp)).eventually (by simp))]
      with y hy h
    exact ((h.differentiableAt one_ne_zero).hasDerivAt.comp_hasFDerivAt y
      (hy.differentiableAt one_ne_zero).hasFDerivAt).fderiv
  have hd := ((hf.derivWithin (m := 1) (by simp)).differentiableAt one_ne_zero).hasDerivAt
    |>.comp_hasFDerivAt x (hr.differentiableAt (by simp)).hasFDerivAt
  have hr' := (hr.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero
  rw [he.fderiv_eq,(hd.smul hr'.hasFDerivAt).fderiv]
  simp only [add_apply,smul_apply,
    ContinuousLinearMap.smulRight_apply,Function.comp_apply,smul_eq_mul]
  ring

variable [NormedSpace ℂ D] [IsScalarTower ℝ ℂ D]

theorem levi_comp {r : D → ℝ} {x : D} {f : ℝ → ℝ}
    (hr : ContDiffAt ℝ ∞ r x) (hf : ContDiffAt ℝ ∞ f (r x)) (v : D) :
    levi (f ∘ r) x ![v,I • v] =
      deriv f (r x) * levi r x ![v,I • v] +
        deriv (deriv f) (r x) * ((fderiv ℝ r x v)^2 + (fderiv ℝ r x (I • v))^2) := by
  rw [levi_diag (hf.comp x hr),levi_diag hr,hessian_comp hr hf,hessian_comp hr hf]
  ring

variable {T : Type*} [TopologicalSpace T] [ChartedSpace D T] [IsManifold 𝓘(ℝ,D) ∞ T]

omit [NormedSpace ℂ D] [IsScalarTower ℝ ℂ D] in
private theorem coord_regular {r : T → ℝ} {x : T}
    (hr : ContMDiffAt 𝓘(ℝ,D) 𝓘(ℝ,ℝ) ∞ r x) :
    ContDiffAt ℝ ∞ (r ∘ (chartAt D x).symm) (chartAt D x x) := by
  let e := chartAt D x
  have hx : x ∈ e.source := mem_chart_source _ _
  have h := (contMDiffOn_chart_symm (I := 𝓘(ℝ,D)) (n := ∞) (x := x)).contMDiffAt
    (e.open_target.mem_nhds (e.map_source hx))
  exact contMDiffAt_iff_contDiffAt.mp (hr.comp_of_eq h (e.left_inv hx))

omit [NormedSpace ℂ D] [IsScalarTower ℝ ℂ D] in
theorem radial_deriv {r : T → ℝ} {x : T} {f : ℝ → ℝ}
    (hr : ContMDiffAt 𝓘(ℝ,D) 𝓘(ℝ,ℝ) ∞ r x)
    (hf : ContDiffAt ℝ ∞ f (r x)) (v : D) :
    (show ℝ from mfderiv 𝓘(ℝ,D) 𝓘(ℝ,ℝ) (f ∘ r) x v) =
      deriv f (r x) * (show ℝ from mfderiv 𝓘(ℝ,D) 𝓘(ℝ,ℝ) r x v) := by
  have hc := hf.comp_contMDiffAt hr
  have hx := (chartAt D x).left_inv (mem_chart_source D x)
  have hd := ((hf.differentiableAt (by simp)).hasDerivAt.comp_hasFDerivAt_of_eq
    (chartAt D x x) ((coord_regular hr).differentiableAt (by simp)).hasFDerivAt
    (by simp only [Function.comp_apply,hx])).fderiv
  rw [deriv_inChart (hr.mdifferentiableAt (by simp))] at hd
  rw [← Function.comp_assoc,deriv_inChart (hc.mdifferentiableAt (by simp))] at hd
  exact DFunLike.congr_fun hd v

theorem ddc_comp {r : T → ℝ} {x : T} {f : ℝ → ℝ}
    (hr : ContMDiffAt 𝓘(ℝ,D) 𝓘(ℝ,ℝ) ∞ r x) (hf : ContDiffAt ℝ ∞ f (r x)) (v : D) :
    ddc D (f ∘ r) x ![v,(complexJ D T).J x v] =
      deriv f (r x) * ddc D r x ![v,(complexJ D T).J x v] +
        deriv (deriv f) (r x) *
          ((show ℝ from mfderiv 𝓘(ℝ,D) 𝓘(ℝ,ℝ) r x v)^2 +
            (show ℝ from mfderiv 𝓘(ℝ,D) 𝓘(ℝ,ℝ) r x ((complexJ D T).J x v))^2) := by
  have he : (r ∘ (chartAt D x).symm) (chartAt D x x) = r x :=
    congrArg r ((chartAt D x).left_inv (mem_chart_source _ _))
  have h := levi_comp (f := f) (coord_regular hr) (by rwa [he]) v
  rw [he,deriv_inChart (hr.mdifferentiableAt (by simp))] at h
  exact h

end NonlinearBKNMorphism.Subfibrations.Calabi
