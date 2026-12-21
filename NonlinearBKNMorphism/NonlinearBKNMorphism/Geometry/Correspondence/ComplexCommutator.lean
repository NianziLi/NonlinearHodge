import NonlinearBKNMorphism.Geometry.Correspondence.FundamentalLie
import Mathlib.LinearAlgebra.BilinearMap

/-!
# Complex bilinearity of the bracket from conjugation

The commutator used for associated bundles is defined by two real
derivatives. In the identity chart it is the derivative of a map to
complex-linear operators, evaluated on the second tangent vector.
-/

noncomputable section
namespace NonlinearBKNMorphism.Coupling.Associated

open scoped Manifold Topology ContDiff

variable {G E : Type*} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E G]
    [LieGroup 𝓘(ℂ,E) ∞ G] [LieGroup 𝓘(ℝ,E) ∞ G]

local notation "R" => 𝓘(ℝ,E)
local notation "J" => 𝓘(ℂ,E)

private theorem adjoint_in_chart (g : G) (b : E) :
    let e := chartAt E (1 : G)
    fderiv ℂ (fun t => e (g * e.symm t * g⁻¹)) (e 1) b = adjoint E g b := by
  intro e
  let f : G → G := fun h => g * h * g⁻¹
  have h : f 1 = 1 := by simp [f]
  have hx : (1 : G) ∈ e.source := mem_chart_source _ _
  have hy : f 1 ∈ e.source := h.symm ▸ hx
  have hc : ContMDiff J J ∞ f := (contMDiff_const.mul contMDiff_id).mul contMDiff_const
  have hr : ContMDiff R R ∞ f := (contMDiff_const.mul contMDiff_id).mul contMDiff_const
  have d : DifferentiableAt ℂ (fun t => e (g * e.symm t * g⁻¹)) (e 1) := by
    have h₁ := ((mdifferentiable_chart (I := J) (1 : G)).mdifferentiableAt hy).comp
      1 (hc.mdifferentiable (by simp) 1)
    have h₂ := (mdifferentiable_chart (I := J) (1 : G)).symm.mdifferentiableAt (e.map_source hx)
    apply MDifferentiableAt.differentiableAt
    exact MDifferentiableAt.comp (g := ⇑e ∘ f) (e 1) (by rw [e.left_inv hx]; exact h₁) h₂
  have he := (mdifferentiable_chart (I := R) (1 : G)).mdifferentiableAt hy
  have hf := hr.mdifferentiable (by simp) 1
  refine (DFunLike.congr_fun (d.hasFDerivAt.restrictScalars ℝ).fderiv b).symm.trans ?_
  refine (coord_deriv (he.comp 1 hf) b).trans ?_
  refine (DFunLike.congr_fun (mfderiv_comp 1 he hf) b).trans ?_
  change mfderiv R R e (f 1) (adjoint E g b) = _
  rw [h]
  exact chart_self (1 : G) _

theorem adjoint_complex_smul (g : G) (c : ℂ) (b : E) :
    adjoint E g (c • b) = c • adjoint E g b := by
  rw [← adjoint_in_chart, ← adjoint_in_chart]
  exact map_smul _ _ _

/-- The bracket obtained from the real adjoint action of a complex
Lie group is complex bilinear. -/
theorem commutator_bilinear : IsBilinearMap ℂ (commutator G (L := E)) := by
  let e := chartAt E (1 : G)
  let p := e 1
  let f : E → E → E := fun z t => e (e.symm z * e.symm t * (e.symm z)⁻¹)
  let A : E → E →L[ℂ] E := fun z => fderiv ℂ (f z) p
  have h₀ : (1 : G) ∈ e.source := mem_chart_source _ _
  have hc : ContMDiffAt J J ∞ e.symm p :=
    (contMDiffOn_chart_symm (I := J) (x := (1 : G))).contMDiffAt
      (e.open_target.mem_nhds (e.map_source h₀))
  have hf : ContDiffAt ℂ ∞ (Function.uncurry f) (p,p) := by
    have hx : ContMDiffAt 𝓘(ℂ,E × E) J ∞ (fun t => e.symm t.1) (p,p) :=
      hc.comp (f := Prod.fst) (p,p) contDiffAt_fst.contMDiffAt
    have hy : ContMDiffAt 𝓘(ℂ,E × E) J ∞ (fun t => e.symm t.2) (p,p) :=
      hc.comp (f := Prod.snd) (p,p) contDiffAt_snd.contMDiffAt
    have hm : ContMDiffAt 𝓘(ℂ,E × E) J ∞
        (fun t => e.symm t.1 * e.symm t.2 * (e.symm t.1)⁻¹) (p,p) :=
      (hx.mul hy).mul hx.inv
    apply ContMDiffAt.contDiffAt
    refine ContMDiffAt.comp (g := ⇑e) (p,p) ?_ hm
    change ContMDiffAt J J ∞ e (e.symm (e 1) * e.symm (e 1) * (e.symm (e 1))⁻¹)
    rw [e.left_inv h₀, mul_one, mul_inv_cancel]
    exact (contMDiffOn_chart (I := J) (x := (1 : G))).contMDiffAt
      (e.open_source.mem_nhds h₀)
  have hA : ContDiffAt ℂ ∞ A p :=
    ContDiffAt.fderiv (f := f) (g := fun _ => p) hf contDiffAt_const (by simp)
  have he (a b : E) : commutator G a b = fderiv ℂ A p a b := by
    have hr := (smooth_adjoint_apply (K := G) b).mdifferentiable (by simp) 1
    have hb := (hA.differentiableAt (by simp)).hasFDerivAt.clm_apply (hasFDerivAt_const b p)
    have h : (fun g : G => adjoint E g b) ∘ e.symm = (fun z => A z b) :=
      funext fun z => (adjoint_in_chart (e.symm z) b).symm
    refine (coord_deriv hr a).symm.trans ?_
    change fderiv ℝ ((fun g : G => adjoint E g b) ∘ e.symm) p a = _
    rw [h]
    refine (DFunLike.congr_fun (hb.restrictScalars ℝ).fderiv a).trans ?_
    change A p 0 + fderiv ℂ A p a b = _
    rw [map_zero,zero_add]
  constructor
  · intro x y z
    rw [he,he,he,map_add]
    rfl
  · intro c x y
    rw [he,he,map_smul]
    rfl
  · intro x y z
    rw [he,he,he,map_add]
  · intro c x y
    rw [he,he,map_smul]

end NonlinearBKNMorphism.Coupling.Associated
