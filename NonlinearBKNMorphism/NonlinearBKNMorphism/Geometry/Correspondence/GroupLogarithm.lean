import NonlinearBKNMorphism.Geometry.Correspondence.EntireFlow
import NonlinearBKNMorphism.Geometry.Correspondence.TangentInjection
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Exponential coordinates on the analytic zero locus of a linear group

Project the ambient vector space onto the tangent space. The projected
exponential is a local diffeomorphism. The tangent projection separates
nearby group elements, so the local inverse also gives coordinates on
the original group, including all its points near the identity.
-/

noncomputable section
namespace NonlinearBKNMorphism.GroupAtlas.Law

open NonlinearHodge.PaperGeometry Filter Set
open scoped ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [CompleteSpace E]
    (G : Law E)

local notation "T" => tangent G.S G.e

/-- A local inverse defined on the ambient space near the identity. -/
structure LocalLog where
  log : E → T
  diff : ContDiffAt ℂ 1 log G.e
  left : ∀ᶠ v in 𝓝 (0 : T), log (G.exponential v) = v
  right : ∀ᶠ y in 𝓝 G.e, y ∈ G.S → G.exponential (log y) = y

theorem exists_log : Nonempty G.LocalLog := by
  have hk : LinearMap.ker (T).subtype = ⊥ :=
    LinearMap.ker_eq_bot.mpr (T).subtype_injective
  obtain ⟨p,hp⟩ := LinearMap.exists_leftInverse_of_injective (T).subtype hk
  let π := p.toContinuousLinearMap
  have left (v : T) : π v.val = v := DFunLike.congr_fun hp v
  obtain ⟨U,hU,inj⟩ := exists_injOn_tangent_projection G.unit T mem_tangent π left
  let f := π ∘ G.exponential
  have hf : ContDiffAt ℂ 1 f 0 := by
    have d : Differentiable ℂ f := π.differentiable.comp G.exp_diff
    have hs := MultiComplexRegularity.differentiableOn_contDiffOn_complex
      isOpen_univ d.differentiableOn
    exact (contDiffOn_univ.mp hs).contDiffAt.of_le (by simp)
  have he : π.comp (T).subtypeL = (ContinuousLinearEquiv.refl ℂ T : T →L[ℂ] T) :=
    ContinuousLinearMap.ext left
  have hd := π.hasFDerivAt.comp 0 G.exp_deriv.hasFDerivAt
  rw [he] at hd
  let b := hf.localInverse hd one_ne_zero
  have h₀ : π G.e = f 0 := by simp [f]
  have b₀ : b (π G.e) = 0 := h₀.symm ▸ hf.localInverse_apply_image hd one_ne_zero
  have hb : ContDiffAt ℂ 1 b (π G.e) := by rw [h₀]; exact hf.to_localInverse hd one_ne_zero
  have hr : ∀ᶠ u in 𝓝 (π G.e), f (b u) = u := by
    rw [h₀]
    exact (hf.hasStrictFDerivAt hd one_ne_zero).eventually_right_inverse
  have reg := hb.comp G.e π.contDiff.contDiffAt
  refine ⟨⟨b ∘ π,reg,(hf.hasStrictFDerivAt hd one_ne_zero).eventually_left_inverse,?_⟩⟩
  have c := G.exp_diff.continuous.continuousAt.comp reg.continuousAt
  have hU' : ∀ᶠ y in 𝓝 G.e, G.exponential (b (π y)) ∈ U := by
    apply c.eventually
    simpa only [Function.comp_apply,b₀,G.exp_zero] using (show ∀ᶠ y in 𝓝 G.e, y ∈ U from hU)
  filter_upwards [hU,hU',π.continuous.continuousAt.eventually hr] with y hy hy' hp'
  exact fun h => inj ⟨G.exp_mem _,hy'⟩ ⟨h,hy⟩ hp'

end NonlinearBKNMorphism.GroupAtlas.Law
