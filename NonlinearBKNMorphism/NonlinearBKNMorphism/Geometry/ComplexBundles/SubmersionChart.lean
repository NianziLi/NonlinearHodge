import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Projection
import NonlinearBKNMorphism.Geometry.AdaptedFrames.AdaptedChartDerivatives

/-! # Holomorphic submersion coordinates from the inverse function theorem -/

noncomputable section

open Set Filter
open scoped Topology ContDiff Manifold

namespace NonlinearHodge.PaperGeometry.Submersion

variable {E B V : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup B] [NormedSpace ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℂ V]
  [FiniteDimensional ℂ E] [FiniteDimensional ℂ B] [FiniteDimensional ℂ V]

omit [FiniteDimensional ℂ B] in
/-- Complete a surjective continuous linear map to an invertible block matrix
with prescribed vertical coordinate space of the relative dimension. -/
theorem exists_block_equiv (L : E →L[ℂ] B) (surj : Function.Surjective L)
    (dim : Module.finrank ℂ V = Module.finrank ℂ E - Module.finrank ℂ B) :
    ∃ e : E ≃L[ℂ] B × V, ∀ x, (e x).1 = L x := by
  let p := LinearMap.ker L.toLinearMap
  obtain ⟨q, hq⟩ := p.exists_isCompl
  let g := p.projectionOnto q hq
  have hr : LinearMap.range L.toLinearMap = ⊤ := LinearMap.range_eq_top.mpr surj
  have hk : Module.finrank ℂ p = Module.finrank ℂ V := by
    have h := L.toLinearMap.finrank_range_add_finrank_ker
    rw [hr, finrank_top] at h
    change Module.finrank ℂ (LinearMap.ker L.toLinearMap) = _
    omega
  let a := LinearMap.equivProdOfSurjectiveOfIsCompl L.toLinearMap g hr
    (Submodule.range_projectionOnto hq)
    (by rw [Submodule.ker_projectionOnto hq]; exact hq)
  let b : p ≃ₗ[ℂ] V := LinearEquiv.ofFinrankEq _ _ hk
  exact ⟨(a.trans ((LinearEquiv.refl ℂ B).prodCongr b)).toContinuousLinearEquiv, fun _ => rfl⟩

/-- An invertible complex derivative provides a partial homeomorphism
differentiable in both directions on its full (shrunk) chart domains. -/
theorem exists_biholomorphic_chart {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {g : E → F} {a : E} (e : E ≃L[ℂ] F) (smooth : ContDiffAt ℂ 1 g a)
    (dg : HasFDerivAt g (e : E →L[ℂ] F) a) :
    ∃ c : OpenPartialHomeomorph E F, a ∈ c.source ∧ (c : E → F) = g ∧
      (∀ x ∈ c.source, DifferentiableAt ℂ c x) ∧
      (∀ y ∈ c.target, DifferentiableAt ℂ c.symm y) := by
  let c := smooth.toOpenPartialHomeomorph g dg one_ne_zero
  have ha : a ∈ c.source := smooth.mem_toOpenPartialHomeomorph_source dg one_ne_zero
  have hI : ContDiffAt ℂ 1 c.symm (g a) := smooth.to_localInverse dg one_ne_zero
  have h1 := smooth.eventually (by simp)
  have h2 := hI.eventually (by simp)
  have h3 : ∀ᶠ x in 𝓝 a, ContDiffAt ℂ 1 c.symm (g x) := smooth.continuousAt h2
  obtain ⟨D, hD, oD, haD⟩ := mem_nhds_iff.mp (h1.and h3)
  let c' := c.restrOpen D oD
  refine ⟨c', ⟨ha,haD⟩, rfl, fun x hx => (hD hx.2).1.differentiableAt one_ne_zero, ?_⟩
  intro y hy
  have hx := c'.map_target hy
  have h := (hD hx.2).2
  change ContDiffAt ℂ 1 c.symm (c' (c'.symm y)) at h
  rw [c'.right_inv hy] at h
  exact h.differentiableAt one_ne_zero

omit [FiniteDimensional ℂ B] in
/-- At every regular point of a complex C¹ map, an actual biholomorphic
partial chart makes the map the first projection. -/
theorem local_normal_form {f : E → B} {a : E} (hf : ContDiffAt ℂ 1 f a)
    (surj : Function.Surjective (fderiv ℂ f a))
    (dim : Module.finrank ℂ V = Module.finrank ℂ E - Module.finrank ℂ B) :
    ∃ c : OpenPartialHomeomorph E (B × V), a ∈ c.source ∧ (∀ x, (c x).1 = f x) ∧
      (∀ x ∈ c.source, DifferentiableAt ℂ c x) ∧
      (∀ y ∈ c.target, DifferentiableAt ℂ c.symm y) := by
  obtain ⟨e, he⟩ := exists_block_equiv (fderiv ℂ f a) surj dim
  let v := (ContinuousLinearMap.snd ℂ B V).comp (e : E →L[ℂ] B × V)
  let g (x : E) := (f x, v x)
  have dg : HasFDerivAt g (e : E →L[ℂ] B × V) a := by
    have d := (hf.differentiableAt one_ne_zero).hasFDerivAt.prodMk v.hasFDerivAt
    convert d using 1
    exact ContinuousLinearMap.ext fun x => Prod.ext (he x) rfl
  obtain ⟨c, ha, hc, cD, cI⟩ := exists_biholomorphic_chart e
    (hf.prodMk v.contDiff.contDiffAt) dg
  exact ⟨c, ha, fun x => congrArg Prod.fst (congrFun hc x), cD, cI⟩

end NonlinearHodge.PaperGeometry.Submersion
