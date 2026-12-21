import NonlinearBKNMorphism.Analysis.ComplexAnalysis.MultiComplexJacobian
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# A local complex inverse for the linearization map

A holomorphic map tangent to the identity gives a local change of
coordinates. Shrink its source inside the prescribed open set and
ensure that the derivative stays invertible throughout the source.
-/

namespace NonlinearBKNMorphism.ProjectiveMonodromy

open Filter NonlinearHodge.PaperGeometry.MultiComplexRegularity
open scoped ContDiff Topology

/-- A complex coordinate change with the given ambient forward map. -/
theorem action_inverse {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] {p : E} {U : Set E} {f : E → E}
    (ho : IsOpen U) (hp : p ∈ U) (hf : DifferentiableOn ℂ f U)
    (hd : fderiv ℂ f p = ContinuousLinearMap.id ℂ E) :
    ∃ e : OpenPartialHomeomorph E E, (⇑e : E → E) = f ∧ p ∈ e.source ∧ e.source ⊆ U ∧
      ContDiffOn ℂ ∞ e e.source ∧ ContDiffOn ℂ ∞ e.symm e.target := by
  let _ := FiniteDimensional.completeSpace ℂ E
  let _ := NormedSpace.restrictScalars ℝ ℂ E
  let _ := IsScalarTower.restrictScalars ℝ ℂ E
  have h := differentiableOn_contDiffOn_complex ho hf
  have hr := h.contDiffAt (ho.mem_nhds hp)
  have he : HasFDerivAt f (ContinuousLinearEquiv.refl ℂ E : E →L[ℂ] E) p := by
    change HasFDerivAt f (ContinuousLinearMap.id ℂ E) p
    rw [← hd]
    exact (hf.differentiableAt (ho.mem_nhds hp)).hasFDerivAt
  have hi : (fderiv ℂ f p).IsInvertible := ⟨ContinuousLinearEquiv.refl ℂ E,hd.symm⟩
  obtain ⟨V,hV,oV,hpV⟩ := eventually_nhds_iff.mp
    ((ho.eventually_mem hp).and
      ((hr.continuousAt_fderiv (by simp)).eventually hi.eventually_nhds))
  let c := hr.toOpenPartialHomeomorph f he (by simp)
  let e := c.restrOpen V oV
  have hsub : e.source ⊆ U := fun y hy => (hV y hy.2).1
  refine ⟨e,rfl,⟨hr.mem_toOpenPartialHomeomorph_source he (by simp),hpV⟩,hsub,h.mono hsub,?_⟩
  intro y hy
  have hx := e.map_target hy
  have hs : ContDiffAt ℂ ∞ e (e.symm y) := h.contDiffAt (ho.mem_nhds (hsub hx))
  obtain ⟨A,hA⟩ := (hV (e.symm y) hx.2).2
  have ha : HasFDerivAt e A.toContinuousLinearMap (e.symm y) := by
    rw [hA]
    exact (hs.differentiableAt (by simp)).hasFDerivAt
  exact (e.contDiffAt_symm hy ha hs).contDiffWithinAt

end NonlinearBKNMorphism.ProjectiveMonodromy
