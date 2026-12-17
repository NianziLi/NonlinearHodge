import ComplexFiberBundle.Geometry.Mabuchi.BoundedRepresentation

/-!
# L¹ approximation from orthogonality to bounded annihilators

The quotient by the closure of the range is a normed space. A norming
functional on this quotient separates any proposed counterexample. Its
bounded representative would contradict the orthogonality hypothesis.
-/
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal RealInnerProductSpace
namespace ComplexFiberBundle.Geometry.KahlerFibrations.CscK.LocalLich

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

theorem closure_of_annihilators {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (M : Submodule ℝ E) (x : E)
    (h : ∀ F : E →L[ℝ] ℝ, (∀ y ∈ M, F y = 0) → F x = 0) :
    x ∈ closure (M : Set E) := by
  let P := M.topologicalClosure
  let _ : IsClosed (P : Set E) := M.isClosed_topologicalClosure
  change x ∈ P
  by_contra hn
  have hx : P.mkQL x ≠ 0 := fun he => hn ((Submodule.Quotient.mk_eq_zero P).mp he)
  obtain ⟨F,_,hF⟩ := exists_dual_vector ℝ _ (norm_ne_zero_iff.mpr hx)
  have hz := h (F.comp P.mkQL) (fun y hy => by
    have hy' : P.mkQL y = 0 := (Submodule.Quotient.mk_eq_zero P).mpr (subset_closure hy)
    rw [ContinuousLinearMap.comp_apply,hy',map_zero])
  exact (norm_ne_zero_iff.mpr hx) (hF.symm.trans hz)

variable {Y V : Type*} [MeasurableSpace Y] (μ : Measure Y) [IsFiniteMeasure μ]
    [AddCommGroup V] [Module ℝ V] (A : V →ₗ[ℝ] (Y → ℝ)) (hA : ∀ v, MemLp (A v) 2 μ)

private def rangeMap : V →ₗ[ℝ] Lp ℝ 1 μ where
  toFun v := ((hA v).integrable one_le_two).toL1 (A v)
  map_add' v w := by
    apply Lp.ext
    refine (Integrable.coeFn_toL1 _).trans ?_
    rw [map_add]
    exact ((Lp.coeFn_add _ _).trans
      ((Integrable.coeFn_toL1 _).add (Integrable.coeFn_toL1 _))).symm
  map_smul' a v := by
    apply Lp.ext
    refine (Integrable.coeFn_toL1 _).trans ?_
    rw [map_smul]
    exact ((Lp.coeFn_smul a _).trans ((Integrable.coeFn_toL1 _).const_smul a)).symm

include hA in
theorem approximate_range (f : Y → ℝ) (hf : MemLp f 2 μ)
    (h : ∀ u : Y → ℝ, Measurable u → (∃ C, ∀ y, |u y| ≤ C) →
      (∀ v, (∫ y, u y * A v y ∂μ) = 0) → (∫ y, u y * f y ∂μ) = 0)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ v, (∫ y, |f y - A v y| ∂μ) < ε := by
  let M := LinearMap.range (rangeMap μ A hA)
  let x := (hf.integrable one_le_two).toL1 f
  have hx : x ∈ closure (M : Set (Lp ℝ 1 μ)) := by
    apply closure_of_annihilators
    intro F hF
    obtain ⟨u,hu,hb,he⟩ := bounded_representative μ F
    refine (he f hf).trans (h u hu ⟨‖F‖,hb⟩ ?_)
    intro v
    rw [← he _ (hA v)]
    exact hF _ ⟨v,rfl⟩
  obtain ⟨y,⟨v,hv⟩,hy⟩ := Metric.mem_closure_iff.mp hx ε hε
  refine ⟨v,?_⟩
  rw [← hv,dist_eq_norm] at hy
  change ‖(hf.integrable one_le_two).toL1 f -
    ((hA v).integrable one_le_two).toL1 (A v)‖ < ε at hy
  rw [← Integrable.toL1_sub,L1.norm_of_fun_eq_integral_norm] at hy
  simpa only [Real.norm_eq_abs,Pi.sub_apply] using hy

end ComplexFiberBundle.Geometry.KahlerFibrations.CscK.LocalLich
end
