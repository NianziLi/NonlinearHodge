import NonlinearBKNMorphism.Cohomology.Sections.ExactForms

/-!
# Recognizing smooth forms and primitives on a chart cover

Testing a global field on the inverse charts suffices. Every plot
locally factors through an inverse chart, and the exterior derivative
commutes with this smooth change of parameters.
-/

noncomputable section
namespace NonlinearBKNMorphism.Bochner

open Coupling.Global Set Filter
open scoped Manifold ContDiff Topology

variable {B S C : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [TopologicalSpace S] [ChartedSpace B S]
    [NormedAddCommGroup C] [NormedSpace ℝ C] {k : ℕ}

private def onParam (A : S → B [⋀^Fin k]→L[ℝ] ℝ) (p : C → S) (x : C) :=
  (A (p x)).compContinuousLinearMap (D C B p x)

section Chart

variable (c : OpenPartialHomeomorph S B)
    (hf : ContMDiffOn 𝓘(ℝ,B) 𝓘(ℝ,B) ∞ c c.source)
    (hi : ContMDiffOn 𝓘(ℝ,B) 𝓘(ℝ,B) ∞ c.symm c.target)
    {p : C → S} {U : Set C} (ho : IsOpen U)
    (hp : ContMDiffOn 𝓘(ℝ,C) 𝓘(ℝ,B) ∞ p U)
    {x : C} (hx : x ∈ U) (hm : p x ∈ c.source)

include hf hi ho hp hx hm

private theorem onParam_chart (A : S → B [⋀^Fin k]→L[ℝ] ℝ) :
    onParam A p x = (onParam A c.symm (c (p x))).compContinuousLinearMap
      (fderiv ℝ (c ∘ p) x) := by
  have ha := hp.contMDiffAt (ho.mem_nhds hx)
  have hg : ContDiffAt ℝ ∞ (c ∘ p) x :=
    contMDiffAt_iff_contDiffAt.mp ((hf.contMDiffAt (c.open_source.mem_nhds hm)).comp x ha)
  have hb := hi.contMDiffAt (c.open_target.mem_nhds (c.map_source hm))
  have he : c.symm ∘ (c ∘ p) =ᶠ[𝓝 x] p := by
    filter_upwards [ha.continuousAt.preimage_mem_nhds (c.open_source.mem_nhds hm)]
      with z hz using c.left_inv hz
  have hd := he.mfderiv_eq (I := 𝓘(ℝ,C)) (I' := 𝓘(ℝ,B))
  rw [mfderiv_comp x (hb.mdifferentiableAt (by simp))
    (hg.differentiableAt (by simp)).mdifferentiableAt, mfderiv_eq_fderiv] at hd
  have hD : D C B p x = (D B B c.symm (c (p x))).comp (fderiv ℝ (c ∘ p) x) := hd.symm
  rw [onParam, onParam, c.left_inv hm, hD]
  rfl

private theorem regular_onParam (A : S → B [⋀^Fin k]→L[ℝ] ℝ)
    (hs : ContDiffOn ℝ ∞ (onParam A c.symm) c.target) :
    ContDiffAt ℝ ∞ (onParam A p) x ∧
    extDeriv (onParam A p) x = (extDeriv (onParam A c.symm) (c (p x))).compContinuousLinearMap
      (fderiv ℝ (c ∘ p) x) := by
  have ha := hp.contMDiffAt (ho.mem_nhds hx)
  have hg : ContDiffAt ℝ ∞ (c ∘ p) x :=
    contMDiffAt_iff_contDiffAt.mp ((hf.contMDiffAt (c.open_source.mem_nhds hm)).comp x ha)
  have hw := hs.contDiffAt (c.open_target.mem_nhds (c.map_source hm))
  have he : onParam A p =ᶠ[𝓝 x] fun z =>
      (onParam A c.symm ((c ∘ p) z)).compContinuousLinearMap (fderiv ℝ (c ∘ p) z) := by
    filter_upwards [ho.mem_nhds hx, ha.continuousAt.preimage_mem_nhds
      (c.open_source.mem_nhds hm)] with z hz hzc
    exact onParam_chart c hf hi ho hp hz hzc A
  constructor
  · have hd := (contMDiffAt_iff_contDiffAt.mpr (hg.fderiv_right (m := ∞) (by simp)))
      |>.compContinuousLinearMapCLM (ι := Fin k) (F₃ := ℝ)
    have h := contMDiffAt_iff_contDiffAt.mpr (hw.comp x hg)
    exact (contMDiffAt_iff_contDiffAt.mp (hd.clm_apply h)).congr_of_eventuallyEq he
  · rw [he.extDeriv_eq]
    exact extDeriv_pullback (hw.differentiableAt (by simp)) hg (by simp)

end Chart

variable (q : S → OpenPartialHomeomorph S B)
    (hm : ∀ s, s ∈ (q s).source)
    (hf : ∀ s, ContMDiffOn 𝓘(ℝ,B) 𝓘(ℝ,B) ∞ (q s) (q s).source)
    (hi : ∀ s, ContMDiffOn 𝓘(ℝ,B) 𝓘(ℝ,B) ∞ (q s).symm (q s).target)
    {α : Subfibrations.TwoForm B S}

include hm hf hi

/-- Smoothness can be tested on a cover by smooth coordinates. -/
theorem smoothTwo_of_charts
    (hs : ∀ s, ContDiffOn ℝ ∞ (plot α (q s).symm) (q s).target) :
    Subfibrations.SmoothTwo α := by
  intro n p U ho hp x hx
  exact (regular_onParam _ (hf _) (hi _) ho hp hx (hm (p x)) (val α)
    (hs (p x))).1.contDiffWithinAt

/-- The vanishing of the chart exterior derivatives gives closedness
on every Euclidean plot. -/
theorem closedTwo_of_charts
    (hs : ∀ s, ContDiffOn ℝ ∞ (plot α (q s).symm) (q s).target)
    (hd : ∀ s y, y ∈ (q s).target → extDeriv (plot α (q s).symm) y = 0) :
    Subfibrations.ClosedTwo α := by
  intro n p U ho hp x hx
  let s := p x
  have h := (regular_onParam _ (hf s) (hi s) ho hp hx (hm s) (val α) (hs s)).2
  have hz : extDeriv (onParam (val α) (q s).symm) (q s s) = 0 :=
    hd s _ ((q s).map_source (hm s))
  rw [hz] at h
  exact h.trans (ContinuousAlternatingMap.ext fun _ => rfl)

/-- The prescribed covector field is a global primitive if its inverse
chart expressions have the specified exterior derivative. -/
theorem primitiveOf_of_charts {η : S → B →L[ℝ] ℝ}
    (hs : ∀ s, ContDiffOn ℝ ∞ (asOne ∘ plotOne η (q s).symm) (q s).target)
    (hd : ∀ s y, y ∈ (q s).target →
      extDeriv (asOne ∘ plotOne η (q s).symm) y = plot α (q s).symm y) :
    PrimitiveOf η α := by
  intro n p U ho hp
  let A := fun s => asOne (η s)
  have h (x : Fin n → ℝ) (hx : x ∈ U) :=
    regular_onParam _ (hf _) (hi _) ho hp hx (hm (p x)) A (hs (p x))
  constructor
  · intro x hx
    let L := (asOne (C := Fin n → ℝ)).symm.toContinuousLinearEquiv.toContinuousLinearMap
    have he : L ∘ onParam A p = plotOne η p := by
      funext z
      exact asOne.symm_apply_apply (plotOne η p z)
    rw [← he]
    exact (L.contDiff.contDiffAt.comp x (h x hx).1).contDiffWithinAt
  · intro x hx
    let s := p x
    have he := (h x hx).2
    have hq : extDeriv (onParam A (q s).symm) (q s s) = onParam (val α) (q s).symm (q s s) :=
      hd s _ ((q s).map_source (hm s))
    rw [hq] at he
    exact he.trans (onParam_chart _ (hf s) (hi s) ho hp hx (hm s) (val α)).symm

end NonlinearBKNMorphism.Bochner

