import NonlinearBKNMorphism.Cohomology.Transgression.PowerProjection
import NonlinearBKNMorphism.Cohomology.Sections.ClosedPowerOfClosed

/-!
# Primitives of differences of powers

If the difference of two closed two-forms has a global primitive, the
same holds for every positive power. The construction uses only wedge
products and sums on the manifold. The differential identity is tested
on every smooth parametrization by the real model.
-/

noncomputable section
namespace NonlinearBKNMorphism.Bochner

open Coupling Coupling.Global Set
open scoped ContDiff Manifold

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M]

omit [FiniteDimensional ℝ E] in
private theorem twoWedge_diff {k : ℕ} (a : TwoForm E) (r s : E [⋀^Fin k]→L[ℝ] ℝ) :
    twoWedge a (r - s) = twoWedge a r - twoWedge a s := by
  apply ContinuousAlternatingMap.ext
  intro v
  simp only [twoWedge_apply, ContinuousAlternatingMap.sub_apply, mul_sub,
    Finset.sum_sub_distrib]

private theorem twoWedge_form (a : TwoForm E) (k : ℕ)
    (U : ExteriorAlgebra ℝ (Module.Dual ℝ E)) :
    twoWedge a (exteriorForm k U) = exteriorForm (k+2) (degreeTwo a * U) := by
  apply ContinuousAlternatingMap.ext
  intro v
  rw [twoWedge_apply, exteriorForm_apply, wedgeEval_two_mul _ _ _ (degreeTwo_pairs _)]
  simp only [degreeTwo_apply, exteriorForm_apply]

private theorem twoWedge_swap_power (a b : TwoForm E) (m : ℕ) :
    twoWedge b (twoWedge a (exteriorPower m b)) =
      twoWedge a (exteriorPower (m+1) b) := by
  unfold exteriorPower
  rw [twoWedge_form, twoWedge_form, twoWedge_form, pow_succ', ← mul_assoc,
    (degreeTwo_commute b a).eq, mul_assoc]
  rfl

/-- A primitive on the manifold with both identities checked on plots. -/
private def PlotPrimitive (m : ℕ)
    (T : (E → M) → E → E [⋀^Fin (2*(m+1))]→L[ℝ] ℝ) : Prop :=
  ∃ σ : M → E [⋀^Fin (2*m+1)]→L[ℝ] ℝ,
    ∀ p : E → M, ∀ U : Set E, IsOpen U → ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ p U →
      ∀ x ∈ U, ContDiffAt ℝ ∞ (fun z => (σ (p z)).compContinuousLinearMap (D E E p z)) x ∧
        extDeriv (fun z => (σ (p z)).compContinuousLinearMap (D E E p z)) x = T p x

variable {m : ℕ} {T R : (E → M) → E → E [⋀^Fin (2*(m+1))]→L[ℝ] ℝ}
    {α β : Subfibrations.TwoForm E M}

omit [FiniteDimensional ℝ E] in
private theorem PlotPrimitive.add (ht : PlotPrimitive m T) (hr : PlotPrimitive m R) :
    PlotPrimitive m (fun (p : E → M) x => T p x + R p x) := by
  obtain ⟨σ, hs⟩ := ht
  obtain ⟨τ, hu⟩ := hr
  refine ⟨fun y => σ y + τ y, ?_⟩
  intro p U ho hp x hx
  obtain ⟨hσ, dσ⟩ := hs p U ho hp x hx
  obtain ⟨hτ, dτ⟩ := hu p U ho hp x hx
  have he : (fun z => (σ (p z) + τ (p z)).compContinuousLinearMap (D E E p z)) =
      (fun z => (σ (p z)).compContinuousLinearMap (D E E p z)) +
      (fun z => (τ (p z)).compContinuousLinearMap (D E E p z)) := by
    funext z
    exact ContinuousAlternatingMap.ext fun _ => rfl
  rw [he]
  refine ⟨hσ.add hτ, ?_⟩
  rw [extDeriv_add (hσ.differentiableAt (by simp)) (hτ.differentiableAt (by simp)), dσ, dτ]

private theorem PlotPrimitive.wedge (ht : PlotPrimitive m T)
    (hs : Subfibrations.SmoothTwo α) (hc : Subfibrations.ClosedTwo α) :
    PlotPrimitive (m+1) (fun (p : E → M) x => twoWedge (plot α p x) (T p x)) := by
  obtain ⟨σ, hσ⟩ := ht
  refine ⟨fun y => twoWedge (val α y) (σ y), ?_⟩
  intro p U ho hp x hx
  obtain ⟨ht, hd⟩ := hσ p U ho hp x hx
  obtain ⟨ha, hz⟩ := smooth_closed_plot hs hc ho hp
  have hα := ha.contDiffAt (ho.mem_nhds hx)
  have he : (fun z => (twoWedge (val α (p z)) (σ (p z))).compContinuousLinearMap (D E E p z)) =
      fun z => twoWedge (plot α p z) ((σ (p z)).compContinuousLinearMap (D E E p z)) :=
    funext fun _ => (twoWedge_comp _ _ _).symm
  rw [he]
  refine ⟨contDiffAt_twoWedge hα ht, ?_⟩
  rw [extDeriv_twoWedge (hα.differentiableAt (by simp))
    (ht.differentiableAt (by simp)) (hz x hx), hd]

private theorem first_primitive (h : ExactTwo (α - β)) :
    PlotPrimitive 0 (fun (p : E → M) x => powerPlot α 1 p x - powerPlot β 1 p x) := by
  obtain ⟨η, hη⟩ := h
  refine ⟨fun y => asOne (η y), ?_⟩
  intro p U ho hp x hx
  have he : (fun z => (asOne (η (p z))).compContinuousLinearMap (D E E p z)) =
      asOne ∘ plotOne η p := by
    funext z
    exact ContinuousAlternatingMap.ext fun _ => rfl
  obtain ⟨hs, hd⟩ := hη.extDeriv_plot ho hp x hx
  rw [he, hd]
  simp only [powerPlot, exteriorPower_one]
  refine ⟨asOne.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.contDiffAt.comp x hs, ?_⟩
  exact ContinuousAlternatingMap.ext fun _ => rfl

/-- Repeated multiplication of the original primitive by the second form. -/
private theorem mixed_primitive (hβ : Subfibrations.SmoothTwo β)
    (cβ : Subfibrations.ClosedTwo β) (h : ExactTwo (α - β)) (n : ℕ) :
    PlotPrimitive n (fun (p : E → M) x => twoWedge (plot α p x) (powerPlot β n p x) -
      powerPlot β (n+1) p x) := by
  induction n with
  | zero =>
    have he (p : E → M) (x : E) : powerPlot β 0 p x = powerPlot α 0 p x := by
      simp only [powerPlot, exteriorPower, pow_zero]
    simp only [he]
    simp only [powerPlot, twoWedge_exteriorPower_succ]
    exact first_primitive h
  | succ n ih =>
    have hw := ih.wedge hβ cβ
    simp only [powerPlot, twoWedge_diff, twoWedge_swap_power, twoWedge_exteriorPower_succ] at hw
    exact hw

/-- A single global primitive for the difference of the (m+1)-st powers,
with smoothness and the differential identity on every model plot. -/
theorem exact_power_sub (m : ℕ) (hα : Subfibrations.SmoothTwo α)
    (cα : Subfibrations.ClosedTwo α) (hβ : Subfibrations.SmoothTwo β)
    (cβ : Subfibrations.ClosedTwo β) (h : ExactTwo (α - β)) :
    ∃ σ : M → E [⋀^Fin (2*m+1)]→L[ℝ] ℝ,
      ∀ p : E → M, ∀ U : Set E, IsOpen U → ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ p U →
        ∀ x ∈ U, ContDiffAt ℝ ∞ (fun z => (σ (p z)).compContinuousLinearMap (D E E p z)) x ∧
          extDeriv (fun z => (σ (p z)).compContinuousLinearMap (D E E p z)) x =
            powerPlot α (m+1) p x - powerPlot β (m+1) p x := by
  change PlotPrimitive m (fun (p : E → M) x => powerPlot α (m+1) p x - powerPlot β (m+1) p x)
  induction m with
  | zero => exact first_primitive h
  | succ m ih =>
    have hw := (ih.wedge hα cα).add (mixed_primitive hβ cβ h (m+1))
    simp only [powerPlot, twoWedge_diff, twoWedge_exteriorPower_succ, sub_add_sub_cancel] at hw
    exact hw

end NonlinearBKNMorphism.Bochner

