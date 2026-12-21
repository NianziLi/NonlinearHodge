import NonlinearBKNMorphism.Cohomology.Sections.TwoLeibniz
import NonlinearBKNMorphism.Analysis.Bochner.ExteriorPowerPlots

/-!
# Closedness of exterior powers

The determinant pairing used to define the powers agrees with
multiplication by a two-form. Induction and the Leibniz rule therefore
give smooth, closed powers on all smooth plots of a closed two-form.
-/

noncomputable section
namespace NonlinearBKNMorphism.Bochner

open Coupling Coupling.Global
open scoped Manifold ContDiff

section Algebra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The exterior power has no divided-power normalization. -/
theorem twoWedge_exteriorPower_succ (α : TwoForm E) (m : ℕ) :
    twoWedge α (exteriorPower m α) = exteriorPower (m+1) α := by
  apply ContinuousAlternatingMap.ext
  intro v
  have h := wedgeEval_two_mul (d := 2*m) v (degreeTwo α) (degreeTwo α ^ m) (degreeTwo_pairs α)
  rw [← pow_succ'] at h
  simp only [twoWedge_apply, exteriorPower_apply]
  simp only [degreeTwo_apply] at h
  exact h.symm.trans (exteriorPower_apply (m+1) α v).symm

theorem exteriorPower_one (α : TwoForm E) : exteriorPower 1 α = α := by
  apply two_ext
  intro v w
  exact (exteriorPower_apply 1 α ![v,w]).trans (by rw [pow_one, degreeTwo_apply])

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

theorem contDiffAt_exteriorPower {r : WithTop ℕ∞} {α : W → TwoForm E} {x : W}
    (ha : ContDiffAt ℝ r α x) (m : ℕ) :
    ContDiffAt ℝ r (fun y => exteriorPower m (α y)) x := by
  induction m with
  | zero =>
    simp only [exteriorPower, pow_zero]
    exact contDiffAt_const
  | succ m ih =>
    simp only [← twoWedge_exteriorPower_succ]
    exact contDiffAt_twoWedge ha ih

theorem extDeriv_exteriorPower_eq_zero {α : E → TwoForm E} {x : E}
    (ha : DifferentiableAt ℝ α x) (hc : extDeriv α x = 0) (m : ℕ) :
    extDeriv (fun y => exteriorPower m (α y)) x = 0 := by
  suffices DifferentiableAt ℝ (fun y => exteriorPower m (α y)) x ∧
      extDeriv (fun y => exteriorPower m (α y)) x = 0 from this.2
  induction m with
  | zero =>
    simp only [exteriorPower, pow_zero]
    refine ⟨differentiableAt_const _, ?_⟩
    rw [extDeriv, fderiv_fun_const]
    exact map_zero (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E ℝ (n := 0))
  | succ m ih =>
    simp only [← twoWedge_exteriorPower_succ]
    refine ⟨differentiableAt_twoWedge ha ih.1, ?_⟩
    rw [extDeriv_twoWedge ha ih.1 hc, ih.2]
    apply ContinuousAlternatingMap.ext
    intro v
    rw [twoWedge_apply]
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    exact mul_zero _

end Algebra

variable {B C M : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [TopologicalSpace M] [ChartedSpace B M]
    [NormedAddCommGroup C] [NormedSpace ℝ C] [FiniteDimensional ℝ C]
    {Ω : Subfibrations.TwoForm B M}

theorem contDiffOn_powerPlot (hs : Subfibrations.SmoothTwo Ω) (m : ℕ)
    {p : C → M} {U : Set C} (ho : IsOpen U)
    (hp : ContMDiffOn 𝓘(ℝ,C) 𝓘(ℝ,B) ∞ p U) :
    ContDiffOn ℝ ∞ (powerPlot Ω m p) U := by
  intro x hx
  have h := (regularity_plot hs ho hp).1.contDiffAt (ho.mem_nhds hx)
  exact (contDiffAt_exteriorPower h m).contDiffWithinAt

/-- On a curve the penultimate power is constant. -/
theorem closedPowerOn_zero (Ω : Subfibrations.TwoForm B M) : ClosedPowerOn Ω 0 := by
  intro n p U ho hp x hx
  unfold powerPlot
  simp only [exteriorPower, pow_zero]
  rw [extDeriv, fderiv_fun_const]
  exact map_zero (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ (Fin n → ℝ) ℝ (n := 0))

theorem closedPowerOn_one_iff (Ω : Subfibrations.TwoForm B M) :
    ClosedPowerOn Ω 1 ↔ Subfibrations.ClosedTwo Ω := by
  have e {n : ℕ} (p : (Fin n → ℝ) → M) :
      powerPlot Ω 1 p = Subfibrations.onPlot Ω p := by
    funext y
    exact exteriorPower_one (plot Ω p y)
  simp only [ClosedPowerOn, Subfibrations.ClosedTwo, e]

/-- The closed-power hypothesis follows from closedness of the two-form
itself, in every degree, including the zeroth power. -/
theorem closedPowerOn_of_closed (hs : Subfibrations.SmoothTwo Ω)
    (hc : Subfibrations.ClosedTwo Ω) (m : ℕ) : ClosedPowerOn Ω m := by
  intro n p U ho hp x hx
  obtain ⟨h, hd⟩ := smooth_closed_plot hs hc ho hp
  exact extDeriv_exteriorPower_eq_zero
    ((h.contDiffAt (ho.mem_nhds hx)).differentiableAt (by simp)) (hd x hx) m

end NonlinearBKNMorphism.Bochner
