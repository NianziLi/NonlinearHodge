import NonlinearBKNMorphism.Analysis.Bochner.ExteriorPowerPlots

/-!
# Stokes for a one-form on a balanced compact base

A genuine one-form need only be differentiable in local coordinates.
The antisymmetric part of its coordinate derivative is contracted
against the original Hermitian form via the balanced atlas.
-/

noncomputable section
namespace NonlinearBKNMorphism.Bochner

open MeasureTheory Coupling Coupling.Global Graphs.Hamiltonian
open scoped Manifold Topology ContDiff

section Atlas

variable {B S : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
    [FiniteDimensional ℝ B] [TopologicalSpace S] [ChartedSpace B S]
    [MeasurableSpace B] [MeasurableSpace S]
    {μ : Measure S} {ν : Measure B} {A : VolumeAtlas μ ν} {n : ℕ}
    {g : Balanced A n} {fr : S → Module.Basis (Fin n) ℂ B}
    (fc : FrameCharts g fr) (η : S → B →L[ℝ] ℝ)

private def chartOne (c : OpenPartialHomeomorph S B) (y : B) :=
  (η (c.symm y)).comp (D B B c.symm y)

variable (hs : ∀ i y, y ∈ (A.patch i).chart.target →
  ContDiffAt ℝ 1 (chartOne η (A.patch i).chart) y)

private def actualForm : fc.onBase.Form where
  α i := chartOne η (A.patch i).chart
  smooth := hs
  p s j := η s (fr s j)
  q s j := η s (Complex.I • fr s j)
  first i s h j := by
    change η _ (D B B _ _ (g.v i s j)) = _
    rw [(A.patch i).chart.left_inv h, fc.first i s h j]
  second i s h j := by
    change η _ (D B B _ _ (g.w i s j)) = _
    rw [(A.patch i).chart.left_inv h, fc.second i s h j]

private def actualPrimitive : Primitive g where
  α i := chartOne η (A.patch i).chart
  smooth := hs
  V := (actualForm fc η hs).field
  dual := (actualForm fc η hs).dual

include fc hs in
private theorem trace_localized (τ : Subfibrations.TwoForm B S)
    (hd : ∀ i y, y ∈ (A.patch i).chart.target → ∀ v w,
      fderiv ℝ (chartOne η (A.patch i).chart) y v w -
        fderiv ℝ (chartOne η (A.patch i).chart) y w v =
      plot τ (A.patch i).chart.symm y ![v,w]) :
    LocalizedDifferential μ ν (fun s => contraction (fr s) (fun v w => val τ s ![v,w])) := by
  apply (actualPrimitive fc η hs).localized
  intro i s h
  apply Finset.sum_congr rfl
  intro j _
  let c := (A.patch i).chart
  change val τ s ![fr s j, Complex.I • fr s j] =
    fderiv ℝ (chartOne η c) (c s) (g.v i s j) (g.w i s j) -
    fderiv ℝ (chartOne η c) (c s) (g.w i s j) (g.v i s j)
  rw [hd i (c s) (c.map_source h), plot_eval, c.left_inv h, fc.first i s h, fc.second i s h]

include fc in
/-- Stokes in an arbitrary balanced frame atlas. No chart decomposition
or convergence assumption on the integral is needed. -/
theorem stokes_in_frame [BorelSpace B] [Measure.IsAddHaarMeasure ν]
    (τ : Subfibrations.TwoForm B S)
    (hp : ∀ (c : OpenPartialHomeomorph S B),
      ContMDiffOn 𝓘(ℝ,B) 𝓘(ℝ,B) ∞ c.symm c.target →
      ∀ y ∈ c.target, ContDiffAt ℝ 1 (fun z => (η (c.symm z)).comp (D B B c.symm z)) y ∧
        ∀ v w, fderiv ℝ (fun z => (η (c.symm z)).comp (D B B c.symm z)) y v w -
          fderiv ℝ (fun z => (η (c.symm z)).comp (D B B c.symm z)) y w v =
          plot τ c.symm y ![v,w]) :
    degree μ fr (fun s v w => val τ s ![v,w]) = 0 := by
  have e := trace_localized fc η (fun i y hy => (hp _ (fc.smooth i) y hy).1) τ
    (fun i y hy => (hp _ (fc.smooth i) y hy).2)
  unfold degree
  rw [integral_div, (localized_stokes μ ν e).2, zero_div]

end Atlas
end NonlinearBKNMorphism.Bochner

