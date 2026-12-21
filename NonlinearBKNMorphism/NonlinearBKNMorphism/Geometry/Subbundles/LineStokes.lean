import NonlinearBKNMorphism.Analysis.Vanishing.ScalarStokes

/-!
# Stokes tested on complex lines

Only the values of the exterior derivative on pairs v, Jv are used in
its trace. This allows a local calculation of the trace in any real
coordinate chart, even when the remaining components are unspecified.
-/

noncomputable section
namespace NonlinearBKNMorphism.Subbundles.Adapted

open Bochner MetricTensor MeasureTheory Coupling Coupling.Global Graphs.Hamiltonian
open scoped Manifold Topology ContDiff

section Atlas
variable {B S : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
    [FiniteDimensional ℝ B] [TopologicalSpace S] [ChartedSpace B S]
    [MeasurableSpace B] [MeasurableSpace S]
    {μ : Measure S} {ν : Measure B} {A : VolumeAtlas μ ν} {n : ℕ}
    {g : Balanced A n} {fr : S → Module.Basis (Fin n) ℂ B}
    (fc : FrameCharts g fr) (η : S → B →L[ℝ] ℝ)

def pullOne (η : S → B →L[ℝ] ℝ) (c : OpenPartialHomeomorph S B) (y : B) :=
  (η (c.symm y)).comp (D B B c.symm y)

def LineTrace (η : S → B →L[ℝ] ℝ) (q : S → B → ℝ) : Prop :=
  ∀ (c : OpenPartialHomeomorph S B),
    ContMDiffOn 𝓘(ℝ,B) 𝓘(ℝ,B) ∞ c.symm c.target →
    ∀ y ∈ c.target, ContDiffAt ℝ 1 (pullOne η c) y ∧
      ∀ v w : B, D B B c.symm y w = Complex.I • D B B c.symm y v →
        fderiv ℝ (pullOne η c) y v w - fderiv ℝ (pullOne η c) y w v =
          q (c.symm y) (D B B c.symm y v)

include fc in
private theorem localized [BorelSpace B] [Measure.IsAddHaarMeasure ν]
    (q : S → B → ℝ) (hp : LineTrace η q) :
    (∫ s, ∑ j, q s (fr s j) ∂μ) = 0 := by
  let α : fc.onBase.Form := {
    α i := pullOne η (A.patch i).chart
    smooth i y hy := (hp _ (fc.smooth i) y hy).1
    p s j := η s (fr s j)
    q s j := η s (Complex.I • fr s j)
    first i s h j := by
      change η _ (D B B _ _ (g.v i s j)) = _
      rw [(A.patch i).chart.left_inv h, fc.first i s h j]
    second i s h j := by
      change η _ (D B B _ _ (g.w i s j)) = _
      rw [(A.patch i).chart.left_inv h, fc.second i s h j] }
  let β : Primitive g := {
    α i := pullOne η (A.patch i).chart
    smooth i y hy := (hp _ (fc.smooth i) y hy).1
    V := α.field
    dual := α.dual }
  refine (localized_stokes μ ν (β.localized (fun s => ∑ j, q s (fr s j)) ?_)).2
  intro i s h
  apply Finset.sum_congr rfl
  intro j _
  let c := (A.patch i).chart
  change q s (fr s j) =
    fderiv ℝ (pullOne η c) (c s) (g.v i s j) (g.w i s j) -
    fderiv ℝ (pullOne η c) (c s) (g.w i s j) (g.v i s j)
  rw [(hp c (fc.smooth i) (c s) (c.map_source h)).2 _ _ (by rw [fc.first i s h,fc.second i s h]),
    c.left_inv h, fc.first i s h]

end Atlas

variable {B S : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
    [IsScalarTower ℝ ℂ B] [TopologicalSpace S] [ChartedSpace B S]
    [FiniteDimensional ℂ B] [IsManifold 𝓘(ℂ,B) 1 S]
    [MeasurableSpace B] [BorelSpace B] [MeasurableSpace S] [BorelSpace S]
    [SecondCountableTopology S] [T2Space S] [CompactSpace S]
    (Ω : Subfibrations.TwoForm B S)
    (hΩ : Subfibrations.Hermitian (baseComplex B S) Ω)

local instance exactBase : IsManifold 𝓘(ℝ,B) ∞ S := Graphs.realBaseSmooth B S
local instance exactReal : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B

theorem integral_lineTrace (hd : Subfibrations.ClosedTwo Ω)
    (η : S → B →L[ℝ] ℝ) (q : S → B → ℝ) (hp : LineTrace η q) :
    (∫ s, ∑ j, q s (unitaryFrame Ω hΩ s j) ∂wedgeVolume Ω hΩ) = 0 := by
  by_cases hn : 0 < Module.finrank ℂ B
  · have hu := unitaryFrame_spec Ω hΩ
    have h := closedPower_of_plots hΩ hu (realReference B) hn
      (closedPowerOn_of_closed hΩ.1 hd _)
    rw [wedgeVolume_eq_metric, MetricTensor.volume_basis (baseMetric Ω hΩ)
      (Module.finBasis ℝ B) _ (realReference B)]
    exact localized (powerFrameCharts hΩ hu (realReference B) hn h) η q hp
  · have hz : IsEmpty (Fin (Module.finrank ℂ B)) :=
      Fin.isEmpty_iff.mpr (Nat.eq_zero_of_not_pos hn)
    simp

end NonlinearBKNMorphism.Subbundles.Adapted
