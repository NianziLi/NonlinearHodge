import NonlinearBKNMorphism.Cohomology.Sections.MetricRatio
import NonlinearBKNMorphism.Cohomology.Sections.PowerOrientation
import NonlinearBKNMorphism.Cohomology.Sections.TopStokes
import NonlinearBKNMorphism.Cohomology.Sections.TwoWedge

/-!
# Top-form representatives of Hermitian degrees

Exterior multiplication by a two-form recovers the normalized trace,
including the factor coming from an unnormalized top power. We compare
the result for two different Hermitian volume measures by a positive
density ratio.
-/

noncomputable section
namespace NonlinearBKNMorphism.Bochner

open Filter Set MeasureTheory Coupling Coupling.Global
open scoped Manifold ContDiff Topology

variable {B S : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
    [IsScalarTower ℝ ℂ B] [TopologicalSpace S] [ChartedSpace B S]
    [FiniteDimensional ℂ B] [IsManifold 𝓘(ℂ,B) 1 S]
    {Ω Ψ : Subfibrations.TwoForm B S}
    (hΩ : Subfibrations.Hermitian (baseComplex B S) Ω)
    (hΨ : Subfibrations.Hermitian (baseComplex B S) Ψ)
    {n : ℕ} {fr : S → Module.Basis (Fin n) ℂ B} (hu : Unitary Ω fr)
    (b : Module.Basis (Fin (2*n)) ℝ B)

local instance pairingRealBase : IsManifold 𝓘(ℝ,B) ∞ S := Graphs.realBaseSmooth B S
local instance pairingRealDim : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B

/-- The normalized trace of a two-form in a pointwise complex frame. -/
def degreeTrace (fr : S → Module.Basis (Fin n) ℂ B) (α : Subfibrations.TwoForm B S) (s : S) :=
  contraction (fr s) (fun a b => val α s ![a,b]) / n

/-- The pointwise power as an alternating tensor field. -/
def formPower (Ω : Subfibrations.TwoForm B S) (n : ℕ) (s : S) :=
  exteriorPower n (val Ω s)

omit [IsManifold 𝓘(ℂ,B) 1 S] in
theorem formPower_fieldIn (Ω : Subfibrations.TwoForm B S) (n : ℕ) (p : S) :
    fieldIn (formPower Ω n) p = powerPlot Ω n (chartAt B p).symm := by
  funext y
  exact (exteriorPower_comp n _ _).symm

include hu hΩ in
theorem formPower_density (p : S) (y : B) (hy : y ∈ (chartAt B p).target) :
    ContinuousAt (fun z => fieldIn (formPower Ω n) p z b) y ∧
      |fieldIn (formPower Ω n) p y b| =
        (baseMetric Ω hΩ).density b n p ((chartAt B p).symm y) := by
  constructor
  · rw [formPower_fieldIn]
    exact ((differentiableAt_powerPlot hΩ.1 n (chartAt B p).open_target
      contMDiffOn_chart_symm y hy).continuousAlternatingMap_apply_const b).continuousAt
  · have h := topPower_density hΩ hu b p _ ((chartAt B p).map_target hy)
    rwa [(chartAt B p).right_inv hy] at h

include hΩ hΨ in
theorem formPower_ratio (hn : Module.finrank ℂ B = n)
    (p : S) (y : B) (hy : y ∈ (chartAt B p).target) :
    fieldIn (formPower Ψ n) p y b =
      (baseMetric Ω hΩ).ratio (baseMetric Ψ hΨ) b n ((chartAt B p).symm y) *
        fieldIn (formPower Ω n) p y b := by
  subst n
  have h := topPower_ratio hΩ hΨ b p _ ((chartAt B p).map_target hy)
  dsimp only at h
  rw [(chartAt B p).right_inv hy] at h
  rw [MetricTensor.ratio_eq _ _ _ _ p _ ((chartAt B p).map_target hy)]
  exact h

omit [IsManifold 𝓘(ℂ,B) 1 S] in
/-- The product of two alternating tensors, computed in the genuine
exterior algebra representative. -/
theorem twoWedge_power_eval {k : ℕ} {e : S → Module.Basis (Fin (k+1)) ℂ B}
    (he : Unitary Ω e) (α : Subfibrations.TwoForm B S)
    (s : S) (v : Fin (2*k+2) → B) :
    twoWedge (val α s) (formPower Ω k s) v =
      degreeTrace e α s * formPower Ω (k+1) s v := by
  have h : twoWedge (val α s) (formPower Ω k s) v =
      wedgeEval v (degreeTwo (val α s) * baseOmega (e s) ^ k) := by
    rw [twoWedge_apply, wedgeEval_two_mul _ _ _ (degreeTwo_pairs (val α s))]
    simp only [degreeTwo_apply, formPower, exteriorPower_unitary he]
  have hg := degreeTwo_mul_power (e s) (Nat.succ_pos k) (val α s)
  rw [Nat.add_sub_cancel] at hg
  rw [h, hg, map_smul, smul_eq_mul]
  unfold formPower
  rw [exteriorPower_unitary he]
  rfl

omit [IsManifold 𝓘(ℂ,B) 1 S] in
theorem twoWedge_power_plot {k : ℕ} {e : S → Module.Basis (Fin (k+1)) ℂ B}
    (he : Unitary Ω e) (α : Subfibrations.TwoForm B S)
    (p : S) (y : B) (v : Fin (2*k+2) → B) :
    twoWedge (plot α (chartAt B p).symm y) (powerPlot Ω k (chartAt B p).symm y) v =
      degreeTrace e α ((chartAt B p).symm y) * fieldIn (formPower Ω (k+1)) p y v := by
  unfold powerPlot
  rw [show plot Ω (chartAt B p).symm y = (val Ω ((chartAt B p).symm y)).compContinuousLinearMap
    (D B B (chartAt B p).symm y) from rfl, exteriorPower_comp]
  rw [show plot α (chartAt B p).symm y = (val α ((chartAt B p).symm y)).compContinuousLinearMap
    (D B B (chartAt B p).symm y) from rfl, twoWedge_comp, ContinuousAlternatingMap.compContinuousLinearMap_apply]
  exact twoWedge_power_eval he α _ _

end NonlinearBKNMorphism.Bochner

