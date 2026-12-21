import NonlinearBKNMorphism.Analysis.Bochner.ExteriorConverse
import NonlinearBKNMorphism.Analysis.Bochner.ExteriorPowerPlots
import Batteries.Tactic.OpenPrivate

/-!
# Intrinsic closedness from the coordinate equations

The converse on the standard atlas identifies the divergence condition
in a single real basis and a pointwise unitary frame with closedness on
all smooth Euclidean plots.
-/

noncomputable section
namespace NonlinearBKNMorphism.Bochner

open Bundle Filter MeasureTheory Coupling Coupling.Global
open scoped Manifold Topology ContDiff

variable {B S : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
    [IsScalarTower ℝ ℂ B] [TopologicalSpace S] [ChartedSpace B S]
    [FiniteDimensional ℂ B] [IsManifold 𝓘(ℂ,B) 1 S]
    {Ω : Subfibrations.TwoForm B S} (hΩ : Subfibrations.Hermitian (baseComplex B S) Ω)
    {n : ℕ} {fr : S → Module.Basis (Fin n) ℂ B} (hu : Unitary Ω fr)
    (b : Module.Basis (Fin (2*n)) ℝ B)

local instance converseRealBase : IsManifold 𝓘(ℝ,B) ∞ S := Graphs.realBaseSmooth B S
local instance converseRealDim : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B

open private back_eq invertible from NonlinearBKNMorphism.Analysis.Bochner.KahlerBalance

include hΩ hu in
/-- Standard coordinate equations imply closedness of the penultimate
power for arbitrary smooth plots. -/
theorem closedPowerOn_of_closedPowerIn (hn : 0 < n) (hd : ClosedPowerIn b Ω fr) :
    ClosedPowerOn Ω (n-1) := by
  apply (closedPenultimate_iff_plots hΩ hu).mp
  intro p y hy
  let c := chartAt B p
  let R := D B B c.symm
  let U := fun z => exterior (fr (c.symm z)) (fun v w => val Ω (c.symm z) ![v,w]) ^ (n-1)
  let vol := fun z => wedgeEval (chartVectors b p (c.symm z)) (omegaTop Ω fr (c.symm z))
  have hr (z : B) (hz : z ∈ c.target) : chartVectors b p (c.symm z) = R z ∘ b := by
    have he := back_eq p _ (c.map_target hz)
    rw [c.right_inv hz] at he
    exact funext fun i => DFunLike.congr_fun he (b i)
  refine chartForm_closed_of_divergence (k := 2*(n-1)) (by omega) b R U
    (chartDual b c) vol (powerComponent b Ω fr p) ?_ ?_ ?_ ?_ ?_
    (differentiableAt_chartPenultimate hΩ hu p y hy) (hd p y hy)
  · filter_upwards [c.open_target.mem_nhds hy] with z hz
    exact chartDual_apply b c contMDiffOn_chart contMDiffOn_chart_symm z hz
  · filter_upwards [c.open_target.mem_nhds hy] with z hz
    unfold vol
    rw [← abs_pos, wedge_density hΩ hu]
    exact (baseMetric Ω hΩ).density_pos b n p _ (c.map_target hz)
  · filter_upwards [c.open_target.mem_nhds hy] with z hz
    intro i k
    have he : exterior (fr (c.symm z)) (coordinatePair b p (c.symm z) i k) =
        ExteriorAlgebra.ι ℝ (chartDual b c z i) * ExteriorAlgebra.ι ℝ (chartDual b c z k) :=
      exterior_covectors _ (chartDual b c z i) (chartDual b c z k)
    unfold powerComponent
    dsimp only
    rw [he, ← hr z hz]
  · exact fun i k => (powerComponent_smooth hΩ hu b hn p y hy i k).continuousAt
  · exact power_nonzero (A := (baseMetric Ω hΩ).skewMatrix b p) (c := (n.factorial : ℝ))
      (a := (n : ℝ)) _ (by omega) (by positivity)
      (invertible (baseMetric Ω hΩ) b (fr := fr) hu p y hy)
      (weighted_eq_power hΩ hu b hn p y hy)

include hΩ hu in
theorem closedPowerIn_iff_plots (hn : 0 < n) :
    ClosedPowerIn b Ω fr ↔ ClosedPowerOn Ω (n-1) :=
  ⟨closedPowerOn_of_closedPowerIn hΩ hu b hn, closedPower_of_plots hΩ hu b hn⟩

include hΩ hu in
/-- Neither the real reference basis nor the unitary frame affects the
coordinate closedness criterion. -/
theorem closedPowerIn_independent (hn : 0 < n)
    {fr' : S → Module.Basis (Fin n) ℂ B} (hu' : Unitary Ω fr')
    (b' : Module.Basis (Fin (2*n)) ℝ B) :
    ClosedPowerIn b Ω fr ↔ ClosedPowerIn b' Ω fr' :=
  (closedPowerIn_iff_plots hΩ hu b hn).trans (closedPowerIn_iff_plots hΩ hu' b' hn).symm

end NonlinearBKNMorphism.Bochner
