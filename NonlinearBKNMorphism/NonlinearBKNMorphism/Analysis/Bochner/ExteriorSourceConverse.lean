import NonlinearBKNMorphism.Analysis.Bochner.ExteriorConverse
import NonlinearBKNMorphism.Analysis.Bochner.ExteriorPowerPlots

/-!
# Intrinsic closedness on an almost Hermitian source

For the coordinate criterion used in the morphism correspondence, the
auxiliary fiber metric and the real reference basis can be changed
independently. Both choices disappear after passing to the exterior
derivative of the fundamental form's penultimate power.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NzLean.RelativelyKahlerFibrations.Definition42

namespace NonlinearBKNMorphism.Graphs

open Coupling Transgression Sections SmoothMorphism

universe u v w z

variable {B V : Type u} {X : Type v} {S : Type w} {Y : Type z}
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
    [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ,B × V) ∞ X]
    [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
    [ChartedSpace B S] [IsManifold 𝓘(ℂ,B) 1 S]
    [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
    [ChartedSpace V Y] [IsManifold 𝓘(ℝ,V) ∞ Y]
    {P : ComplexFiberBundleOver B V X S Y}

namespace SourcePower

open Bochner Filter Coupling.Global Hamiltonian

variable (H : RealConnection B V P.f)
    (g : FiberwiseKahlerMetric P)
    (h : (x : X) → Hermitian _ ((inducedJ P H).J x))
    {d : ℕ} (b : Module.Basis (Fin d) ℝ (B × V))
    [FiniteDimensional ℝ B]

local notation "T" => B × V
local notation "N" => sourceDim B V
local notation "g₀" => bundleMetric H g g h
local notation "C₀" => SmoothMorphism.unitaryChart (identity P) g₀ (idHolomorphic P)
local notation "u₀" => SmoothMorphism.unitaryChart_isUnitaryFor (identity P) g₀ (idHolomorphic P)

theorem plots_of_closed (hn : 0 < N) (hΩ : Regular H h)
    (hd : Closed H g h b) : ClosedPowerOn (fundamental H h) (N-1) := by
  apply (closedPenultimate_iff_plots H g h hΩ).mp
  intro c cf ci y hy
  let R := D T T c.symm
  let A := fun z => (C₀).sourceOmega g₀ (c.symm z) ^ (N-1)
  let vol := fun z => wedgeEval (R z ∘ b) ((C₀).sourceTop g₀ (c.symm z))
  have hd' : d = 2 * N := by
    have eq := Module.finrank_eq_card_basis b
    rw [Fintype.card_fin] at eq
    rw [← eq, Module.finrank_prod]
    exact (C₀).real_dimension ⟨g₀,u₀⟩ (c.symm y)
  refine chartForm_closed_of_divergence (k := 2*(N-1)) (by omega) b R A (chartDual b c) vol
    (powerComponent H g h b c) ?_ ?_ ?_ ?_ ?_
    (differentiableAt_chartPenultimate H g h c ci hΩ y hy) (hd c cf ci y hy)
  · filter_upwards [c.open_target.mem_nhds hy] with z hz
    exact chartDual_apply b c cf ci z hz
  · filter_upwards [c.open_target.mem_nhds hy] with z hz
    have ht := top_density H g h b c (c.symm z)
    rw [c.right_inv hz] at ht
    exact abs_pos.mp (ht.symm ▸ density_pos H g h b c cf ci _ (c.map_target hz))
  · filter_upwards with z
    intro i k
    unfold powerComponent
    dsimp only
    rw [coordinate_exterior H g h b c z i k]
    rfl
  · exact fun i k => (powerComponent_smooth H g h b c cf ci hn hΩ i k y hy).continuousAt
  · exact power_nonzero (A := skew H h b c) (c := ((N).factorial : ℝ))
      (a := (N : ℝ)) _ (by omega) (by positivity)
      (nonsingular H g h b c cf ci y hy)
      (column_eq_power H g h b c cf ci hn y hy)

theorem closed_iff_plots (hn : 0 < N) (hΩ : Regular H h) :
    Closed H g h b ↔ ClosedPowerOn (fundamental H h) (N-1) :=
  ⟨plots_of_closed H g h b hn hΩ, closed_of_plots H g h b hn hΩ⟩

theorem closed_independent (hn : 0 < N) (hΩ : Regular H h)
    (g' : FiberwiseKahlerMetric P) {d' : ℕ} (b' : Module.Basis (Fin d') ℝ (B × V)) :
    Closed H g h b ↔ Closed H g' h b' :=
  (closed_iff_plots H g h b hn hΩ).trans (closed_iff_plots H g' h b' hn hΩ).symm

end SourcePower
end NonlinearBKNMorphism.Graphs
