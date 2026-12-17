import ComplexFiberBundle.Geometry.Mabuchi.NormalizedMabuchiPullback
import ComplexFiberBundle.Geometry.AssociatedBundles.FiniteEvaluationsForVerticalFields

noncomputable section
open Set Filter Topology TopologicalSpace ChartedSpace
open scoped Manifold ContDiff
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.HolomorphicConnections.FiniteEvaluationsForVerticalFields
namespace ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
local notation "Z" => Coord n

/-- Compact-open convergence of the scaled displacements in the given atlas,
with tangent components taken in the preferred chart at each point. -/
def CompactVelocity (g : ℕ → Bihol n Y) (r : ℕ → ℝ) (W : holFields Z Y) : Prop :=
  ∀ y : Y,
    let e := chartAt Z y
    ∀ K : Set Y, IsCompact K → K ⊆ e.source →
      (∀ᶠ m in atTop, MapsTo (g m).e K e.source) ∧
      TendstoUniformlyOn (fun m x => (r m : ℂ)⁻¹ • (e ((g m).e x) - e x))
        (fun x => frame Z y x (W.val x)) atTop K

namespace CompactVelocity
variable {g : ℕ → Bihol n Y} {r : ℕ → ℝ} {W : holFields (Coord n) Y}

theorem point (h : CompactVelocity g r W) (x : Y) :
    Tendsto (fun m => (r m : ℂ)⁻¹ • (chartAt Z x ((g m).e x) - origin Z x))
      atTop (𝓝 (W.val x)) := by
  have hh := (h x {x} isCompact_singleton
    (singleton_subset_iff.mpr (mem_chart_source Z x))).2.tendsto_at (mem_singleton x)
  rw [frame_self,ContinuousLinearMap.id_apply] at hh
  exact hh

theorem sample (h : CompactVelocity g r W) (x : Y) (L : Z →L[ℂ] ℂ)
    (hz : ∀ m, L (chartAt Z x ((g m).e x) - origin Z x) = 0) :
    L (W.val x) = 0 := by
  have ht := (L.continuous.tendsto _).comp (h.point x)
  apply tendsto_nhds_unique ht
  exact tendsto_const_nhds.congr' (Eventually.of_forall fun m => by
    simp only [Function.comp_apply,map_smul,hz,smul_zero])

end CompactVelocity

end ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
