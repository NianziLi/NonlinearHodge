import ComplexFiberBundle.Geometry.KahlerFibrations.CompactVelocity
import ComplexFiberBundle.Geometry.Mabuchi.SmallAutomorphismsYieldGroupFlow

noncomputable section
open Set Filter Topology TopologicalSpace ChartedSpace
open scoped Manifold ContDiff
open NonlinearHodge.PaperGeometry
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.HolomorphicConnections.FiniteEvaluationsForVerticalFields
namespace ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
local notation "Z" => Coord n


open ComplexFiberBundle.Geometry.Mabuchi
variable [IsManifold 𝓘(ℂ,Coord n) ⊤ Y] [T2Space Y] [SecondCountableTopology Y]

namespace CompactVelocity

/-- A compact limit of scaled holomorphic displacements is holomorphic
in the entire range of the chosen chart. -/
theorem coordinateLimit (g : ℕ → Bihol n Y) (r : ℕ → ℝ) (X : Y → Z)
    (y : Y)
    (h : ∀ K : Set Y, IsCompact K → K ⊆ (chartAt Z y).source →
      (∀ᶠ m in atTop, MapsTo (g m).e K (chartAt Z y).source) ∧
      TendstoUniformlyOn (fun m x => (r m : ℂ)⁻¹ •
        (chartAt Z y ((g m).e x) - chartAt Z y x))
        (fun x => frame Z y x (X x)) atTop K) :
    DifferentiableOn ℂ (fun z => atFrame Z y z X) (chartAt Z y).target := by
  let M : ComplexManifold.{0} := { carrier := Y, model := Z }
  let e := chartAt Z y
  let F (m : ℕ) (z : Z) := (r m : ℂ)⁻¹ • (e ((g m).e (e.symm z)) - z)
  apply differentiableOn_of_compactComplexLimits (f := F) e.open_target
  intro K hK hs
  have hc := hK.image_of_continuousOn (e.symm.continuousOn.mono hs)
  have hy : e.symm '' K ⊆ e.source := by
    rintro _ ⟨z,hz,rfl⟩
    exact e.map_target (hs hz)
  obtain ⟨hm,hl⟩ := h _ hc hy
  constructor
  · filter_upwards [hm] with m hm
    intro z hz
    exact ((chartD (standardChart M y) (standardChart M y) (g m).hol (hs hz)
      (hm ⟨z,hz,rfl⟩)).sub differentiableAt_id).const_smul ((r m : ℂ)⁻¹)
  · rw [Metric.tendstoUniformlyOn_iff] at hl ⊢
    intro ε hε
    filter_upwards [hl ε hε] with m hm
    intro z hz
    have eq := hm (e.symm z) ⟨z,hz,rfl⟩
    rw [show chartAt Z y (e.symm z) = z from e.right_inv (hs hz)] at eq
    exact eq

theorem continuous {g : ℕ → Bihol n Y} {r : ℕ → ℝ} {W : holFields (Coord n) Y}
    (h : CompactVelocity g r W) (y : Y) :
    ContinuousOn (fun x => frame Z y x (W.val x)) (chartAt Z y).source := by
  have hc := (coordinateLimit g r W.val y (h y)).continuousOn.comp
    (chartAt Z y).continuousOn (fun _ hx => (chartAt Z y).map_source hx)
  exact hc.congr fun x hx => (atFrame_chart Z y x hx W.val).symm

end CompactVelocity

end ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
