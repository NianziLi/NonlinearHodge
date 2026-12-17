import ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedInfinitesimalAction
import ComplexFiberBundle.Geometry.KahlerFibrations.PrincipalAxes

noncomputable section
open Set Filter Topology TopologicalSpace ChartedSpace
open scoped Manifold ContDiff
open NonlinearHodge.PaperGeometry
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.Mabuchi.IntegralTransport
open NzLean.HolomorphicConnections.FiniteEvaluationsForVerticalFields
open ComplexFiberBundle.Geometry.KahlerFibrations.ChernCircle
open ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedKilling
open ComplexFiberBundle.Geometry.KahlerFibrations.Matsushima
open NzLean.RelativelyKahlerFibrations.Lemma426
open ComplexFiberBundle.Geometry.KahlerFibrations.Reduction
namespace ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

namespace FiberCalculus

variable {E F M N : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
  [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace N] [ChartedSpace F N]

theorem realTangent {g : M → N} {y : M}
    (h : MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,F) g y) :
    MDifferentiableAt 𝓘(ℝ,E) 𝓘(ℝ,F) g y ∧
    tangentD ℝ E F g y = (tangentD ℂ E F g y).restrictScalars ℝ := by
  have d := h.hasMFDerivAt.2
  change HasFDerivWithinAt
    (fun z => chartAt F (g y) (g ((chartAt E y).symm z))) (tangentD ℂ E F g y)
    (Set.range (@id E)) (chartAt E y y) at d
  rw [Set.range_id,hasFDerivWithinAt_univ] at d
  have h' : HasMFDerivAt 𝓘(ℝ,E) 𝓘(ℝ,F) g y ((tangentD ℂ E F g y).restrictScalars ℝ) :=
    ⟨h.continuousAt,(d.restrictScalars ℝ).hasFDerivWithinAt⟩
  exact ⟨h'.mdifferentiableAt,h'.mfderiv⟩

omit [NormedSpace ℝ E] [NormedSpace ℝ F] [IsScalarTower ℝ ℂ E] [IsScalarTower ℝ ℂ F] in
theorem targetModel {g : M → F} {y : M}
    (h : MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,F) g y) :
    tangentD ℂ E F g y = fderiv ℂ (g ∘ (chartAt E y).symm) (origin E y) := by
  have d := h.hasMFDerivAt.2
  change HasFDerivWithinAt (g ∘ (chartAt E y).symm) (tangentD ℂ E F g y)
    (Set.range (@id E)) (origin E y) at d
  rw [Set.range_id,hasFDerivWithinAt_univ] at d
  exact d.fderiv.symm

end FiberCalculus

variable {n : ℕ}
local notation "Z" => Coord n

/-- Pushing a patch representative forward recovers the vector field in
the preferred coordinates used by the manifold derivative. -/
theorem patchField_tangent {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
    [MeasurableSpace Y] [IsManifold 𝓘(ℂ,Coord n) ∞ Y]
    (W : holFields Z Y) (c : Patch n Y) (x : Z) (hx : x ∈ c.dom) :
    tangentD ℝ Z Z c.param x (patchField W c x) = W.val (c.param x) := by
  have hy : c.param x ∈ chartSet c := ⟨x,hx,rfl⟩
  have dr := (readSpec c hy).2.2
  have hc : MDifferentiableAt 𝓘(ℂ,Z) 𝓘(ℂ,Z) c.param (reader c (c.param x)) := by
    rw [read_param_c c hx]
    exact c.hol x hx
  have he : c.param ∘ reader c =ᶠ[𝓝 (c.param x)] id := by
    filter_upwards [c.openImage.mem_nhds hy] with y h
    exact (readSpec c h).2.1
  have hh := Axes.chain (g := c.param) (f := reader c) hc dr (W.val (c.param x))
  rw [Axes.germ he, Axes.dId, read_param_c c hx, FiberCalculus.targetModel dr] at hh
  rw [(FiberCalculus.realTangent (c.hol x hx)).2]
  exact hh

end ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
