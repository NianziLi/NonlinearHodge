import ComplexFiberBundle.Geometry.KahlerFibrations.InfinitesimalLineActions
import Batteries.Tactic.OpenPrivate

noncomputable section
open Filter Set Topology
open scoped Manifold ContDiff
open NonlinearHodge.PaperGeometry
open NzLean.RelativelyKahlerFibrations.Lemma426
namespace ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6


open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.Mabuchi.IntegralTransport
open NzLean.HolomorphicConnections.FiniteEvaluationsForVerticalFields
open ComplexFiberBundle.Geometry.KahlerFibrations.ChernCircle
open ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedKilling
open ComplexFiberBundle.Geometry.KahlerFibrations.Matsushima

variable {n : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y] {ι : Type*} {L : LineAtlas n Y ι}

local notation "Z" => Coord n

theorem LinearLift.smul {W : holFields Z Y} {b : ι → Y → ℂ}
    (h : LinearLift L W b) (a : ℂ) : LinearLift L (a • W) (fun i y => a * b i y) := by
  constructor
  · intro i c z hz hi
    exact (contDiffAt_const (c := a)).mul (h.hol i c _ hz hi)
  · intro i l c z hz hi hl
    have e : patchField (a • W) c z = a • patchField W c z :=
      map_smul (fderiv ℂ (reader c ∘ (chartAt Z (c.param z)).symm)
        (chartAt Z (c.param z) (c.param z))) a (W.val (c.param z))
    rw [e,map_smul,h.change i l c z hz hi hl,smul_eq_mul]
    ring

theorem LinearLift.add {W V : holFields Z Y} {b d : ι → Y → ℂ}
    (h : LinearLift L W b) (h' : LinearLift L V d) :
    LinearLift L (W + V) (fun i y => b i y + d i y) := by
  constructor
  · intro i c z hz hi
    exact (h.hol i c _ hz hi).add (h'.hol i c _ hz hi)
  · intro i l c z hz hi hl
    rw [patch_add,map_add,h.change i l c z hz hi hl,h'.change i l c z hz hi hl]
    ring

/-- Holomorphic vector fields whose infinitesimal action lifts to the line. -/
def liftableFields (L : LineAtlas n Y ι) : Submodule ℂ (holFields Z Y) where
  carrier := {W | ∃ b, LinearLift L W b}
  zero_mem' := by
    refine ⟨fun _ _ => 0,fun _ _ _ _ _ => contDiffAt_const,?_⟩
    intro i l c z hz hi hl
    have e : patchField (0 : holFields Z Y) c z = 0 := by
      unfold patchField
      exact map_zero _
    rw [e,map_zero,sub_zero,zero_mul]
  add_mem' := by
    rintro W V ⟨b,h⟩ ⟨d,h'⟩
    exact ⟨_,h.add h'⟩
  smul_mem' := by
    rintro a W ⟨b,h⟩
    exact ⟨_,h.smul a⟩

end ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
