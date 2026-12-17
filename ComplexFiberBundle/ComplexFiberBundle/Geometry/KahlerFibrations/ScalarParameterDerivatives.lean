import ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedProductLifts
import ComplexFiberBundle.Geometry.KahlerFibrations.FiberDifferential
import ComplexFiberBundle.Geometry.HolomorphicConnections.JointHolomorphicCriterion
import ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedActionSamples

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
open ComplexFiberBundle.Algebra.LieGroups.RealCenter
open NzLean.RelativelyKahlerFibrations.Lemma426
namespace ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {n : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y] [BorelSpace Y] [IsManifold 𝓘(ℂ, Coord n) ∞ Y]
  {ι : Type*} {L : LineAtlas n Y ι}
  {G : ComplexManifold.{0}} [Group G.carrier] [LieGroup 𝓘(ℂ,G.model) ∞ G.carrier]

local notation "Z" => Coord n
local notation "C" => complexFrame G

open ComplexFiberBundle.Geometry.HolomorphicConnections
open NonlinearHodge.PaperGeometry.MultiComplexRegularity

section Parameter
variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V]

theorem scalar_parameter_derivative {K : E × V → ℂ} {s : E} {z : V}
    (h : ∀ᶠ p in 𝓝 (s,z), ContDiffAt ℝ ∞ K p ∧
      DifferentiableAt ℂ (fun w => K (p.1,w)) p.2) (d : E) :
    DifferentiableAt ℂ (fun w => fderiv ℝ (fun t => K (t,w)) s d) z := by
  let M : E × (V × ℂ) → V × ℂ := fun p => (0,K (p.1,p.2.1))
  have hd : ∀ᶠ p in 𝓝 (s,z,0), ContDiffAt ℝ ∞ M p ∧
      DifferentiableAt ℂ (fun w => M (p.1,w)) p.2 := by
    have hc : ContinuousAt (fun p : E × V × ℂ => (p.1,p.2.1)) (s,z,0) :=
      continuousAt_fst.prodMk (continuousAt_fst.comp continuousAt_snd)
    filter_upwards [hc.eventually h] with p hp
    exact ⟨contDiffAt_const.prodMk (hp.1.comp p
      (contDiffAt_fst.prodMk (contDiffAt_fst.comp p contDiffAt_snd))),
      (differentiableAt_const _).prodMk (hp.2.comp p.2 differentiableAt_fst)⟩
  have hm := ProductCoordinates.holomorphic_parameter_derivative hd d
  have hh := (hm.comp (f := fun x : V => (x,(0:ℂ))) z
    (differentiableAt_id.prodMk (differentiableAt_const _))).snd
  apply hh.congr_of_eventuallyEq
  have he : ContinuousAt (fun w : V => (s,w)) z := continuousAt_const.prodMk continuousAt_id
  filter_upwards [he.eventually h] with w hw
  have h1 := ((hw.1.differentiableAt (by simp)).hasFDerivAt.comp s
    (hasFDerivAt_prodMk_left (𝕜 := ℝ) s w))
  have h2 := (hasFDerivAt_const (𝕜 := ℝ) (0 : V) s).prodMk h1
  change fderiv ℝ (fun t => K (t,w)) s d = (fderiv ℝ (fun t => ((0:V),K (t,w))) s d).2
  exact DFunLike.congr_fun (h1.fderiv.trans
    (congrArg (fun l => (ContinuousLinearMap.snd ℝ V ℂ).comp l) h2.fderiv).symm) d

end Parameter

namespace Multiplier
variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] {s : B}

theorem joint_smooth {c : Patch n Y} {z : Z} (hz : z ∈ c.dom)
    {f : B → Y → ℂ}
    (h : ContMDiffAt ((𝓘(ℝ,B)).prod (𝓘(ℝ,Z))) 𝓘(ℝ,ℂ) ∞
      (Function.uncurry f) (s,c.param z)) :
    ContDiffAt ℝ ∞ (fun p : B × Z => f p.1 (c.param p.2)) (s,z) := by
  have hd : ContMDiffAt 𝓘(ℂ,Z) 𝓘(ℂ,Z) ∞ c.param z := by
    exact (WeakPrimitive.Distributional.allPatchesSmooth c).1.contMDiffAt (c.openDom.mem_nhds hz)
  have hd' : ContMDiffAt 𝓘(ℝ,Z) 𝓘(ℝ,Z) ∞ c.param z := by
    rw [contMDiffAt_iff] at hd ⊢
    exact ⟨hd.1,hd.2.restrict_scalars ℝ⟩
  have he : ContMDiffAt 𝓘(ℝ,B × Z) 𝓘(ℝ,B) ∞ Prod.fst (s,z) :=
    contMDiffAt_iff_contDiffAt.mpr contDiffAt_fst
  have he' : ContMDiffAt 𝓘(ℝ,B × Z) 𝓘(ℝ,Z) ∞ Prod.snd (s,z) :=
    contMDiffAt_iff_contDiffAt.mpr contDiffAt_snd
  exact contMDiffAt_iff_contDiffAt.mp (h.comp (s,z) (he.prodMk (hd'.comp (s,z) he')))

end Multiplier

end ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
end
