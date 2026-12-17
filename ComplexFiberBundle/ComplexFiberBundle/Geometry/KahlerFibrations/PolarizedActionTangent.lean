import ComplexFiberBundle.Geometry.KahlerFibrations.InfinitesimalLineActions
import ComplexFiberBundle.Geometry.KahlerFibrations.FiberDifferential
import Batteries.Tactic.OpenPrivate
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

open private in_chart param_derivative from
  ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedInfinitesimalAction

theorem tangent_rho (A : PolarizedAction L (complexFrame G)) (a : G.model) (y : Y) :
    tangentD ℝ G.model Z (fun g => (A.act g).e y) 1 a = (A.rho a).val y := by
  obtain ⟨c,_,hc⟩ := smoothPatchCover (n := n) y
  obtain ⟨x,hx,rfl⟩ := hc
  let g := fun k => (A.act k).e (c.param x)
  let u := fun z => reader c (g ((complexFrame G).pt z))
  let j := chartAt G.model (1:G.carrier)
  let p := j 1
  have h0 : g 1 = c.param x := A.one _
  have hu : u 0 = x := by
    dsimp [u]
    rw [(complexFrame G).pt_zero,h0,read_param_c c hx]
  have hcont : Continuous g := A.cont.comp (continuous_id.prodMk continuous_const)
  have hd : HasFDerivAt (fun z => chartAt Z (g 1) (g ((complexFrame G).pt z)))
      ((tangentD ℝ Z Z c.param x).comp (fderiv ℝ u 0)) 0 := by
    have hp' : HasFDerivAt (fun z => chartAt Z (c.param x) (c.param z))
        (tangentD ℝ Z Z c.param x) (u 0) := by rw [hu]; exact param_derivative c x hx
    have du : DifferentiableAt ℝ u 0 :=
      ((A.eval_reg c x hx).restrict_scalars ℝ).differentiableAt (by simp) |>.comp
        (f := fun z => (z,x)) (0:G.model) (differentiableAt_id.prodMk (differentiableAt_const x))
    have lim := (hcont.tendsto 1).comp (complexFrame G).pt_lim
    rw [h0] at lim ⊢
    apply (hp'.comp 0 du.hasFDerivAt).congr_of_eventuallyEq
    filter_upwards [lim.eventually (c.openImage.eventually_mem ⟨x,hx,rfl⟩)] with z hz
    exact congrArg (chartAt Z (c.param x)) (readSpec c hz).2.1.symm
  have ht : HasFDerivAt (fun z => z-p) (ContinuousLinearMap.id ℝ G.model) p :=
    (hasFDerivAt_id (𝕜 := ℝ) p).sub_const p
  have hd' : HasFDerivAt (fun z => chartAt Z (g 1) (g ((complexFrame G).pt z)))
      ((tangentD ℝ Z Z c.param x).comp (fderiv ℝ u 0)) (p-p) := by rwa [sub_self]
  have he : tangentD ℝ G.model Z g 1 = (tangentD ℝ Z Z c.param x).comp (fderiv ℝ u 0) := by
    apply in_chart hcont.continuousAt
    have hh := hd'.comp (f := fun z => z-p) p ht
    refine hh.congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
    change chartAt Z (g 1) (g (j.symm z)) = chartAt Z (g 1) (g (j.symm (z-p+p)))
    rw [sub_add_cancel]
  rw [← patchField_tangent (A.rho a) c x hx,← A.rho_tangent c x hx]
  exact DFunLike.congr_fun he a

theorem LinearLift.tangent [CompactSpace Y] [T2Space Y]
    (A : PolarizedAction L (complexFrame G)) {W : holFields Z Y} {b : ι → Y → ℂ}
    (hb : LinearLift L W b) :
    ∃ ξ : G.model, ∀ y : Y, tangentD ℝ G.model Z (fun g => (A.act g).e y) 1 ξ = W.val y := by
  obtain ⟨ξ,rfl⟩ := hb.in_range A
  exact ⟨ξ,tangent_rho A ξ⟩

end ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
end
