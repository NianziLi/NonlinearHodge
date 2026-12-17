import ComplexFiberBundle.Geometry.KahlerFibrations.VelocityLineGluing
import ComplexFiberBundle.Geometry.KahlerFibrations.VelocityLineRatios
import ComplexFiberBundle.Geometry.KahlerFibrations.TransitionCover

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
local notation "Z" => Coord n
variable {W : ↥(holFields (Coord n) Y)}

variable [CompactSpace Y] [T2Space Y] {g : ℕ → Bihol n Y} {r : ℕ → ℝ}

/-- Every holomorphic velocity of polarized automorphisms admits a linear lift.
The given automorphisms need only lift separately to the line bundle. -/
theorem linearLift_of_velocity (L : LineAtlas n Y ι) (hg : ∀ m, g m ∈ polarizedGroup L)
    (hv : CompactVelocity g r W) (ht : Tendsto r atTop (𝓝 0)) (pos : ∀ m, 0 < r m) :
    ∃ b, LinearLift L W b := by
  obtain ⟨d,V,K,a,M,hV,hK,sub,cov,ha,hM,lim⟩ := transitionCover L hv ht pos
  have hη (i j : ι) (y : Y) (hi : y ∈ L.U i) (hj : y ∈ L.U j) :
      Tendsto (fun m => (L.τ i j ((g m).e y) / L.τ i j y - 1) / (r m : ℂ))
        atTop (𝓝 (VelocityFrames.change L W i j y)) := by
    obtain ⟨c,hc⟩ := patchCover (n := n) y
    obtain ⟨hx,he,_⟩ := readSpec c hc
    have hi' : c.param (reader c y) ∈ L.U i := he.symm ▸ hi
    have hj' : c.param (reader c y) ∈ L.U j := he.symm ▸ hj
    have h := transitionLimit L hv ht pos i j c _ hx hi' hj'
    rw [← VelocityFrames.in_patch L W hx hi' hj',he] at h
    exact h
  obtain ⟨b,hb,hchange⟩ := VelocityFrames.coefficients L hg ht pos hV hK sub cov ha hM lim
    (VelocityFrames.change L W) hη
  exact VelocityFrames.extend (U := fun i => interior (K i)) (a := a)
    (fun _ => isOpen_interior) cov (fun i _ hy => ha i (sub i (interior_subset hy))) b hb hchange

end ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
end
