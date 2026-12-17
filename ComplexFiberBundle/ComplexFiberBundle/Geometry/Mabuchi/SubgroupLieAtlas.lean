import ComplexFiberBundle.Geometry.Mabuchi.SubgroupCoordinateLaws

noncomputable section
open Filter Set Topology
open scoped Manifold ContDiff
open NonlinearHodge.PaperGeometry
open NzLean.RelativelyKahlerFibrations.Lemma426
open ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
namespace ComplexFiberBundle.Geometry.Mabuchi.Albanese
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
  [IsManifold 𝓘(ℂ,Coord n) ⊤ Y] {H : Subgroup (Bihol n Y)}

local notation "Z" => Coord n

open SubgroupCoordinates

variable [CompactSpace Y] [T2Space Y] [SecondCountableTopology Y]

/-- A subgroup whose normalized velocities lie in a linear space
realized by genuine holomorphic motions is a complex Lie group in its
compact-open topology. The evaluation action is jointly holomorphic. -/
theorem subgroupLieAtlas (H : Subgroup (Bihol n Y)) (S : Submodule ℂ (holFields Z Y))
    (hv : ∀ (g : ℕ → Bihol n Y) (r : ℕ → ℝ) (W : holFields Z Y),
      (∀ i, g i ∈ H) → CompactVelocity g r W → Tendsto r atTop (𝓝 0) →
      (∀ i, 0 < r i) → W ∈ S)
    (hm : ∀ (d : ℕ) (W : Fin d → holFields Z Y), (∀ i, W i ∈ S) →
      ∃ F : (Fin d → ℂ) → H, F 0 = 1 ∧
      (∀ᶠ p in 𝓝 (0 : Fin d → ℂ), ∀ y,
        MDifferentiableAt ((𝓘(ℂ,Fin d → ℂ)).prod (𝓘(ℂ,Z))) 𝓘(ℂ,Z)
          (fun q : (Fin d → ℂ) × Y => (F q.1).val.e q.2) (p,y) ∧
        MDifferentiableAt ((𝓘(ℂ,Fin d → ℂ)).prod (𝓘(ℂ,Z))) 𝓘(ℂ,Z)
          (fun q : (Fin d → ℂ) × Y => (F q.1).val.e.symm q.2) (p,y)) ∧
      ∀ y v, fderiv ℂ (fun p => chartAt Z y ((F p).val.e y)) 0 v =
        ∑ i, v i • (W i).val y) :
    letI := actionTopology (evalGroup H)
    ∃ (d : ℕ) (c : ChartedSpace (Fin d → ℂ) H),
      letI := c
      LieGroup 𝓘(ℂ,Fin d → ℂ) ⊤ H ∧
      MDifferentiable ((𝓘(ℂ,Fin d → ℂ)).prod 𝓘(ℂ,Z)) 𝓘(ℂ,Z)
        (fun q : H × Y => q.1.val.e q.2) := by
  let := actionTopology (evalGroup H)
  let := (subgroupTopology.{0} H).1
  obtain ⟨d,x,l,W,hsep,hW,hs⟩ := subgroupSamples S
  obtain ⟨F,h₀,hF,hv'⟩ := hm d W hW
  have reg : RegularMotion F := hF.mono fun _ h y => (h y).1
  have inv : RegularMotion (fun p => (F p)⁻¹) := hF.mono fun _ h y => (h y).2
  have hd (v : Fin d → ℂ) (i) :
      l i (fderiv ℂ (fun p => chartAt Z (x i) ((F p).val.e (x i))) 0 v) = v i := by
    rw [hv']
    exact hs v i
  obtain ⟨e,r,he,he₀,ef,es,hr⟩ := SubgroupCoordinates.chart x l h₀ reg hd S hv hsep
  obtain ⟨hm,hi,hc⟩ := laws x ef hr h₀ reg inv es
  obtain ⟨c,hG,_,hb,hz⟩ := localComplexLieAtlas e he he₀ hm hi hc
  let := c
  let := hG
  exact ⟨d,c,hG,evaluation inv (fun g p => (hb g p).trans
    (congrArg (fun a => g * a) (es p))) hz⟩

end ComplexFiberBundle.Geometry.Mabuchi.Albanese
end
