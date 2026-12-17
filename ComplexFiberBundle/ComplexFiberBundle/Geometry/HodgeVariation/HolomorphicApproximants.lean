import ComplexFiberBundle.Geometry.HodgeVariation.BarApproximation
import ComplexFiberBundle.Geometry.HodgeVariation.BarLocalSmooth

noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff Topology
namespace ComplexFiberBundle.Geometry.HodgeVariation.PlanarDolbeault

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

/-- Weyl's lemma in the strong-approximation form needed for limits of
chartwise smooth coefficients. -/
theorem holomorphic_of_approximants {U K : Set ℂ} (hU : IsOpen U) (hK : IsCompact K)
    (f : ℕ → ℂ → ℂ) (hf : ∀ n, ContDiff ℝ ∞ (f n)) (hs : ∀ n, tsupport (f n) ⊆ K)
    (g : ℂ → ℂ) (hg : MemLp g 2 volume)
    (hc : Tendsto (fun n => lpNorm (f n - g) 2 volume) atTop (𝓝 0))
    (hd : Tendsto (fun n => lpNorm (dbar (f n)) 2 (volume.restrict U)) atTop (𝓝 0)) :
    ∃ h : ℂ → ℂ, DifferentiableOn ℂ h U ∧ h =ᵐ[volume.restrict U] g := by
  have hw := weakBar_of_approximants hK f hf hs g hg hc hd
  apply hw.holomorphic_of_local hU
  exact local_smooth_of_weakBar (κ := Unit) hU (w := fun _ => g)
    (F := fun _ => 0) (G := fun _ _ => 0) (P := fun _ _ _ => 0) (Q := fun _ _ _ => 0)
    (fun _ K _ _ => hg.restrict K) (fun _ => hw)
    (fun _ => Eventually.of_forall fun _ => by simp) (fun _ => contDiffOn_const)
    (fun _ _ => contDiffOn_const) (fun _ _ => contDiffOn_const) ()

end ComplexFiberBundle.Geometry.HodgeVariation.PlanarDolbeault
end
