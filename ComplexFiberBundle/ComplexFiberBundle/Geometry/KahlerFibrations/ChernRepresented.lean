import ComplexFiberBundle.Geometry.Mabuchi.AxisOrbitPotential
import ComplexFiberBundle.Geometry.Mabuchi.PolarizedPotentialClass

noncomputable section
open Filter Set Topology
open scoped Manifold ContDiff
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open ComplexFiberBundle.Geometry.KahlerFibrations.ChernCircle
open ComplexFiberBundle.Geometry.Mabuchi.OrbitMinimum

namespace ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames

variable {n : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
    [MeasurableSpace Y] [BorelSpace Y] [IsManifold 𝓘(ℂ,Coord n) ⊤ Y]
    [CompactSpace Y] [T2Space Y] {ι : Type*} {L : LineAtlas n Y ι}
    {Ω η : Forms n Y}

/-- Express the Chern class in the potential convention of the segment test. -/
theorem represents_iff_chern (ho : Kahler Ω) (hL : InChernClass L Ω) :
    (∃ v : Y → ℝ, RepresentsForm Ω η v) ↔ Kahler η ∧ InChernClass L η := by
  rw [← CscK.potential_iff_chern ho hL]
  constructor
  · rintro ⟨v,hv,he,hd⟩
    exact ⟨ho,he,v,hv,hd⟩
  · rintro ⟨_,he,v,hv,hd⟩
    exact ⟨v,hv,he,hd⟩

end ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
end
