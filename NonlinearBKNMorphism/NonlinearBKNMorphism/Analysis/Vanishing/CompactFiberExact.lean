import NonlinearBKNMorphism.Cohomology.Sections.ExactDegree
import NonlinearBKNMorphism.Cohomology.Sections.ClosedPowerOfClosed
import NonlinearBKNMorphism.Geometry.Coupling.FiberMean

/-!
# Exact forms and compact fibers

An exact two-form cannot restrict to a Hermitian form on a nonempty
compact complex fiber of positive complex dimension. Closedness follows
from exactness, so the penultimate power is closed as well.
-/

noncomputable section
namespace NonlinearBKNMorphism

open MeasureTheory Coupling Coupling.Global Graphs.Hamiltonian
open scoped Manifold Topology ContDiff

variable {V Y : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V]
    [IsScalarTower ℝ ℂ V] [TopologicalSpace Y] [ChartedSpace V Y]
    [FiniteDimensional ℂ V] [IsManifold 𝓘(ℂ,V) 1 Y] [SecondCountableTopology Y]

local instance compactFiberExactSmooth : IsManifold 𝓘(ℝ,V) ∞ Y := Graphs.realBaseSmooth V Y
local instance compactFiberExactRank : FiniteDimensional ℝ V := Module.Finite.trans (R := ℝ) ℂ V

namespace Bochner

/-- Pairing a Hermitian form with its own penultimate power gives the total volume. -/
theorem twoDegree_self [MeasurableSpace V] [BorelSpace V] [MeasurableSpace Y] [BorelSpace Y]
    (Ω : Subfibrations.TwoForm V Y)
    (hΩ : Subfibrations.Hermitian (baseComplex V Y) Ω)
    (hn : 0 < Module.finrank ℂ V) :
    twoDegree Ω hΩ Ω = (wedgeVolume Ω hΩ).real Set.univ := by
  rw [twoDegree_eq_integral Ω hΩ hn,← wedgeVolume_eq_metric hΩ]
  have ht (y : Y) : contraction (unitaryFrame Ω hΩ y) (fun a b => Global.val Ω y ![a,b]) /
      (Module.finrank ℂ V : ℝ) = 1 := by
    have h (i : Fin (Module.finrank ℂ V)) :
        Global.val Ω y ![unitaryFrame Ω hΩ y i,Complex.I • unitaryFrame Ω hΩ y i] = 1 := by
      simpa [realFrame] using unitaryFrame_spec Ω hΩ y (.inl i) (.inl i)
    have hn' : (Module.finrank ℂ V : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    simp [contraction,h,hn']
  simp_rw [ht]
  simp

/-- A nonempty compact Hermitian manifold of positive complex dimension
has no primitive for its fundamental form. -/
theorem hermitian_not_exact [T2Space Y] [CompactSpace Y] [Nonempty Y]
    {Ω : Subfibrations.TwoForm V Y}
    (hΩ : Subfibrations.Hermitian (baseComplex V Y) Ω)
    (hn : 0 < Module.finrank ℂ V) : ¬ ExactTwo Ω := by
  intro he
  let _ := borel V
  let _ : BorelSpace V := ⟨rfl⟩
  let _ := borel Y
  let _ : BorelSpace Y := ⟨rfl⟩
  have h := twoDegree_exact Ω hΩ hn (closedPowerOn_of_closed he.smooth he.closed _) he
  rw [twoDegree_self Ω hΩ hn,wedgeVolume_eq_metric hΩ] at h
  let G := baseMetric Ω hΩ
  let b := Module.finBasis ℝ V
  let μ := G.volume b (Module.finrank ℂ V)
  let _ := G.locallyFinite b (Module.finrank ℂ V)
  let _ := G.openPos b (Module.finrank ℂ V)
  have hp : 0 < μ.real Set.univ :=
    ENNReal.toReal_pos (isOpen_univ.measure_pos μ Set.univ_nonempty).ne' (measure_ne_top _ _)
  exact hp.ne' h

end Bochner

open Bochner

variable {A X S : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [TopologicalSpace X] [ChartedSpace A X] [T2Space Y] [CompactSpace Y] [Nonempty Y]
    {f : X → S} {s : S} {Ω : Subfibrations.TwoForm A X}

/-- Remark 3.9 applied to a specified fiber of the ambient projection. -/
theorem Coupling.Global.FiberSlice.not_exact (F : FiberSlice V Y f s Ω)
    (hn : 0 < Module.finrank ℂ V) : ¬ ExactTwo Ω := by
  intro he
  exact hermitian_not_exact F.positive hn (he.pull F.smooth)

end NonlinearBKNMorphism
