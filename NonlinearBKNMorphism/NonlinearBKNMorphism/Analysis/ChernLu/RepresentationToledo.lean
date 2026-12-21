import NonlinearBKNMorphism.Analysis.ChernLu.RepresentationSuspension
import NonlinearBKNMorphism.Analysis.ChernLu.ToledoDegree

/-!
# A common Toledo number for a monodromy representation

A smooth isometry-equivariant interpolation on the target supplies
a homotopy for any two section maps. The signed bounds therefore
apply to a common number.
-/

noncomputable section
namespace NonlinearBKNMorphism.ChernLu.Normal.Representation

open Bochner NonlinearHodge.PaperGeometry Graphs.Suspension
open NzLean.NonlinearHarmonicMetrics.Definition520
open scoped Manifold Topology ContDiff Canonical

universe u

local instance toledoUnderlying (Y : ComplexManifold.{u}) :
    IsManifold 𝓘(ℝ,Y.model) ∞ Y.carrier := Subfibrations.realAtlasOfComplex _ _

variable {K : KahlerBase.{u}} (L : Representation K)
    (Ω : Subfibrations.TwoForm K.S.model K.S.carrier)
    (hΩ : Subfibrations.Hermitian (baseComplex K.S.model K.S.carrier) Ω)
    (η : Subfibrations.TwoForm L.Y.model L.Y.carrier)
    (hη : Subfibrations.Hermitian (baseComplex L.Y.model L.Y.carrier) η)
    (hp : Preserves L η)
    {κ : ℝ}


variable (hd : Subfibrations.ClosedTwo η)

open MeasureTheory

variable [MeasurableSpace K.S.model] [BorelSpace K.S.model]
    [MeasurableSpace K.S.carrier] [BorelSpace K.S.carrier]

local instance : CompactSpace K.S.carrier := K.compact
local instance : FiniteDimensional ℝ K.S.model := Module.Finite.trans (R := ℝ) ℂ K.S.model

abbrev SmoothSections := Sections.SmoothSection K.S.model L.Y.model (L.project (D K))

def number (u : SmoothSections L) := Anti.toledo (suspension L) u Ω hΩ η

variable (hn : Module.finrank ℂ K.S.model = 1)
    (J : Anti.Interpolation K.PiOne L.Y)

include hp hd hn J hη in
theorem number_eq (u v : SmoothSections L) : number L Ω hΩ η u = number L Ω hΩ η v :=
  Anti.toledo_eq_of_interpolation (suspension L) (holCharts L) (L.project_smooth (D K))
    Ω hΩ η hη (isometric L hp) hd hn J u v PathCover.smooth_branch

variable {genus : ℕ}
    (hvol : (wedgeVolume Ω hΩ).real Set.univ = 4 * Real.pi * (genus - 1))
    (hb : cotangentBound Ω hΩ (-1))

include hp hd hn hη hvol hb in
theorem number_bounds (u : SmoothSections L) (hk : 0 < κ) (hc : sectionalBound η hη κ) :
    let φ := ((suspension L).lift ⟨u.map,u.right⟩).val
    (MDifferentiable 𝓘(ℂ,K.S.model) 𝓘(ℂ,L.Y.model) φ →
      0 ≤ number L Ω hΩ η u ∧ number L Ω hΩ η u ≤ (genus - 1) / κ) ∧
    ((∀ p, Anti.At K.S.model L.Y.model φ p) →
      -((genus - 1 : ℝ) / κ) ≤ number L Ω hΩ η u ∧ number L Ω hΩ η u ≤ 0) :=
  Anti.signed_milnor_wood (suspension L) (holCharts L) u Ω hΩ η hη hn hb hk hc
    (isometric L hp) hvol (L.project_smooth (D K)) hd

include hp hd hn hη hvol hb J in
theorem common_number {r : ℝ} (hr : 0 < r) (hc : sectionalBound η hη (1 / (2 * r)))
    (u : SmoothSections L)
    (hs : let φ := ((suspension L).lift ⟨u.map,u.right⟩).val
      MDifferentiable 𝓘(ℂ,K.S.model) 𝓘(ℂ,L.Y.model) φ ∨
      ∀ p, Anti.At K.S.model L.Y.model φ p) :
    ∃! τ : ℝ, (∀ v, number L Ω hΩ η v = τ) ∧ |τ| ≤ r * (2 * genus - 2) := by
  refine ⟨number L Ω hΩ η u, ⟨fun v => number_eq L Ω hΩ η hη hp hd hn J v u,?_⟩,
    fun _ h => (h.1 u).symm⟩
  exact Anti.rank_bound (suspension L) (holCharts L) u Ω hΩ η hη hn hb
    (isometric L hp) hvol (L.project_smooth (D K)) hd hr hc hs

end NonlinearBKNMorphism.ChernLu.Normal.Representation

