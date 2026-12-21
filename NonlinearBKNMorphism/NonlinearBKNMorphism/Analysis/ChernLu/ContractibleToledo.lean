import NonlinearBKNMorphism.Analysis.ChernLu.ContractibleSuspension
import NonlinearBKNMorphism.Analysis.ChernLu.RepresentationDescent
import NonlinearBKNMorphism.Cohomology.Sections.SmoothCylinder

/-!
# Section independence of the Toledo number for contractible fibers

The continuous homotopy is obtained by local contractions in suspension
charts. Relative smoothing keeps its endpoints fixed. The intermediate
maps in the resulting smooth homotopy need not be sections.
-/

noncomputable section
namespace NonlinearBKNMorphism.ChernLu.Normal.Anti

open Filter Bochner Schwarz Coupling.Global NonlinearHodge.PaperGeometry Sections
open MeasureTheory
open scoped Manifold Topology ContDiff

universe u v w

variable {Γ : Type*} [Group Γ] {P Y : ComplexManifold.{u}}
    [MulAction Γ P.carrier] [MulAction Γ Y.carrier] {X : Type v} {S : Type w} {f : X → S}
    (A : Suspension Γ P Y f)
    {B V : Type u} [NormedAddCommGroup B] [NormedSpace ℂ B]
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    [TopologicalSpace S] [ChartedSpace B S] [TopologicalSpace X] [ChartedSpace (B × V) X]
    [FiniteDimensional ℂ B] [FiniteDimensional ℂ V]
    [IsManifold 𝓘(ℂ,B) 1 S] [IsManifold 𝓘(ℂ,B × V) 1 X] [IsManifold 𝓘(ℝ,B × V) ∞ X]
    [ContinuousConstSMul Γ P.carrier]
    (C : A.Charts B V)
    (hf : ContMDiff 𝓘(ℝ,B × V) 𝓘(ℝ,B) ∞ f)
    (Ω : Subfibrations.TwoForm B S)
    (hΩ : Subfibrations.Hermitian (baseComplex B S) Ω)
    (η : Subfibrations.TwoForm Y.model Y.carrier)
    (hη : Subfibrations.Hermitian (baseComplex Y.model Y.carrier) η)
    (hi : Isometric Γ Y η)
    (hd : Subfibrations.ClosedTwo η)
    (hn : Module.finrank ℂ B = 1)
    [MeasurableSpace B] [BorelSpace B] [MeasurableSpace S] [BorelSpace S]
    [SecondCountableTopology S] [T2Space S] [CompactSpace S]

local instance : IsManifold 𝓘(ℝ,B) ∞ S := Graphs.realBaseSmooth B S
local instance : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B
local instance : FiniteDimensional ℝ V := Module.Finite.trans (R := ℝ) ℂ V


include C hf hη hi hd hn in
/-- Remark 3.24 for the Toledo number over a compact complex curve. -/
theorem toledo_eq_of_contractible [ContractibleSpace Y.carrier]
    (u v : SmoothSection B V f) :
    toledo A u Ω hΩ η = toledo A v Ω hΩ η := by
  have hh := A.sections_homotopic C hf.continuous
    ⟨u.map,u.smooth.continuous⟩ ⟨v.map,v.smooth.continuous⟩ u.right v.right
  obtain ⟨G,hG,h₀,h₁⟩ :=
    smooth_homotopy (F := B × V) 𝓘(ℝ,B) u.smooth v.smooth hh
  exact toledo_homotopy A C hf Ω hΩ η hη hi hd hn u v G hG h₀ h₁

end NonlinearBKNMorphism.ChernLu.Normal.Anti

namespace NonlinearBKNMorphism.ChernLu.Normal.Representation

open Bochner Schwarz NonlinearHodge.PaperGeometry Graphs.Suspension
open NzLean.NonlinearHarmonicMetrics.Definition520
open scoped Manifold Topology ContDiff Canonical

universe u

local instance contractibleUnderlying (Y : ComplexManifold.{u}) :
    IsManifold 𝓘(ℝ,Y.model) ∞ Y.carrier := Subfibrations.realAtlasOfComplex _ _

variable {K : KahlerBase.{u}} (L : Representation K) [ContractibleSpace L.Y.carrier]
    (Ω : Subfibrations.TwoForm K.S.model K.S.carrier)
    (hΩ : Subfibrations.Hermitian (baseComplex K.S.model K.S.carrier) Ω)
    (η : Subfibrations.TwoForm L.Y.model L.Y.carrier)
    (hη : Subfibrations.Hermitian (baseComplex L.Y.model L.Y.carrier) η)
    (hp : Preserves L η) (hd : Subfibrations.ClosedTwo η)
    [MeasurableSpace K.S.model] [BorelSpace K.S.model]
    [MeasurableSpace K.S.carrier] [BorelSpace K.S.carrier]
    (hn : Module.finrank ℂ K.S.model = 1)

local instance contractibleBaseCompact : CompactSpace K.S.carrier := K.compact
local instance contractibleBaseFinite : FiniteDimensional ℝ K.S.model :=
  Module.Finite.trans (R := ℝ) ℂ K.S.model

include hp hd hn hη in
theorem number_eq_of_contractible (u v : SmoothSections L) :
    number L Ω hΩ η u = number L Ω hΩ η v :=
  Anti.toledo_eq_of_contractible (suspension L) (holCharts L) (L.project_smooth (D K))
    Ω hΩ η hη (isometric L hp) hd hn u v

variable {genus : ℕ}
    (hvol : (wedgeVolume Ω hΩ).real Set.univ = 4 * Real.pi * (genus - 1))
    (hb : cotangentBound Ω hΩ (-1))

include hp hd hn hη hvol hb in
/-- The common value is bounded as soon as a holomorphic or antiholomorphic
equivariant map exists and the indicated curvature bounds hold. -/
theorem toledo_of_contractible
    (g : Suspension.Equivariant K.PiOne (Canonical.cover K) L.Y)
    {r : ℝ} (hr : 0 < r) (hc : sectionalBound η hη (1 / (2 * r)))
    (hg : MDifferentiable 𝓘(ℂ,K.S.model) 𝓘(ℂ,L.Y.model) g.val ∨
      ∀ p, Anti.At K.S.model L.Y.model g.val p) :
    ∃! τ : ℝ, (∀ v, number L Ω hΩ η v = τ) ∧ |τ| ≤ r * (2 * genus - 2) := by
  let u := descended L g hg
  refine ⟨number L Ω hΩ η u,
    ⟨fun v => number_eq_of_contractible L Ω hΩ η hη hp hd hn v u,?_⟩,fun _ h => (h.1 u).symm⟩
  have hs : let φ := ((suspension L).lift ⟨u.map,u.right⟩).val
      MDifferentiable 𝓘(ℂ,K.S.model) 𝓘(ℂ,L.Y.model) φ ∨
      ∀ p, Anti.At K.S.model L.Y.model φ p := by
    unfold u
    rw [lift_descended L g hg]
    exact hg
  exact Anti.rank_bound (suspension L) (holCharts L) u Ω hΩ η hη hn hb
    (isometric L hp) hvol (L.project_smooth (D K)) hd hr hc hs

end NonlinearBKNMorphism.ChernLu.Normal.Representation
