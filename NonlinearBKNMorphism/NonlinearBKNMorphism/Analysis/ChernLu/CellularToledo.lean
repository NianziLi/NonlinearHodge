import NonlinearBKNMorphism.Analysis.ChernLu.TriangulatedToledo
import NonlinearBKNMorphism.Analysis.ChernLu.TriangleGenus

/-!
# Toledo estimates from the first Betti number

For a compact hyperbolic curve furnished with a finite oriented
geodesic triangulation, the genus is computed as half the dimension
of its first real cellular cohomology.
-/

noncomputable section
namespace NonlinearBKNMorphism.ChernLu.Normal

open Real Filter Set MeasureTheory Bochner Schwarz NonlinearHodge.PaperGeometry
open scoped Topology Manifold ContDiff
open HalfPlane

namespace Curve

variable {B S : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    [FiniteDimensional ℂ B] [TopologicalSpace S] [ChartedSpace B S]
    [IsManifold 𝓘(ℂ,B) 1 S] [CompactSpace S] [T2Space S]
    [MeasurableSpace B] [BorelSpace B] [MeasurableSpace S] [BorelSpace S]
    [SecondCountableTopology S]
    (Ω : Subfibrations.TwoForm B S) (hΩ : Subfibrations.Hermitian (baseComplex B S) Ω)

attribute [local instance] complexAtlas realAtlas realFinite

variable {F V E : Type*} [Fintype F] [Fintype V] [Fintype E]
    [Nonempty F] {A : Triangulation (baseMetric Ω hΩ) F V E}
    (o : A.Oriented) (hA : A.Links)
    (hn : Module.finrank ℂ B = 1)

include hA in
theorem tangent_degree_cellular (hK : ∀ s, gaussian Ω hΩ s = -1)
    (Ψ : Subfibrations.TwoForm B S) (hΨ : Subfibrations.Hermitian (baseComplex B S) Ψ) :
    tangentDegree Ψ hΨ hn = 2 - 2 * (o.genus : ℝ) := by
  rw [gauss_bonnet Ω hΩ A hn hK Ψ hΨ,o.euler_genus hA]
  push_cast
  rfl

include hA hn in
/-- Changing the hyperbolic metric and geodesic triangulation leaves
the cellular genus unchanged. -/
theorem cellular_genus_independent (hK : ∀ s, gaussian Ω hΩ s = -1)
    (Ψ : Subfibrations.TwoForm B S) (hΨ : Subfibrations.Hermitian (baseComplex B S) Ψ)
    (hK' : ∀ s, gaussian Ψ hΨ s = -1)
    {F' V' E' : Type*} [Fintype F'] [Fintype V'] [Fintype E'] [Nonempty F']
    {A' : Triangulation (baseMetric Ψ hΨ) F' V' E'} (o' : A'.Oriented) (hA' : A'.Links) :
    o.genus = o'.genus := by
  have h := tangent_degree_cellular Ω hΩ o hA hn hK Ψ hΨ
  rw [tangent_degree_cellular Ψ hΨ o' hA' hn hK' Ψ hΨ] at h
  exact_mod_cast (show (o.genus : ℝ) = o'.genus by linarith)

include hA hn in
theorem cellular_area (hK : ∀ s, gaussian Ω hΩ s = -1) :
    (wedgeVolume Ω hΩ).real Set.univ = 4 * π * (o.genus - 1) :=
  area_of_degree Ω hΩ hn hK (tangent_degree_cellular Ω hΩ o hA hn hK Ω hΩ)

end Curve

namespace General.Representation

universe u
attribute [local instance] quotientUnderlying

variable {K : PointedBase.{u}} (L : Representation K)
    [CompactSpace K.S.carrier]
    [MeasurableSpace K.S.model] [BorelSpace K.S.model]
    [MeasurableSpace K.S.carrier] [BorelSpace K.S.carrier]

local instance : FiniteDimensional ℝ K.S.model := Module.Finite.trans (R := ℝ) ℂ K.S.model

variable (Ω : Subfibrations.TwoForm K.S.model K.S.carrier)
    (hΩ : Subfibrations.Hermitian (baseComplex K.S.model K.S.carrier) Ω)
    (η : Subfibrations.TwoForm L.Y.model L.Y.carrier)
    (hη : Subfibrations.Hermitian (baseComplex L.Y.model L.Y.carrier) η)
    (hp : Preserves L η) (hd : Subfibrations.ClosedTwo η)
    (hn : Module.finrank ℂ K.S.model = 1)
    (hK : ∀ s, gaussian Ω hΩ s = -1)

    {F V E : Type*} [Fintype F] [Fintype V] [Fintype E]
    [Nonempty F] {A : Triangulation (baseMetric Ω hΩ) F V E}
    (o : A.Oriented) (hA : A.Links)

include hp hd hn hη hK o hA in
/-- Corollary 3.23 from the local hyperbolic metric and the first cellular Betti number. -/
theorem cellular_milnor_wood {κ : ℝ} (hk : 0 < κ) (hc : sectionalBound η hη κ) :
    (∀ u : SectionsOf L, 0 ≤ number L Ω hΩ η u.val ∧
      number L Ω hΩ η u.val ≤ (o.genus - 1) / κ) ∧
    (∀ u : SmoothSections L, (∀ p, Anti.At K.S.model L.Y.model
      ((suspension L).lift ⟨u.map,u.right⟩).val p) →
      -((o.genus - 1 : ℝ) / κ) ≤ number L Ω hΩ η u ∧ number L Ω hΩ η u ≤ 0) :=
  sectional_milnor_wood L Ω hΩ η hη hp hd hn hK
    (Curve.tangent_degree_cellular Ω hΩ o hA hn hK Ω hΩ) hk hc

variable [ContractibleSpace L.Y.carrier]
    (g : Suspension.Equivariant K.PiOne (Canonical.cover K) L.Y)

include hp hd hn hη hK o hA in
/-- Remark 3.24 from the first cellular Betti number and the curvature of the disk directions. -/
theorem cellular_toledo {r : ℕ} (hr : 0 < r)
    (h : ∀ y v, DiskDirections (Kahler.rawTensor η hη hd y) r v)
    (hm : MDifferentiable 𝓘(ℂ,K.S.model) 𝓘(ℂ,L.Y.model) g.val ∨
      ∀ p, Anti.At K.S.model L.Y.model g.val p) :
    |toledoInvariant L Ω hΩ η| ≤ r * (2 * (o.genus : ℝ) - 2) :=
  toledo_polydisk L Ω hΩ η hη hp hd hn hK
    (Curve.tangent_degree_cellular Ω hΩ o hA hn hK Ω hΩ) g hr h hm

end General.Representation
end NonlinearBKNMorphism.ChernLu.Normal
