import NonlinearBKNMorphism.Analysis.ChernLu.HyperbolicToledo
import NonlinearBKNMorphism.Analysis.ChernLu.IntrinsicToledo
import NonlinearBKNMorphism.Analysis.ChernLu.HyperbolicTriangulation

/-!
# Gauss–Bonnet and Toledo for a triangulated hyperbolic curve

The only genus datum is the Euler count of a finite geodesic
triangulation. The signed estimates use no input about area or
the degree of a line bundle.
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
    (A : Triangulation (baseMetric Ω hΩ) F V E)
    (hn : Module.finrank ℂ B = 1)

omit [T2Space S] in
include A hn in
theorem hyperbolic_area :
    (wedgeVolume Ω hΩ).real univ = -(2 * π) * Triangulation.euler F V E := by
  rw [wedgeVolume_eq_metric hΩ,hn]
  exact A.area _

include A in
theorem gauss_bonnet (hK : ∀ s, gaussian Ω hΩ s = -1)
    (Ψ : Subfibrations.TwoForm B S) (hΨ : Subfibrations.Hermitian (baseComplex B S) Ψ) :
    tangentDegree Ψ hΨ hn = (Triangulation.euler F V E : ℝ) := by
  rw [tangentDegree_independent Ψ hΨ Ω hΩ hn,tangentDegree_eq]
  simp only [hK,integral_const,smul_eq_mul,hyperbolic_area Ω hΩ A hn]
  field_simp

include A in
theorem tangent_degree_of_genus (hK : ∀ s, gaussian Ω hΩ s = -1)
    {genus : ℕ} (hg : Triangulation.euler F V E = 2 - 2 * (genus : ℤ)) :
    tangentDegree Ω hΩ hn = 2 - 2 * genus := by
  rw [gauss_bonnet Ω hΩ A hn hK Ω hΩ,hg]
  push_cast
  rfl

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
    (hn : Module.finrank ℂ K.S.model = 1) {genus : ℕ}
    (hK : ∀ s, gaussian Ω hΩ s = -1)

    {F V E : Type*} [Fintype F] [Fintype V] [Fintype E]
    (A : Triangulation (baseMetric Ω hΩ) F V E)
    (hg : Triangulation.euler F V E = 2 - 2 * (genus : ℤ))

include hp hd hn hη hK A hg in
/-- Corollary 3.23 from the local hyperbolic metric and the Euler count. -/
theorem triangulated_milnor_wood {κ : ℝ} (hk : 0 < κ) (hc : sectionalBound η hη κ) :
    (∀ u : SectionsOf L, 0 ≤ number L Ω hΩ η u.val ∧
      number L Ω hΩ η u.val ≤ (genus - 1) / κ) ∧
    (∀ u : SmoothSections L, (∀ p, Anti.At K.S.model L.Y.model
      ((suspension L).lift ⟨u.map,u.right⟩).val p) →
      -((genus - 1 : ℝ) / κ) ≤ number L Ω hΩ η u ∧ number L Ω hΩ η u ≤ 0) :=
  sectional_milnor_wood L Ω hΩ η hη hp hd hn hK
    (Curve.tangent_degree_of_genus Ω hΩ A hn hK hg) hk hc

variable [ContractibleSpace L.Y.carrier]
    (g : Suspension.Equivariant K.PiOne (Canonical.cover K) L.Y)

include hp hd hn hη hK A hg in
/-- Remark 3.24 from the Euler count and the curvature of the disk directions. -/
theorem triangulated_toledo {r : ℕ} (hr : 0 < r)
    (h : ∀ y v, DiskDirections (Kahler.rawTensor η hη hd y) r v)
    (hm : MDifferentiable 𝓘(ℂ,K.S.model) 𝓘(ℂ,L.Y.model) g.val ∨
      ∀ p, Anti.At K.S.model L.Y.model g.val p) :
    |toledoInvariant L Ω hΩ η| ≤ r * (2 * (genus : ℝ) - 2) :=
  toledo_polydisk L Ω hΩ η hη hp hd hn hK
    (Curve.tangent_degree_of_genus Ω hΩ A hn hK hg) g hr h hm

end General.Representation
end NonlinearBKNMorphism.ChernLu.Normal
