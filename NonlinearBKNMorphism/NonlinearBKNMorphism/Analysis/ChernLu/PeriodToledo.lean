import NonlinearBKNMorphism.Analysis.ChernLu.PeriodDegree
import NonlinearBKNMorphism.Analysis.ChernLu.CurveModelDegree
import NonlinearBKNMorphism.Analysis.ChernLu.SymmetricToledo

/-!
# Corollary 3.23 and Remark 3.24 with the period genus

The base is a compact complex curve with its given hyperbolic metric.
Its genus is specified by a basis of real periods of loops.
Both signs are computed in the original path quotient.
-/

noncomputable section

open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
namespace NonlinearBKNMorphism.ChernLu.Normal

open Bochner Schwarz NonlinearHodge.PaperGeometry
open scoped InnerProductSpace Manifold Topology ContDiff

namespace Curve

open MeasureTheory

variable {B S : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    [FiniteDimensional ℂ B] [TopologicalSpace S] [ChartedSpace B S]
    [IsManifold 𝓘(ℂ,B) 1 S] [CompactSpace S] [T2Space S]
    [MeasurableSpace B] [BorelSpace B] [MeasurableSpace S] [BorelSpace S]
    [SecondCountableTopology S]
    (Ω : Subfibrations.TwoForm B S) (hΩ : Subfibrations.Hermitian (baseComplex B S) Ω)

attribute [local instance] complexAtlas realAtlas realFinite

theorem degree_from_genus (hn : Module.finrank ℂ B = 1) {g : ℕ} (hg : HasGenus S g)
    (h2 : 2 ≤ g) : tangentDegree Ω hΩ hn = 2 - 2 * (g : ℝ) := by
  obtain ⟨C,J,Ψ,hΨ,e⟩ := tangentDegree_complex_model Ω hΩ hn
  exact e.trans (tangentDegree_of_periods Ψ hΨ hg h2)

/-- Gauss–Bonnet for the prescribed genus and any Hermitian metric. -/
theorem gauss_bonnet_from_genus (hn : Module.finrank ℂ B = 1) {g : ℕ} (hg : HasGenus S g)
    (h2 : 2 ≤ g) :
    (∫ x, gaussian Ω hΩ x ∂wedgeVolume Ω hΩ) = 2 * Real.pi * (2 - 2 * (g : ℝ)) := by
  have h := degree_from_genus Ω hΩ hn hg h2
  rw [tangentDegree_eq,integral_div] at h
  rw [mul_comm]
  exact (div_eq_iff (by positivity : 2 * Real.pi ≠ 0)).mp h

theorem area_from_genus (hn : Module.finrank ℂ B = 1) {g : ℕ} (hg : HasGenus S g)
    (h2 : 2 ≤ g) (hK : ∀ s, gaussian Ω hΩ s = -1) :
    (wedgeVolume Ω hΩ).real Set.univ = 4 * Real.pi * (g - 1) :=
  area_of_degree Ω hΩ hn hK (degree_from_genus Ω hΩ hn hg h2)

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
    {g : ℕ} (hg : HasGenus K.S.carrier g) (h2 : 2 ≤ g)

include hp hd hn hη hK hg h2 in
/-- Corollary 3.23 from the local hyperbolic metric and the genus given by periods. -/
theorem period_milnor_wood {κ : ℝ} (hk : 0 < κ) (hc : sectionalBound η hη κ) :
    (∀ u : SectionsOf L, 0 ≤ number L Ω hΩ η u.val ∧
      number L Ω hΩ η u.val ≤ (g - 1) / κ) ∧
    (∀ u : SmoothSections L, (∀ p, Anti.At K.S.model L.Y.model
      ((suspension L).lift ⟨u.map,u.right⟩).val p) →
      -((g - 1 : ℝ) / κ) ≤ number L Ω hΩ η u ∧ number L Ω hΩ η u ≤ 0) :=
  sectional_milnor_wood L Ω hΩ η hη hp hd hn hK
    (Curve.degree_from_genus Ω hΩ hn hg h2) hk hc

variable [ContractibleSpace L.Y.carrier]
    (φ : Suspension.Equivariant K.PiOne (Canonical.cover K) L.Y)
    {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℂ U] [FiniteDimensional ℂ U]
    {T : KahlerTensor U} {C : SymmetricCurvature T} {r : ℕ}

include hp hK hg h2 hn in
theorem period_toledo (hr : 0 < r) (e : C.CartanFrame r) (hm : HomogeneousModel η hη hd T)
    (hφ : MDifferentiable 𝓘(ℂ,K.S.model) 𝓘(ℂ,L.Y.model) φ.val ∨
      ∀ p, Anti.At K.S.model L.Y.model φ.val p) :
    |toledoInvariant L Ω hΩ η| ≤ r * (2 * (g : ℝ) - 2) :=
  toledo_rank L Ω hΩ η hη hp hd hn hK
    (Curve.degree_from_genus Ω hΩ hn hg h2) φ (by positivity)
    (sectional_of_cartan η hη hd hr e hm) hφ

include hp hK hg h2 hn in
theorem period_character_toledo (hr : 0 < r) (e : C.CartanFrame r) (hm : HomogeneousModel η hη hd T)
    (hφ : MDifferentiable 𝓘(ℂ,K.S.model) 𝓘(ℂ,L.Y.model) φ.val ∨
      ∀ p, Anti.At K.S.model L.Y.model φ.val p)
    {G Z : Type*} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [ChartedSpace Z G]
    [LieGroup 𝓘(ℝ,Z) ∞ G] [FiniteDimensional ℝ Z]
    (H : ToledoCharacter G Z η) (u : SmoothSections L) :
    |characterDegree L Ω hΩ η H u / H.q| ≤ r * (2 * (g : ℝ) - 2) := by
  rw [character_toledo L Ω hΩ η hη hp hd H u hn]
  exact period_toledo L Ω hΩ η hη hp hd hn hK hg h2 φ hr e hm hφ

end General.Representation
end NonlinearBKNMorphism.ChernLu.Normal
