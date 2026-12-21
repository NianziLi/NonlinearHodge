import NonlinearBKNMorphism.Analysis.ChernLu.SymmetricIdeals

/-!
# Canonical formulation of Remark 3.24

For a connected semisimple Lie group, the compact isotropy and the
symmetric-pair relation give the tangent decomposition. Normalization
is stated directly on the simple ideals. The rank, the character,
and the Milnor–Wood bound require no chosen factors or weights.
-/

noncomputable section
namespace NonlinearBKNMorphism.ChernLu.Normal.HomogeneousOrbit

open Filter Bochner Schwarz Coupling.Global Coupling.Associated NonlinearHodge.PaperGeometry
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open scoped Manifold ContDiff Topology InnerProductSpace

universe u v

variable {G : Type*} {E : Type v} [Group G] [TopologicalSpace G] [ConnectedSpace G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E G]
    [LieGroup 𝓘(ℝ,E) ∞ G] [FiniteDimensional ℝ E]
    {Y : ComplexManifold.{u}} {η : Subfibrations.TwoForm Y.model Y.carrier}
    (P : HomogeneousOrbit G E η)
    (hη : Subfibrations.Hermitian (baseComplex Y.model Y.carrier) η)
    (hd : Subfibrations.ClosedTwo η) (hG : Semisimple.GroupSemisimple G E)
    (hk : IsCompact (P.isotropy : Set G))
    (hs : P.NoncompactType) (hc : P.Symmetric) (ho : P.Holomorphic)

local instance : FiniteDimensional ℝ Y.model := Module.Finite.trans (R := ℝ) ℂ Y.model

/-- Factorwise normalization, specified on the intrinsic simple ideals. -/
def NormalizedSimple : Prop :=
  ∀ S : Submodule ℝ E, Semisimple.SimpleIdeal G S →
    IsLeast {r : ℝ | ∃ x ∈ (S ⊓ P.complement).map (P.projection hη).toLinearMap,
      ‖x‖ = 1 ∧ r = -FiberFrame.curvature η hη (canonicalFiber η hη) (P.π 1) x x} (-1)

include hG hk hs hc in
theorem canonical_factors (hn : P.NormalizedSimple hη) :
    ∃ (ι : Type v) (_ : DecidableEq ι) (_ : Fintype ι) (L : P.TangentFactors ι),
      (∀ i, Semisimple.SimpleIdeal G (L.space i)) ∧ L.Normalized hη := by
  obtain ⟨ι,hι,hF,L,hL⟩ := P.tangent_factors hη hG hk hs hc
  exact ⟨ι,hι,hF,L,hL,fun i => hn _ (hL i)⟩

include hs hc ho hk in
theorem canonical_character :
    ∃ (ι : Type v) (_ : Fintype ι) (W : KillingWeights G E ι), W.Induces P hη ∧
      ∃! Z : E, (P.character hG hη.1 hd).χ = W.form Z ∧
        D E Y.model P.π 1 Z = 0 ∧
        (∀ a, D E Y.model P.π 1 a = 0 → commutator G Z a = 0) ∧
        ∀ a ∈ P.complement, P.projection hη (commutator G Z a) =
          Complex.I • P.projection hη a := by
  obtain ⟨ι,hι,hF,L,_⟩ := P.tangent_factors hη hG hk hs hc
  exact ⟨ι,hF,P.factor_character hη hd hG hk L hs ho⟩

include hd hG hk hs hc ho in
theorem canonical_pinching (hn : P.NormalizedSimple hη)
    {r : ℝ} (hr : 0 < r) (h : P.rank ≤ r) : sectionalBound η hη (1 / (2 * r)) := by
  obtain ⟨ι,hι,hF,L,_,hL⟩ := P.canonical_factors hη hG hk hs hc hn
  exact P.factor_pinching hη hd hG hk L hs ho hL hr h

end NonlinearBKNMorphism.ChernLu.Normal.HomogeneousOrbit

namespace NonlinearBKNMorphism.ChernLu.Normal

open Bochner Schwarz NonlinearHodge.PaperGeometry
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open scoped Manifold ContDiff Topology InnerProductSpace

universe u v

namespace HomogeneousOrbit

open General General.Representation
open scoped General.Representation
attribute [local instance] General.Representation.quotientUnderlying

variable {K : PointedBase.{u}} [CompactSpace K.S.carrier]
    [MeasurableSpace K.S.model] [BorelSpace K.S.model]
    [MeasurableSpace K.S.carrier] [BorelSpace K.S.carrier]
    {G : Type*} {E : Type v} [Group G] [TopologicalSpace G] [ConnectedSpace G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E G]
    [LieGroup 𝓘(ℝ,E) ∞ G] [FiniteDimensional ℝ E]
    {Y : ComplexManifold.{u}} [ContractibleSpace Y.carrier]
    (η : Subfibrations.TwoForm Y.model Y.carrier)
    (hη : Subfibrations.Hermitian (baseComplex Y.model Y.carrier) η)
    (hd : Subfibrations.ClosedTwo η)
    (P : HomogeneousOrbit G E η) (ho : P.Holomorphic) (ρ : K.PiOne →* G)

local instance : FiniteDimensional ℝ K.S.model := Module.Finite.trans (R := ℝ) ℂ K.S.model
local instance : FiniteDimensional ℝ Y.model := Module.Finite.trans (R := ℝ) ℂ Y.model

variable (Ω : Subfibrations.TwoForm K.S.model K.S.carrier)
    (hΩ : Subfibrations.Hermitian (baseComplex K.S.model K.S.carrier) Ω)
    (hn : Module.finrank ℂ K.S.model = 1)
    (hK : ∀ s, gaussian Ω hΩ s = -1)
    {g : ℕ} (hg : HasGenus K.S.carrier g) (h2 : 2 ≤ g)
    (φ : Equivariant (P.representation (K := K) ho ρ))
    (hG : Semisimple.GroupSemisimple G E) (hk : IsCompact (P.isotropy : Set G))
    (hs : P.NoncompactType) (hc : P.Symmetric) (hnorm : P.NormalizedSimple hη)

include hn hK hg h2 hk hs hc hnorm in
/-- The character number is independent of the smooth section, and
the equivariant map of either complex orientation gives the rank bound. -/
theorem canonical_milnor_wood
    (hφ : MDifferentiable 𝓘(ℂ,K.S.model) 𝓘(ℂ,Y.model) φ.val ∨
      ∀ p, Anti.At K.S.model Y.model φ.val p) :
    (∀ u : SmoothSections (P.representation ho ρ),
      characterDegree (P.representation ho ρ) Ω hΩ η (P.character hG hη.1 hd) u =
        toledoInvariant (P.representation ho ρ) Ω hΩ η) ∧
    |toledoInvariant (P.representation ho ρ) Ω hΩ η| ≤ P.rank * (2 * (g : ℝ) - 2) := by
  obtain ⟨ι,hι,hF,L,_,hL⟩ := P.canonical_factors hη hG hk hs hc hnorm
  exact P.factor_milnor_wood η hη hd ho ρ Ω hΩ hn hK hg h2 φ hG hk L hs hL hφ

end HomogeneousOrbit
end NonlinearBKNMorphism.ChernLu.Normal
