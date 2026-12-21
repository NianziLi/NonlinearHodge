import NonlinearBKNMorphism.Analysis.ChernLu.FactorCurvature

/-!
# Remark 3.24 for a Hermitian symmetric space of noncompact type

Use the given irreducible tangent factors and their normalized invariant
Kähler metric. The proof supplies the weights, real Toledo functional
and rank estimate from the homogeneous geometry. The rank uses the
Killing complement of the actual stabilizer in the Lie algebra of G.
-/

noncomputable section
namespace NonlinearBKNMorphism.ChernLu.Normal.HomogeneousOrbit

open Filter Bochner Schwarz Coupling.Global Coupling.Associated NonlinearHodge.PaperGeometry
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open scoped Manifold ContDiff Topology InnerProductSpace

universe u

variable {G E : Type*} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E G]
    [LieGroup 𝓘(ℝ,E) ∞ G] [FiniteDimensional ℝ E]
    {Y : ComplexManifold.{u}} {η : Subfibrations.TwoForm Y.model Y.carrier}
    (P : HomogeneousOrbit G E η)
    (hη : Subfibrations.Hermitian (baseComplex Y.model Y.carrier) η)
    (hd : Subfibrations.ClosedTwo η) (hG : Semisimple.GroupSemisimple G E)
    (hk : IsCompact (P.isotropy : Set G))
    {ι : Type*} [DecidableEq ι] [Fintype ι] (L : P.TangentFactors ι)
    (hs : P.NoncompactType) (ho : P.Holomorphic)

local instance : FiniteDimensional ℝ Y.model := Module.Finite.trans (R := ℝ) ℂ Y.model

include L hs ho hk in
theorem factor_character :
    ∃ W : KillingWeights G E ι, W.Induces P hη ∧
      ∃! Z : E, (P.character hG hη.1 hd).χ = W.form Z ∧
        D E Y.model P.π 1 Z = 0 ∧
        (∀ a, D E Y.model P.π 1 a = 0 → commutator G Z a = 0) ∧
        ∀ a ∈ P.complement, P.projection hη (commutator G Z a) =
          Complex.I • P.projection hη a := by
  obtain ⟨W,hm⟩ := P.exists_weights hη hd hG hk ho L.factors hs
  obtain ⟨Z,⟨hZ,hv,hc,hi⟩,_⟩ := P.killing_character hη hd hG hk W hm
  let M := W.metric P hη hd hG hk hm
  refine ⟨W,hm,Z,⟨hZ,hv,hc,?_⟩,?_⟩
  · intro a ha
    have he := hi (P.projection hη a)
    rw [P.lift_of_complement hη hd hG hk W hm ha] at he
    rw [he]
    exact M.right (P.projection_surjective hη) _
  · exact fun z hz => M.injective (hz.1.symm.trans hZ)

include hd hG hk hs ho in
theorem factor_pinching (hn : L.Normalized hη)
    {r : ℝ} (hr : 0 < r) (h : P.rank ≤ r) : sectionalBound η hη (1 / (2 * r)) := by
  obtain ⟨W,hm⟩ := P.exists_weights hη hd hG hk ho L.factors hs
  apply P.pinching ho hη hd _ hG (L.normalized hη hd hG hk W hm hn) hr
  rw [P.cartan_rank,P.metric_rank]
  exact h

end NonlinearBKNMorphism.ChernLu.Normal.HomogeneousOrbit

namespace NonlinearBKNMorphism.ChernLu.Normal

open Bochner Schwarz NonlinearHodge.PaperGeometry
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open scoped Manifold ContDiff Topology InnerProductSpace

universe u

namespace HomogeneousOrbit

open General General.Representation
open scoped General.Representation
attribute [local instance] General.Representation.quotientUnderlying

variable {K : PointedBase.{u}} [CompactSpace K.S.carrier]
    [MeasurableSpace K.S.model] [BorelSpace K.S.model]
    [MeasurableSpace K.S.carrier] [BorelSpace K.S.carrier]
    {G E : Type*} [Group G] [TopologicalSpace G]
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
    {ι : Type*} [DecidableEq ι] [Fintype ι] (L : P.TangentFactors ι)
    (hs : P.NoncompactType) (hnorm : L.Normalized hη)

include hn hK hg h2 hk hs hnorm in
/-- The character number is independent of the smooth section, and
the equivariant map of either complex orientation gives the rank bound. -/
theorem factor_milnor_wood
    (hφ : MDifferentiable 𝓘(ℂ,K.S.model) 𝓘(ℂ,Y.model) φ.val ∨
      ∀ p, Anti.At K.S.model Y.model φ.val p) :
    (∀ u : SmoothSections (P.representation ho ρ),
      characterDegree (P.representation ho ρ) Ω hΩ η (P.character hG hη.1 hd) u =
        toledoInvariant (P.representation ho ρ) Ω hΩ η) ∧
    |toledoInvariant (P.representation ho ρ) Ω hΩ η| ≤ P.rank * (2 * (g : ℝ) - 2) := by
  obtain ⟨W,hm⟩ := P.exists_weights hη hd hG hk ho L.factors hs
  have h := P.milnor_wood_of_killing η hη hd ho ρ Ω hΩ hn hK hg h2 φ hG hk W hm
    (L.normalized hη hd hG hk W hm hnorm) hφ
  rw [P.metric_rank] at h
  exact h

end HomogeneousOrbit
end NonlinearBKNMorphism.ChernLu.Normal
