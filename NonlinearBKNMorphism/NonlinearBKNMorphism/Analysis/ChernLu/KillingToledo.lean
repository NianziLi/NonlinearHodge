import NonlinearBKNMorphism.Analysis.ChernLu.WeightedKilling

/-!
# Remark 3.24 with a compact stabilizer and the factor metrics

An invariant metric is given by its positive weights on the simple
factors. The Killing form, stabilizer, rank and central element of
the Toledo character are all taken in the actual Lie algebra of G.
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
    {ι : Type*} [Fintype ι] (W : KillingWeights G E ι)
    (hm : W.Induces P hη)

local instance : FiniteDimensional ℝ Y.model := Module.Finite.trans (R := ℝ) ℂ Y.model

/-- The real Toledo character is the pairing with the central element
giving the complex structure on the quotient. -/
theorem killing_character :
    let M := W.metric P hη hd hG hk hm
    ∃! Z : E, (P.character hG hη.1 hd).χ = W.form Z ∧
      D E Y.model P.π 1 Z = 0 ∧
      (∀ a, D E Y.model P.π 1 a = 0 → commutator G Z a = 0) ∧
      ∀ v, commutator G Z (M.lift v) = M.lift (Complex.I • v) :=
  P.toledo_character hη hd hG (W.metric P hη hd hG hk hm)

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
    {ι : Type*} [Fintype ι] (W : KillingWeights G E ι)
    (hm : W.Induces P hη)
    (hs : P.Normalized hη hd (P.cartan hη hd hG (W.metric P hη hd hG hk hm)))

include hn hK hg h2 hs in
theorem milnor_wood_of_killing
    (hφ : MDifferentiable 𝓘(ℂ,K.S.model) 𝓘(ℂ,Y.model) φ.val ∨
      ∀ p, Anti.At K.S.model Y.model φ.val p) :
    (∀ u : SmoothSections (P.representation ho ρ),
      characterDegree (P.representation ho ρ) Ω hΩ η (P.character hG hη.1 hd) u =
        toledoInvariant (P.representation ho ρ) Ω hΩ η) ∧
    |toledoInvariant (P.representation ho ρ) Ω hΩ η| ≤
      (W.metric P hη hd hG hk hm).rank * (2 * (g : ℝ) - 2) :=
  P.milnor_wood_of_invariant_metric η hη hd ho ρ Ω hΩ hn hK hg h2 φ hG
    (W.metric P hη hd hG hk hm) hs hφ

end HomogeneousOrbit
end NonlinearBKNMorphism.ChernLu.Normal
