import NonlinearBKNMorphism.Analysis.ChernLu.OrbitMetric
import NonlinearBKNMorphism.Analysis.ChernLu.CartanCenter
import NonlinearBKNMorphism.Analysis.ChernLu.CartanToledo

/-!
# The Toledo character and the Milnor–Wood bound for G/K

Use an invariant symmetric form, with the given metric on G/K,
negative on the stabilizer. The Cartan complement and its bracket
relations follow from these data. Rank is measured directly in the
Lie algebra of G. All curvature normalizations refer to the metric
on the quotient, and all integrals use the original curve.
-/

noncomputable section
namespace NonlinearBKNMorphism.ChernLu.Normal

open Filter Bochner Schwarz Coupling.Global Coupling.Associated NonlinearHodge.PaperGeometry
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open scoped Manifold ContDiff Topology InnerProductSpace

attribute [local instance high] InnerProductSpace.complexToReal

universe u

namespace OrbitMetric

private theorem finrank_retract {U W : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ U]
    [FiniteDimensional ℝ W] (S : Submodule ℝ U) (j : U →L[ℝ] W) (q : W →L[ℝ] U)
    (h : ∀ x ∈ S, q (j x) = x) :
    Module.finrank ℝ (S.map j.toLinearMap) = Module.finrank ℝ S := by
  have he : S ≤ (S.map j.toLinearMap).map q.toLinearMap :=
    fun x hx => ⟨j x,⟨x,hx,rfl⟩,h x hx⟩
  exact le_antisymm (Submodule.finrank_map_le _ _)
    ((Submodule.finrank_mono he).trans (Submodule.finrank_map_le _ _))

variable {G E V : Type*} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E G]
    [LieGroup 𝓘(ℝ,E) ∞ G] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    {p : E →L[ℝ] V} (M : OrbitMetric G p)

/-- The rank of the symmetric pair. -/
def rank : ℕ := sSup {n : ℕ | ∃ S : Submodule ℝ E,
    (∀ a ∈ S, ∀ b, p b = 0 → M.B a b = 0) ∧
    (∀ a ∈ S, ∀ b ∈ S, commutator G a b = 0) ∧
    Module.finrank ℝ S = n}

omit [LieGroup 𝓘(ℝ,E) ∞ G] in
theorem lift_projection (a : E) (ha : ∀ b, p b = 0 → M.B a b = 0) :
    M.lift (p a) = a := by
  apply M.injective
  ext b
  rw [M.metric,M.induced a ha]

theorem rank_eq [FiniteDimensional ℂ V] (hs : Function.Surjective p)
    (χ : E →L[ℝ] ℝ) (hχ : ∀ a b, χ (commutator G a b) = ⟪Complex.I • p a,p b⟫_ℝ) :
    (M.pair hs χ hχ).rank = M.rank := by
  unfold CartanPair.rank rank
  apply congrArg sSup
  ext n
  constructor
  · rintro ⟨S,hS,hn⟩
    refine ⟨S.map M.lift.toLinearMap,?_,?_,
      (finrank_retract S M.lift p (fun x _ => M.right hs x)).trans hn⟩
    · rintro _ ⟨x,_,rfl⟩ b hb
      change M.B (M.lift x) b = 0
      rw [M.metric,hb,inner_zero_right]
    · rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
      exact hS x hx y hy
  · rintro ⟨S,hS,hc,hn⟩
    refine ⟨S.map p.toLinearMap,?_,
      (finrank_retract S p M.lift (fun x hx => M.lift_projection x (hS x hx))).trans hn⟩
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    change commutator G (M.lift (p x)) (M.lift (p y)) = 0
    rw [M.lift_projection x (hS x hx),M.lift_projection y (hS y hy)]
    exact hc x hx y hy

end OrbitMetric

namespace HomogeneousOrbit

variable {G E : Type*} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E G]
    [LieGroup 𝓘(ℝ,E) ∞ G] [FiniteDimensional ℝ E]
    {Y : ComplexManifold.{u}} {η : Subfibrations.TwoForm Y.model Y.carrier}
    (P : HomogeneousOrbit G E η)
    (hη : Subfibrations.Hermitian (baseComplex Y.model Y.carrier) η)
    (hd : Subfibrations.ClosedTwo η) (hG : Semisimple.GroupSemisimple G E)
    (M : OrbitMetric G (P.projection hη))

local instance : FiniteDimensional ℝ Y.model := Module.Finite.trans (R := ℝ) ℂ Y.model

def cartan : CartanPair G (P.projection hη) :=
  M.pair (P.projection_surjective hη) (P.functional hG hη.1 hd)
    (fun a b => (P.on_bracket hG hη.1 hd a b).trans (P.projection_form hη a b).symm)

theorem cartan_rank : (P.cartan hη hd hG M).rank = M.rank :=
  M.rank_eq (P.projection_surjective hη) (P.functional hG hη.1 hd)
    (fun a b => (P.on_bracket hG hη.1 hd a b).trans (P.projection_form hη a b).symm)

theorem toledo_character :
    ∃! Z : E, (P.character hG hη.1 hd).χ = M.B Z ∧
      D E Y.model P.π 1 Z = 0 ∧
      (∀ a, D E Y.model P.π 1 a = 0 → commutator G Z a = 0) ∧
      ∀ v, commutator G Z (M.lift v) = M.lift (Complex.I • v) :=
  P.character_formula hη hd (P.cartan hη hd hG M) hG

end HomogeneousOrbit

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
    (hG : Semisimple.GroupSemisimple G E) (M : OrbitMetric G (P.projection hη))
    (hs : P.Normalized hη hd (P.cartan hη hd hG M))

include hn hK hg h2 hs in
/-- The character of the stabilizer and the rank estimate of Remark 3.24. -/
theorem milnor_wood_of_invariant_metric
    (hφ : MDifferentiable 𝓘(ℂ,K.S.model) 𝓘(ℂ,Y.model) φ.val ∨
      ∀ p, Anti.At K.S.model Y.model φ.val p) :
    (∀ u : SmoothSections (P.representation ho ρ),
      characterDegree (P.representation ho ρ) Ω hΩ η (P.character hG hη.1 hd) u =
        toledoInvariant (P.representation ho ρ) Ω hΩ η) ∧
    |toledoInvariant (P.representation ho ρ) Ω hΩ η| ≤ M.rank * (2 * (g : ℝ) - 2) := by
  refine ⟨fun u => semisimple_character (P.representation ho ρ) Ω hΩ η hη
    (P.preserves ho hη ρ) hd hn P hG u,?_⟩
  rw [← P.cartan_rank hη hd hG M]
  exact P.cartan_bound η hη hd ho ρ Ω hΩ hn hK hg h2 φ (P.cartan hη hd hG M) hG hs hφ

end HomogeneousOrbit
end NonlinearBKNMorphism.ChernLu.Normal
