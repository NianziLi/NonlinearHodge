import NonlinearBKNMorphism.Analysis.ChernLu.CartanCurvature
import NonlinearBKNMorphism.Analysis.ChernLu.CartanRank

/-!
# Milnor–Wood for a semisimple Hermitian symmetric quotient

Only the metric normalization on the irreducible factors is imposed.
The rank is computed in the real Cartan complement by the actual
Lie bracket. The representation into G acts on G/K by translations.
-/

noncomputable section
namespace NonlinearBKNMorphism.ChernLu.Normal

open Filter Bochner Schwarz Coupling.Global NonlinearHodge.PaperGeometry
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open scoped Manifold ContDiff Topology InnerProductSpace

attribute [local instance high] InnerProductSpace.complexToReal

universe u

namespace HomogeneousOrbit

variable {G E : Type*} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E G]
    [LieGroup 𝓘(ℝ,E) ∞ G] [FiniteDimensional ℝ E]
    {Y : ComplexManifold.{u}} {η : Subfibrations.TwoForm Y.model Y.carrier}
    (P : HomogeneousOrbit G E η) (ho : P.Holomorphic)
    (hη : Subfibrations.Hermitian (baseComplex Y.model Y.carrier) η)
    (hd : Subfibrations.ClosedTwo η)
    (A : CartanPair G (P.projection hη)) (hG : Semisimple.GroupSemisimple G E)

local instance : FiniteDimensional ℝ Y.model := Module.Finite.trans (R := ℝ) ℂ Y.model

/-- The minimum of the actual holomorphic sectional curvature on
the unit sphere of each irreducible factor is −1. -/
def Normalized : Prop :=
  ∀ S, (A.curvature (P.projection_closed hη hd)).RealIrreducible S →
    IsLeast {r : ℝ | ∃ x ∈ S, ‖x‖ = 1 ∧
      r = -FiberFrame.curvature η hη (canonicalFiber η hη) (P.π 1) x x} (-1)

include ho hG in
theorem standard (hn : P.Normalized hη hd A) :
    (A.curvature (P.projection_closed hη hd)).Standard := by
  let C := A.curvature (P.projection_closed hη hd)
  have hc (x : Model Y.model) : C.H x =
      FiberFrame.curvature η hη (canonicalFiber η hη) (P.π 1) x x := by
    rw [C.H_eq,curvature_identity η hη hd]
    exact (P.cartan_curvature ho hη hd A x).symm
  apply C.standard_of_irreducible (A.nonpositive (P.projection_closed hη hd))
  · intro S hS
    exact A.invariant_complex (P.projection_closed hη hd) (P.functional hG hη.1 hd)
      (fun a b => (P.on_bracket hG hη.1 hd a b).trans (P.projection_form hη a b).symm) hS.2.1
  · intro S hs
    obtain ⟨⟨x,hx,hu,he⟩,hl⟩ := hn S hs
    constructor
    · refine ⟨x,hx,hu,?_⟩
      rw [hc]
      linarith
    · intro v hv hu
      rw [hc]
      exact neg_le_neg_iff.mp (hl ⟨v,hv,hu,rfl⟩)

include ho hG in
theorem pinching (hn : P.Normalized hη hd A)
    {r : ℝ} (hr : 0 < r) (hr' : A.rank ≤ r) : sectionalBound η hη (1 / (2 * r)) := by
  let C := A.curvature (P.projection_closed hη hd)
  have hs := P.standard ho hη hd A hG hn
  intro y v
  obtain ⟨g,hg⟩ := P.onto y
  obtain ⟨w,hw,hk⟩ := Isometry.curvature η hη (P.translate g⁻¹) (ho _) y
    (P.translation_norm ho hη _) hd v
  have h : P.translate g⁻¹ y = P.π 1 := by
    rw [← hg,P.translate_project,inv_mul_cancel]
  rw [h] at hk
  have he := hs.estimate w
  rw [A.rank_eq,mul_comm (2 : ℝ),mul_assoc,← P.cartan_curvature ho hη hd A] at he
  have h₀ : 0 ≤ C.H w := hs.nonpositive _ _
  rw [C.H_eq,← P.cartan_curvature ho hη hd A] at h₀
  have hh : ‖v‖ ^ 4 ≤ 2 * r * (Kahler.rawTensor η hη hd y).K v v := by
    rw [← hw,mul_comm (2 : ℝ),mul_assoc]
    exact he.trans (mul_le_mul hr' (mul_le_mul_of_nonneg_left hk (by norm_num)) h₀ hr.le)
  rw [curvature_identity η hη hd,one_div,← div_eq_inv_mul,div_le_iff₀ (by positivity)]
  linarith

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
    (A : CartanPair G (P.projection hη))
    (hG : Semisimple.GroupSemisimple G E) (hs : P.Normalized hη hd A)

include hn hK hg h2 hG hs in
theorem cartan_bound
    (hφ : MDifferentiable 𝓘(ℂ,K.S.model) 𝓘(ℂ,Y.model) φ.val ∨
      ∀ p, Anti.At K.S.model Y.model φ.val p) :
    |toledoInvariant (P.representation ho ρ) Ω hΩ η| ≤ A.rank * (2 * (g : ℝ) - 2) := by
  let c := 2 * (g : ℝ) - 2
  have ht : Tendsto (fun r : ℝ => r * c) (𝓝[>] (A.rank : ℝ)) (𝓝 (A.rank * c)) :=
    (continuousAt_id.mul continuousAt_const).continuousWithinAt
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hr' : (A.rank : ℝ) < r := hr
  have hr₀ := lt_of_le_of_lt (Nat.cast_nonneg A.rank) hr'
  exact toledo_rank (P.representation ho ρ) Ω hΩ η hη (P.preserves ho hη ρ) hd hn hK
    (Curve.degree_from_genus Ω hΩ hn hg h2) φ hr₀ (P.pinching ho hη hd A hG hs hr₀ hr'.le) hφ

include hn hK hg h2 hG hs in
theorem cartan_milnor_wood
    (hφ : MDifferentiable 𝓘(ℂ,K.S.model) 𝓘(ℂ,Y.model) φ.val ∨
      ∀ p, Anti.At K.S.model Y.model φ.val p)
    (u : SmoothSections (P.representation ho ρ)) :
    characterDegree (P.representation ho ρ) Ω hΩ η (P.character hG hη.1 hd) u =
      toledoInvariant (P.representation ho ρ) Ω hΩ η ∧
    |toledoInvariant (P.representation ho ρ) Ω hΩ η| ≤ A.rank * (2 * (g : ℝ) - 2) :=
  ⟨semisimple_character (P.representation ho ρ) Ω hΩ η hη (P.preserves ho hη ρ) hd hn P hG u,
    P.cartan_bound η hη hd ho ρ Ω hΩ hn hK hg h2 φ A hG hs hφ⟩

end HomogeneousOrbit
end NonlinearBKNMorphism.ChernLu.Normal
