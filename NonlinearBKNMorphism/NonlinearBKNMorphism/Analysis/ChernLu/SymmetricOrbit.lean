import NonlinearBKNMorphism.Analysis.ChernLu.IsometricCurvature
import NonlinearBKNMorphism.Analysis.ChernLu.SemisimpleToledo

/-!
# The Milnor–Wood bound from the curvature tensor at one point

The quotient map supplies translations and a representation of G
on the target as a complex manifold. The symmetric-space hypotheses
are imposed on the actual curvature tensor at the identity coset.
We use the orbit isometries to propagate the resulting bound.
-/

noncomputable section
namespace NonlinearBKNMorphism.ChernLu.Normal

open Filter Bochner Schwarz Coupling.Global NonlinearHodge.PaperGeometry
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open scoped Manifold ContDiff Topology InnerProductSpace

universe u

namespace HomogeneousOrbit

variable {G E : Type*} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E G]
    {Y : ComplexManifold.{u}} {η : Subfibrations.TwoForm Y.model Y.carrier}
    (P : HomogeneousOrbit G E η)

theorem onto : Function.Surjective P.π := by
  intro y
  obtain ⟨σ,_,h⟩ := P.localLift y
  exact ⟨σ y,h.self_of_nhds⟩

def translate (g : G) := (P.invariant g).choose

theorem translate_project (g h : G) : P.translate g (P.π h) = P.π (g*h) :=
  ((P.invariant g).choose_spec.2.1 h).symm

theorem translate_one (y : Y.carrier) : P.translate 1 y = y := by
  obtain ⟨h,rfl⟩ := P.onto y
  rw [P.translate_project,one_mul]

theorem translate_mul (g h : G) (y : Y.carrier) :
    P.translate (g*h) y = P.translate g (P.translate h y) := by
  obtain ⟨a,rfl⟩ := P.onto y
  rw [P.translate_project,P.translate_project,P.translate_project,mul_assoc]

/-- Holomorphicity of the natural left action on the quotient. -/
def Holomorphic : Prop :=
  ∀ g : G, MDifferentiable 𝓘(ℂ,Y.model) 𝓘(ℂ,Y.model) (P.translate g)

variable (ho : P.Holomorphic) (hη : Subfibrations.Hermitian (baseComplex Y.model Y.carrier) η)
    (hd : Subfibrations.ClosedTwo η)

def automorphisms (ho : P.Holomorphic) : G →* CategoryTheory.Aut Y where
  toFun g := ComplexManifold.automorphismOfInverse
    (show ComplexManifold.HolomorphicMap Y Y from ⟨P.translate g,ho g⟩)
    (show ComplexManifold.HolomorphicMap Y Y from ⟨P.translate g⁻¹,ho g⁻¹⟩)
    (fun y => by
      change P.translate g⁻¹ (P.translate g y) = y
      rw [← P.translate_mul,inv_mul_cancel,P.translate_one])
    (fun y => by
      change P.translate g (P.translate g⁻¹ y) = y
      rw [← P.translate_mul,mul_inv_cancel,P.translate_one])
  map_one' := by
    apply CategoryTheory.Aut.ext
    apply CategoryTheory.Iso.ext
    exact ComplexManifold.HolomorphicMap.ext P.translate_one
  map_mul' g h := by
    apply CategoryTheory.Aut.ext
    apply CategoryTheory.Iso.ext
    exact ComplexManifold.HolomorphicMap.ext (P.translate_mul g h)

abbrev representation (ho : P.Holomorphic) {K : General.PointedBase.{u}} (ρ : K.PiOne →* G) :
    General.Representation K :=
  ⟨Y,(P.automorphisms ho).comp ρ⟩

include ho hη in
theorem translation_norm (g : G) (t : Y.carrier) (v : Y.model) :
    ‖unitary η hη (P.translate g t)
      (mfderiv 𝓘(ℂ,Y.model) 𝓘(ℂ,Y.model) (P.translate g) t v)‖ = ‖unitary η hη t v‖ :=
  Isometry.norm_preserved η hη (P.translate g) (P.invariant g).choose_spec.1
    (ho g) (P.invariant g).choose_spec.2.2 t v

include hη in
theorem preserves {K : General.PointedBase.{u}} (ρ : K.PiOne →* G) :
    General.Representation.Preserves (P.representation ho ρ) η := by
  intro γ y v
  have h := congrArg (fun t : ℝ => t^2) (P.translation_norm ho hη (ρ γ) y v)
  let F : Y.model →L[ℂ] Y.model := mfderiv 𝓘(ℂ,Y.model) 𝓘(ℂ,Y.model) (P.translate (ρ γ)) y
  change ‖unitary η hη (P.translate (ρ γ) y) (F v)‖ ^ 2 = ‖unitary η hη y v‖ ^ 2 at h
  rw [unitary_norm,unitary_norm] at h
  exact h

variable {C : SymmetricCurvature (Kahler.rawTensor η hη hd (P.π 1))}

include ho in
theorem sectional (hs : C.Standard) {r : ℝ} (hr : 0 < r) (hr' : C.rank ≤ r) :
    sectionalBound η hη (1 / (2 * r)) := by
  intro y v
  obtain ⟨g,hg⟩ := P.onto y
  obtain ⟨w,hw,hk⟩ := Isometry.curvature η hη (P.translate g⁻¹) (ho _) y
    (P.translation_norm ho hη _) hd v
  have h : P.translate g⁻¹ y = P.π 1 := by
    rw [← hg,P.translate_project,inv_mul_cancel]
  rw [h] at hk
  let T := Kahler.rawTensor η hη hd (P.π 1)
  have hn : 0 ≤ T.K w w := by
    have h₀ : 0 ≤ C.H w := hs.nonpositive _ _
    rw [C.H_eq] at h₀
    unfold T
    linarith
  have he : ‖v‖ ^ 4 ≤ 2 * r * (Kahler.rawTensor η hη hd y).K v v := by
    rw [← hw]
    exact (hs.estimate w).trans (mul_le_mul (by gcongr) hk hn (by positivity))
  rw [curvature_identity η hη hd,one_div,← div_eq_inv_mul,div_le_iff₀ (by positivity)]
  linarith

end HomogeneousOrbit

namespace HomogeneousOrbit

open General General.Representation
open scoped General.Representation
attribute [local instance] General.Representation.quotientUnderlying

abbrev Equivariant {K : PointedBase.{u}} (L : General.Representation K) :=
  Suspension.Equivariant K.PiOne (General.Canonical.cover K) L.Y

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
    {C : SymmetricCurvature (Kahler.rawTensor η hη hd (P.π 1))}

omit [LieGroup 𝓘(ℝ,E) ∞ G] [FiniteDimensional ℝ E] in
include hn hK hg h2 in
theorem rank_bound (hs : C.Standard)
    (hφ : MDifferentiable 𝓘(ℂ,K.S.model) 𝓘(ℂ,Y.model) φ.val ∨
      ∀ p, Anti.At K.S.model Y.model φ.val p) :
    |toledoInvariant (P.representation ho ρ) Ω hΩ η| ≤ C.rank * (2 * (g : ℝ) - 2) := by
  let c := 2 * (g : ℝ) - 2
  have ht : Tendsto (fun r : ℝ => r * c) (𝓝[>] (C.rank : ℝ)) (𝓝 (C.rank * c)) :=
    (continuousAt_id.mul continuousAt_const).continuousWithinAt
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hr' : (C.rank : ℝ) < r := hr
  have hr₀ := lt_of_le_of_lt (Nat.cast_nonneg C.rank) hr'
  exact toledo_rank (P.representation ho ρ) Ω hΩ η hη (P.preserves ho hη ρ) hd hn hK
    (Curve.degree_from_genus Ω hΩ hn hg h2) φ hr₀ (P.sectional ho hη hd hs hr₀ hr'.le) hφ

include hn hK hg h2 in
theorem milnor_wood (hG : Semisimple.GroupSemisimple G E) (hs : C.Standard)
    (hφ : MDifferentiable 𝓘(ℂ,K.S.model) 𝓘(ℂ,Y.model) φ.val ∨
      ∀ p, Anti.At K.S.model Y.model φ.val p)
    (u : SmoothSections (P.representation ho ρ)) :
    characterDegree (P.representation ho ρ) Ω hΩ η (P.character hG hη.1 hd) u =
      toledoInvariant (P.representation ho ρ) Ω hΩ η ∧
    |toledoInvariant (P.representation ho ρ) Ω hΩ η| ≤ C.rank * (2 * (g : ℝ) - 2) :=
  ⟨semisimple_character (P.representation ho ρ) Ω hΩ η hη (P.preserves ho hη ρ) hd hn P hG u,
    P.rank_bound η hη hd ho ρ Ω hΩ hn hK hg h2 φ hs hφ⟩

end HomogeneousOrbit
end NonlinearBKNMorphism.ChernLu.Normal
