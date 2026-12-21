import NonlinearBKNMorphism.Geometry.Correspondence.CompactCoefficients
import NonlinearBKNMorphism.Geometry.Correspondence.CompactCoordinates
import NonlinearBKNMorphism.Geometry.Correspondence.MatrixAmbient

/-!
# Polynomial extensions from the compact real form

Use the topology induced by the matrix and inverse matrix coordinates of
the chosen affine presentation. Multiplication is continuous by the
ambient bilinear formula and inversion interchanges the two blocks.

Compactness of the coordinate image suffices for the restriction of a
matrix coefficient to agree with a single polynomial on the subgroup.
Equality on the ambient group is a separate continuation problem.
-/

noncomputable section
open Set ComplexFiberBundle.Geometry.FlatBundles.AffineCoordinates
open NonlinearBKNMorphism.CompactCoefficients

namespace NzLean.NonlinearHarmonicMetrics.Definition520.ReductiveGroup

variable (G : ReductiveGroup) (K : Subgroup G.Points)

/-- The topology on the subgroup inherited from the affine presentation. -/
@[instance_reducible]
def subgroupTopology : TopologicalSpace K :=
  TopologicalSpace.induced (G.coord ∘ K.subtype) inferInstance

theorem subgroup_isInducing : letI := G.subgroupTopology K
    Topology.IsInducing (G.coord ∘ K.subtype) := by
  let _ := G.subgroupTopology K
  exact ⟨rfl⟩

theorem subgroup_coord_continuous : letI := G.subgroupTopology K
    Continuous (G.coord ∘ K.subtype) := by
  let _ := G.subgroupTopology K
  exact (G.subgroup_isInducing K).continuous

theorem subgroup_topologicalGroup : letI := G.subgroupTopology K
    IsTopologicalGroup K := by
  let _ := G.subgroupTopology K
  have h := G.subgroup_isInducing K
  refine { continuous_mul := h.continuous_iff.mpr ?_, continuous_inv := h.continuous_iff.mpr ?_ }
  · have hf : Continuous (fun x : K × K => G.coord (K.subtype x.1)) :=
      h.continuous.comp continuous_fst
    have hg : Continuous (fun x : K × K => G.coord (K.subtype x.2)) :=
      h.continuous.comp continuous_snd
    apply ((G.ambientMul.continuous.comp hf).clm_apply hg).congr
    exact fun x => G.ambientMul_coord (K.subtype x.1) (K.subtype x.2)
  · apply continuous_pi
    rintro ⟨b,i,j⟩
    apply ((continuous_apply (!b,i,j)).comp h.continuous).congr
    intro x
    change G.coord x.val (!b,i,j) = G.coord x.val⁻¹ (b,i,j)
    cases b <;> rfl

theorem subgroup_compactSpace (hk : IsCompact (G.coord '' (K : Set G.Points))) :
    letI := G.subgroupTopology K
    CompactSpace K := by
  let _ := G.subgroupTopology K
  constructor
  rw [(G.subgroup_isInducing K).isCompact_iff]
  have he : (G.coord ∘ K.subtype) '' (univ : Set K) = G.coord '' (K : Set G.Points) := by
    ext z
    constructor
    · rintro ⟨k,_,rfl⟩
      exact ⟨k.val,k.property,rfl⟩
    · rintro ⟨k,hk,rfl⟩
      exact ⟨⟨k,hk⟩,mem_univ _,rfl⟩
  rw [he]
  exact hk

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (ρ : G.Points →* Module.End ℂ V)

/-- Continuity on the subgroup is required only for the orbit maps. -/
def ContinuousRestriction : Prop :=
  letI := G.subgroupTopology K
  ∀ v : V, Continuous (fun k : K => ρ k.val v)

/-- Continuous orbit maps in ambient coordinates give continuity for
the induced topology, even if they are defined only on the image. -/
theorem continuousRestriction_of_coordinates
    (h : ∀ v : V, ∃ F : (Slot G.n → ℂ) → V,
      ContinuousOn F (G.coord '' (K : Set G.Points)) ∧
      ∀ k ∈ K, F (G.coord k) = ρ k v) :
    G.ContinuousRestriction K ρ := by
  let _ := G.subgroupTopology K
  intro v
  obtain ⟨F,hF,he⟩ := h v
  have hm : MapsTo (G.coord ∘ K.subtype) univ (G.coord '' (K : Set G.Points)) :=
    fun k _ => ⟨k.val,k.property,rfl⟩
  exact (hF.comp_continuous (G.subgroup_coord_continuous K) (fun k => hm (mem_univ k))).congr
    fun k => he k.val k.property

variable [FiniteDimensional ℂ V]

/-- Polynomiality on the subgroup using its restricted affine coordinates. -/
theorem isPoly_restriction (hk : IsCompact (G.coord '' (K : Set G.Points)))
    (hρ : G.ContinuousRestriction K ρ) (ℓ : V →ₗ[ℂ] ℂ) (v : V) :
    IsPoly (G.coord ∘ K.subtype) (fun k : K => ℓ (ρ k.val v)) := by
  let _ := G.subgroupTopology K
  let _ := G.subgroup_topologicalGroup K
  let _ := G.subgroup_compactSpace K hk
  have ha := G.subgroup_coord_continuous K
  have hi : Function.Injective (G.coord ∘ K.subtype) :=
    G.coord_injective.comp (show Function.Injective K.subtype from Subtype.val_injective)
  exact coefficient _ ha hi (coord_mul G K.subtype) (coord_star G K.subtype ha)
    (ρ.comp K.subtype) hρ ℓ v

/-- A polynomial on all ambient coordinates agreeing with the coefficient
at every point of the compact real form. -/
theorem coefficient_on_compactRealForm (hk : G.CompactRealForm (K : Set G.Points))
    (ρ : G.Points →* Module.End ℂ V) (hρ : G.ContinuousRestriction K ρ)
    (ℓ : V →ₗ[ℂ] ℂ) (v : V) :
    ∃ P : MvPolynomial (Slot G.n) ℂ, ∀ g ∈ K, MvPolynomial.eval (G.coord g) P = ℓ (ρ g v) := by
  obtain ⟨P,hP⟩ := G.isPoly_restriction K ρ hk.1 hρ ℓ v
  exact ⟨P,fun g hg => hP ⟨g,hg⟩⟩

/-- Formulation with the polynomial extension as a function on the group. -/
theorem coefficient_extension (hk : G.CompactRealForm (K : Set G.Points))
    (ρ : G.Points →* Module.End ℂ V) (hρ : G.ContinuousRestriction K ρ)
    (ℓ : V →ₗ[ℂ] ℂ) (v : V) :
    ∃ F : G.Points → ℂ, IsPoly G.coord F ∧ EqOn F (fun g => ℓ (ρ g v)) (K : Set G.Points) := by
  obtain ⟨P,hP⟩ := G.coefficient_on_compactRealForm K hk ρ hρ ℓ v
  exact ⟨fun g => MvPolynomial.eval (G.coord g) P,⟨P,fun _ => rfl⟩,fun g hg => hP g hg⟩

end NzLean.NonlinearHarmonicMetrics.Definition520.ReductiveGroup
