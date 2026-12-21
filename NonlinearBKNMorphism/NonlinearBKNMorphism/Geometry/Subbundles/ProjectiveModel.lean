import NonlinearBKNMorphism.Geometry.Subbundles.ProjectiveCore

/-!
# The standard smooth model of a projective fibre

All unitary affine charts belong to the atlas. The coordinate changes are
the usual holomorphic ratios. This puts the smooth structure directly
on the quotient topology of lines.
-/

noncomputable section
open scoped Manifold ContDiff Topology LinearAlgebra.Projectivization InnerProductSpace
open Filter Set TopologicalSpace Topology
namespace NonlinearBKNMorphism.ClassicalBundles.Vector.Atlas

open Subbundles.Projective537.Affine
open Subfibrations.ImmersedFamily.Projective

variable {B S E ι : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [TopologicalSpace S] [ChartedSpace B S] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {A : Atlas B S E ι} {s : S} {i j : ι} {m : ℕ}

namespace ProjectiveModel

variable [FiniteDimensional ℂ E]

theorem secondCountable : SecondCountableTopology (ℙ ℂ E) := by
  let : ProperSpace E := FiniteDimensional.proper ℂ E
  exact Topology.IsOpenQuotientMap.secondCountableTopology
    (Projectivization.isOpenQuotientMap_mk' (K := ℂ) (V := E))

@[instance_reducible] def charts (h : Module.finrank ℂ E = m+1) : ChartedSpace (Model m) (ℙ ℂ E) where
  atlas := range affineChart
  chartAt p := affineChart (chart_cover h p).choose
  mem_chart_source p := (chart_cover h p).choose_spec
  chart_mem_atlas _ := ⟨_,rfl⟩

omit [FiniteDimensional ℂ E] in
theorem change_hol (e d : Ambient m ≃ₗᵢ[ℂ] E) {z : Model m}
    (hz : point e z ∈ (affineChart d).source) :
    ContDiffAt ℂ ∞ (affineChart d ∘ (affineChart e).symm) z := by
  let r := AffineLines.realize e
  have hn : r z ≠ 0 := frame_ne_zero e z
  have ht : index d (r z) ≠ 0 := (chart_source d _ hn).mp hz
  exact (ratio_smooth d _ ht).comp z (AffineLines.realize_smooth e).contDiffAt

theorem manifold (h : Module.finrank ℂ E = m+1) :
    letI := charts h
    IsManifold 𝓘(ℝ,Model m) ∞ (ℙ ℂ E) := by
  let := charts h
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨e,rfl⟩ ⟨d,rfl⟩ z hz
  exact ((change_hol e d (z := z) hz.1.2).restrict_scalars ℝ).contDiffWithinAt

theorem complex_manifold (h : Module.finrank ℂ E = m+1) :
    letI := charts h
    IsManifold 𝓘(ℂ,Model m) ∞ (ℙ ℂ E) := by
  let := charts h
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨e,rfl⟩ ⟨d,rfl⟩ z hz
  exact (change_hol e d (z := z) hz.1.2).contDiffWithinAt

theorem model_mem (h : Module.finrank ℂ E = m+1) (e : Ambient m ≃ₗᵢ[ℂ] E) :
    letI := charts h
    affineChart e ∈ atlas (Model m) (ℙ ℂ E) := ⟨e,rfl⟩

end ProjectiveModel
/-- A complex vector bundle in unitary coordinates, together with the
dimension of the projective fibre. -/
structure ProjectiveData (B S E ι : Type*) [NormedAddCommGroup B] [NormedSpace ℝ B]
    [TopologicalSpace S] [ChartedSpace B S] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (m : ℕ) where
  frames : Atlas B S E ι
  unitary : frames.UnitaryFrames
  rank : Module.finrank ℂ E = m+1

namespace ProjectiveData
variable [FiniteDimensional ℂ E] (D : ProjectiveData B S E ι m)

abbrev core := D.unitary.core D.rank
def Space := D.core.TotalSpace

instance topology : TopologicalSpace D.Space := inferInstanceAs (TopologicalSpace D.core.TotalSpace)

def proj : D.Space → S := D.core.proj
def ray (x : D.Space) : ℙ ℂ E := (show D.core.TotalSpace from x).2

def pack (s : S) (p : ℙ ℂ E) : D.Space :=
  (show D.core.TotalSpace from ⟨s,p⟩)

theorem proj_pack (s : S) (p : ℙ ℂ E) : D.proj (D.pack s p) = s := rfl
theorem pack_proj (x : D.Space) : D.pack (D.proj x) (D.ray x) = x := rfl

def product (i : ι) : OpenPartialHomeomorph D.Space (S × ℙ ℂ E) :=
  (D.core.localTriv i).toOpenPartialHomeomorph

theorem prod_source (i : ι) (x : D.Space) :
    x ∈ (D.product i).source ↔ D.proj x ∈ D.frames.baseSet i := Iff.rfl

theorem prod_target (i : ι) (q : S × ℙ ℂ E) :
    q ∈ (D.product i).target ↔ q.1 ∈ D.frames.baseSet i ∧ q.2 ∈ (univ : Set (ℙ ℂ E)) :=
  Iff.rfl

theorem prod_base (i : ι) (x : D.Space) : (D.product i x).1 = D.proj x := rfl
theorem base_prod (i : ι) (q : S × ℙ ℂ E) : D.proj ((D.product i).symm q) = q.1 := rfl

theorem prod_ray (i : ι) (x : D.Space) : (D.product i x).2 =
    D.unitary.lineChange (D.frames.indexAt (D.proj x)) i (D.proj x) (D.ray x) := rfl

theorem prod_center (x : D.Space) :
    D.product (D.frames.indexAt (D.proj x)) x = (D.proj x,D.ray x) :=
  Prod.ext rfl (D.unitary.lineChange_self (D.frames.mem_baseSet_at (D.proj x)) _)

theorem change {q : S × ℙ ℂ E} (hi : q.1 ∈ D.frames.baseSet i)
    (hj : q.1 ∈ D.frames.baseSet j) :
    D.product j ((D.product i).symm q) = (q.1,D.unitary.lineChange i j q.1 q.2) :=
  Prod.ext rfl (D.unitary.lineChange_comp hi (D.frames.mem_baseSet_at q.1) hj q.2)

theorem continuous_proj : Continuous D.proj := by
  apply continuous_iff_continuousAt.mpr
  intro x
  exact ((D.product (D.frames.indexAt (D.proj x))).continuousAt
    (show x ∈ (D.product (D.frames.indexAt (D.proj x))).source from
      D.frames.mem_baseSet_at (D.proj x))).fst

instance separated [T2Space S] : T2Space D.Space := by
  let : T2Space (ℙ ℂ E) := Subbundles.Projective537.projective_t2
  apply t2Space_iff_disjoint_nhds.mpr
  intro x y h
  by_cases eq : D.proj x = D.proj y
  · let i := D.frames.indexAt (D.proj x)
    let e := D.product i
    have hx : x ∈ e.source := D.frames.mem_baseSet_at (D.proj x)
    have hy : y ∈ e.source := by
      change D.proj y ∈ D.frames.baseSet i
      rw [← eq]
      exact D.frames.mem_baseSet_at (D.proj x)
    have ne : e x ≠ e y := fun he => h (e.injOn hx hy he)
    exact (e.continuousAt hx).disjoint (disjoint_nhds_nhds.mpr ne) (e.continuousAt hy)
  · exact (D.continuous_proj.tendsto x).disjoint
      (disjoint_nhds_nhds.mpr eq) (D.continuous_proj.tendsto y)

instance countable [SecondCountableTopology S] : SecondCountableTopology D.Space := by
  let : SecondCountableTopology (ℙ ℂ E) := ProjectiveModel.secondCountable
  let V := fun s => D.frames.baseSet (D.frames.indexAt s)
  obtain ⟨K,hK,cov⟩ := TopologicalSpace.countable_cover_nhds
    (f := V) (fun s => (D.frames.isOpen_baseSet _).mem_nhds (D.frames.mem_baseSet_at s))
  let := hK.to_subtype
  let U (i : K) := (D.product (D.frames.indexAt i.val)).source
  let (i : K) : SecondCountableTopology (U i) :=
    (D.product (D.frames.indexAt i.val)).secondCountableTopology_source
  apply secondCountableTopology_of_countable_cover (U := U)
  · exact fun i => (D.product (D.frames.indexAt i.val)).open_source
  · apply Set.eq_univ_of_forall
    intro x
    have h : D.proj x ∈ ⋃ s ∈ K, V s := cov ▸ Set.mem_univ _
    obtain ⟨s,hs,hx⟩ := Set.mem_iUnion₂.mp h
    exact Set.mem_iUnion.mpr ⟨⟨s,hs⟩,hx⟩

def localChart (i : ι) (s : S) (e : Ambient m ≃ₗᵢ[ℂ] E) :
    OpenPartialHomeomorph D.Space (B × Model m) :=
  (D.product i).trans ((chartAt B s).prod (affineChart e))

def preferred (x : D.Space) : Ambient m ≃ₗᵢ[ℂ] E := (chart_cover D.rank (D.ray x)).choose

theorem preferred_mem (x : D.Space) : D.ray x ∈ (affineChart (D.preferred x)).source :=
  (chart_cover D.rank (D.ray x)).choose_spec

instance charts : ChartedSpace (B × Model m) D.Space where
  atlas := {a | ∃ i s e, a = D.localChart i s e}
  chartAt x := D.localChart (D.frames.indexAt (D.proj x)) (D.proj x) (D.preferred x)
  mem_chart_source x := by
    refine ⟨D.frames.mem_baseSet_at (D.proj x),?_⟩
    change D.product (D.frames.indexAt (D.proj x)) x ∈
      ((chartAt B (D.proj x)).prod (affineChart (D.preferred x))).source
    rw [D.prod_center]
    exact ⟨mem_chart_source _ _,D.preferred_mem x⟩
  chart_mem_atlas _ := ⟨_,_,_,rfl⟩

theorem chart_mem (i : ι) (s : S) (e : Ambient m ≃ₗᵢ[ℂ] E) :
    D.localChart i s e ∈ atlas (B × Model m) D.Space := ⟨i,s,e,rfl⟩

end ProjectiveData
end NonlinearBKNMorphism.ClassicalBundles.Vector.Atlas
