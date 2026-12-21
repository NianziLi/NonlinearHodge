import NonlinearBKNMorphism.Geometry.HarmonicMetric.ReductionScalar

/-!
# The quotient topology from the compact reduction

The quotient through the real principal reduction has the same topology
as the holomorphic quotient. Compactness of the model fiber also makes
the projection proper.
-/

noncomputable section
namespace NonlinearBKNMorphism.Polarized.Principal

open Filter Set Subfibrations NonlinearHodge.PaperGeometry
open ComplexFiberBundle.Geometry.KahlerFibrations.Reduction
open NzLean.RelativelyKahlerFibrations.Lemma426
open scoped Manifold ContDiff Topology

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 220000
set_option maxSynthPendingDepth 12

variable {S H P : ComplexManifold.{0}} [Group H.carrier]
  {J K R W : Type}
  [NormedAddCommGroup K] [NormedSpace ℝ K]
  [Group J] [TopologicalSpace J] [ChartedSpace K J]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [TopologicalSpace R] [ChartedSpace W R]
  {π : PrincipalAtlas ℂ S.model H.model P.model S.carrier H.carrier P.carrier}
  {E X Y : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace Y] [ChartedSpace E Y] [MulAction H.carrier Y]
  [TopologicalSpace X] [ChartedSpace (S.model × E) X]
  (Q : AssociatedQuotient π E (S.model × E) Y X)
  (i : WeakReduction π J K W R)

local notation "B" => S.model
local notation "T" => P.model
local notation "G" => H.model
local notation "A" => S.model × E

open TopologicalSpace Topology

def reducedProjection (z : R × Y) : X := Q.q (i.inc z.1,z.2)

theorem reducedProjection_smooth :
    ContMDiff ((𝓘(ℝ,W)).prod 𝓘(ℝ,E)) 𝓘(ℝ,A) ∞ (reducedProjection Q i) := by
  exact Q.smoothQ.comp ((i.smooth.comp contMDiff_fst).prodMk contMDiff_snd)

/-- The compact reduction gives the same topological quotient, with local
smooth sections through every point by `smooth_representative`. -/
theorem reduced_quotient [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) 1 Y]
    [LieGroup 𝓘(ℂ,H.model) ∞ H.carrier] :
    IsQuotientMap (reducedProjection Q i) := by
  refine ⟨isCoinducing_iff.mpr (fun U => ⟨fun hU => ?_,
    fun hU => hU.preimage (reducedProjection_smooth Q i).continuous⟩),?_⟩
  · apply isOpen_iff_mem_nhds.mpr
    intro x hx
    obtain ⟨p,y,hp,hy,he⟩ := smooth_representative Q i x
    have ht := hp.continuousAt.tendsto.prodMk_nhds hy.continuousAt.tendsto
    have hw : (p x,y x) ∈ reducedProjection Q i ⁻¹' U := by
      change Q.q (i.inc (p x),y x) ∈ U
      rwa [he.self_of_nhds]
    filter_upwards [ht (hU.mem_nhds hw),he] with z hz hz'
    rw [← hz']
    exact hz
  · intro x
    obtain ⟨r,y,h⟩ := representative Q i x
    exact ⟨(r,y),h⟩

include i in
theorem associated_proper [CompactSpace Y] : IsProperMap Q.f := by
  let : LocallyCompactSpace S.carrier := ChartedSpace.locallyCompactSpace B S.carrier
  refine isProperMap_iff_isCompact_preimage.mpr ⟨Q.holF.continuous, ?_⟩
  intro L hL
  suffices h : ∃ V : Set X, IsCompact V ∧ Q.f ⁻¹' L ⊆ V by
    obtain ⟨V,hV,inc⟩ := h
    exact hV.of_isClosed_subset (hL.isClosed.preimage Q.holF.continuous) inc
  apply hL.induction_on (p := fun D => ∃ V : Set X, IsCompact V ∧ Q.f ⁻¹' D ⊆ V)
  · exact ⟨∅, isCompact_empty, by simp⟩
  · rintro U V huv ⟨Z,hZ,hin⟩
    exact ⟨Z,hZ,(preimage_mono huv).trans hin⟩
  · rintro U V ⟨Z,hZ,hin⟩ ⟨D,hD,hid⟩
    exact ⟨Z ∪ D, hZ.union hD, union_subset_union hin hid⟩
  · intro s _
    obtain ⟨O,r,τ,ho,hs,hr,_⟩ := i.bundle.frames s
    obtain ⟨D,hD,hsD,hsub⟩ := exists_compact_subset ho hs
    let f := fun z : S.carrier × Y => reducedProjection Q i (r z.1,z.2)
    have hc : ContinuousOn f (D ×ˢ univ) := by
      intro z hz
      exact ((reducedProjection_smooth Q i).continuous.continuousAt.comp
        ((((hr z.1 (hsub hz.1)).2.1.continuousAt.comp continuousAt_fst)).prodMk_nhds
          continuousAt_snd)).continuousWithinAt
    refine ⟨D, mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hsD),
      f '' (D ×ˢ univ), (hD.prod isCompact_univ).image_of_continuousOn hc,?_⟩
    intro x hx
    obtain ⟨p,y,_,_,h⟩ := Q.sections x
    have hp : π.proj (i.inc (r (Q.f x))) = π.proj (p x) := by
      rw [i.over,(hr _ (hsub hx)).1,← Q.over _ (y x),h.self_of_nhds]
    obtain ⟨g,hg,_⟩ := π.torsor _ _ hp
    exact ⟨(Q.f x,g • y x),⟨hx,mem_univ _⟩,
      ((Q.orbits _ _ _ _).mpr ⟨g,hg.symm,rfl⟩).trans h.self_of_nhds⟩

end NonlinearBKNMorphism.Polarized.Principal
