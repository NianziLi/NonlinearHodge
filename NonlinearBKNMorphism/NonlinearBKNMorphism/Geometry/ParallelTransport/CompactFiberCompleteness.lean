import NonlinearBKNMorphism.Geometry.ParallelTransport.ProperHorizontalLift
import Mathlib.Topology.FiberBundle.Trivialization
import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-! # Compact-fiber bundles and horizontal completeness -/

noncomputable section
open Set Topology
open scoped Manifold

namespace NonlinearHodge.PaperGeometry.ProperHorizontalLift

variable {S X Y : Type*} [TopologicalSpace S] [TopologicalSpace X] [TopologicalSpace Y]
  [T2Space S] [LocallyCompactSpace S] [CompactSpace Y] {π : X → S}

/-- A locally trivial projection with compact model fiber is proper over a
locally compact Hausdorff base. -/
theorem isProperMap_of_compactFiber
    (atlas : ∀ s : S, ∃ e : Bundle.Trivialization Y π, s ∈ e.baseSet) : IsProperMap π := by
  have hπ : Continuous π := continuous_iff_continuousAt.mpr fun x => by
    obtain ⟨e,he⟩ := atlas (π x)
    exact e.continuousAt_proj (e.mem_source.mpr he)
  refine isProperMap_iff_isCompact_preimage.mpr ⟨hπ, ?_⟩
  intro K hK
  suffices h : ∃ W : Set X, IsCompact W ∧ π ⁻¹' K ⊆ W by
    obtain ⟨W,hW,inc⟩ := h
    exact hW.of_isClosed_subset (hK.isClosed.preimage hπ) inc
  apply hK.induction_on (p := fun A => ∃ W : Set X, IsCompact W ∧ π ⁻¹' A ⊆ W)
  · exact ⟨∅, isCompact_empty, by simp⟩
  · rintro A B hab ⟨W,hW,hin⟩
    exact ⟨W,hW,(preimage_mono hab).trans hin⟩
  · rintro A B ⟨W,hW,hin⟩ ⟨Z,hZ,hiz⟩
    exact ⟨W ∪ Z, hW.union hZ, union_subset_union hin hiz⟩
  · intro s _
    obtain ⟨e, he⟩ := atlas s
    obtain ⟨A,hA,hsA,ha⟩ := exists_compact_subset e.open_baseSet he
    refine ⟨A, mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hsA),
      π ⁻¹' A, ?_, Subset.rfl⟩
    haveI : CompactSpace A := isCompact_iff_compactSpace.mp hA
    exact isCompact_iff_compactSpace.mpr (e.preimageHomeomorph ha).symm.compactSpace

/-- The compact fiber supplies the compactness hypothesis in continuation
of horizontal lifts, for every initial point above the path origin. -/
theorem complete_of_compactFiber {E H : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [ChartedSpace H X]
    (atlas : ∀ s : S, ∃ e : Bundle.Trivialization Y π, s ∈ e.baseSet)
    (γ : ℝ → S) (hg : Continuous γ) (v : (t : ℝ) → (x : X) → ℝ →L[ℝ] TangentSpace I x)
    (localSolutions : LocalHorizontalExistence π γ v) (x : X) (hx : π x = γ 0) :
    LiftTo π γ v 0 1 x :=
  complete_of_proper π γ v (isProperMap_of_compactFiber atlas) hg localSolutions x hx

end NonlinearHodge.PaperGeometry.ProperHorizontalLift
