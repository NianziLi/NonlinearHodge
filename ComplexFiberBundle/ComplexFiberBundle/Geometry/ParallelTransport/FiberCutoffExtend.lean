import Mathlib.Geometry.Manifold.PartitionOfUnity

noncomputable section

open Set Filter Topology
open scoped Manifold ContDiff

namespace NzLean.HolomorphicConnections.FiberHomotopy


/-- One scalar cutoff extends every smooth function on the neighborhood,
independently of the function and of the target space. -/
theorem cutoff_extend_all {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] {K U : Set E} (hK : IsCompact K) (hU : IsOpen U) (h : K ⊆ U) :
    ∃ χ : E → ℝ, ContDiff ℝ ∞ χ ∧ (∀ x, χ x ∈ Icc 0 1) ∧
      ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F], ∀ f : E → F,
        ContDiffOn ℝ ∞ f U →
        ContDiff ℝ ∞ (fun x => χ x • f x) ∧ HasCompactSupport (fun x => χ x • f x) ∧
        tsupport (fun x => χ x • f x) ⊆ U ∧
        ∀ x ∈ K, (fun y => χ y • f y) =ᶠ[𝓝 x] f := by
  let _ : FiniteDimensional ℝ E := FiniteDimensional.of_locallyCompactSpace ℝ
  obtain ⟨L,hL,hi,ho⟩ := exists_compact_between hK hU h
  obtain ⟨χ,hχ,hz,hr⟩ := exists_contMDiffMap_one_nhds_of_subset_interior
    𝓘(ℝ, E) (n := ⊤) hK.isClosed hi
  have hs : ContDiff ℝ ∞ χ := contMDiff_iff_contDiff.mp χ.contMDiff
  refine ⟨χ,hs,hr,?_⟩
  intro F _ _ f hf
  have ht : tsupport (fun x => χ x • f x) ⊆ L := by
    apply closure_minimal _ hL.isClosed
    intro x hx
    by_contra he
    exact hx ((congrArg (fun t : ℝ => t • f x) (hz x he)).trans (zero_smul _ _))
  refine ⟨contDiff_iff_contDiffAt.mpr ?_,hL.of_isClosed_subset (isClosed_tsupport _) ht,
    ht.trans ho,?_⟩
  · intro x
    by_cases hx : x ∈ U
    · exact hs.contDiffAt.smul (hf.contDiffAt (hU.mem_nhds hx))
    have hout : x ∉ L := fun hw => hx (ho hw)
    apply (contDiffAt_const (c := (0 : F))).congr_of_eventuallyEq
    filter_upwards [hL.isClosed.isOpen_compl.mem_nhds hout] with y hy
    exact (congrArg (fun t : ℝ => t • f y) (hz y hy)).trans (zero_smul _ _)
  · intro x hx
    filter_upwards [hχ.filter_mono (nhds_le_nhdsSet hx)] with y hy
    exact (congrArg (fun t : ℝ => t • f y) hy).trans (one_smul _ _)

theorem cutoff_extend {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] {K U : Set E}
    (hK : IsCompact K) (hU : IsOpen U) (h : K ⊆ U) :
    ∃ χ : E → ℝ, ∀ f : E → F, ContDiffOn ℝ ∞ f U →
      ContDiff ℝ ∞ (fun x => χ x • f x) ∧ HasCompactSupport (fun x => χ x • f x) ∧
      tsupport (fun x => χ x • f x) ⊆ U ∧ ∀ x ∈ K, (fun y => χ y • f y) =ᶠ[𝓝 x] f := by
  obtain ⟨χ,_,_,hχ⟩ := cutoff_extend_all hK hU h
  exact ⟨χ,hχ⟩

end NzLean.HolomorphicConnections.FiberHomotopy
