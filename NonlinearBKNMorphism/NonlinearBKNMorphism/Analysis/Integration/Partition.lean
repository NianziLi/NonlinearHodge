import NonlinearBKNMorphism.Analysis.Integration.Divergence
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-!
# A finite volume atlas from an open cover of a compact manifold

The initial cover may be infinite. Compactness first selects finitely
many charts. A smooth partition subordinate to their sources is pulled
back by the inverse charts and extended by zero. Compactness of the
images of the closed supports ensures smoothness even at boundary points
of the coordinate ranges.
-/

noncomputable section
namespace NonlinearBKNMorphism.Bochner

open MeasureTheory Set Filter
open scoped Manifold ContDiff Topology

variable {E S ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace S]

namespace ChartCutoff

variable (c : OpenPartialHomeomorph S E) (w : S → ℝ)

/-- Transport a function to the chart and extend it by zero. -/
def extend : E → ℝ := c.target.indicator (w ∘ c.symm)

omit [NormedSpace ℝ E] in
theorem read {s : S} (hs : s ∈ c.source) : extend c w (c s) = w s := by
  rw [extend, indicator_of_mem (c.map_source hs), Function.comp_apply, c.left_inv hs]

omit [NormedSpace ℝ E] in
theorem support_image (hw : HasCompactSupport w) (hsub : tsupport w ⊆ c.source) :
    tsupport (extend c w) ⊆ c '' tsupport w := by
  have hc : IsCompact (c '' tsupport w) :=
    IsCompact.image_of_continuousOn hw (c.continuousOn.mono hsub)
  refine closure_minimal ?_ hc.isClosed
  intro y hy
  have hn : extend c w y ≠ 0 := hy
  by_cases h : y ∈ c.target
  · rw [extend, indicator_of_mem h, Function.comp_apply] at hn
    exact ⟨c.symm y, subset_closure (show c.symm y ∈ Function.support w from hn), c.right_inv h⟩
  · exact (hn (indicator_of_notMem h _)).elim

omit [NormedSpace ℝ E] in
theorem compact (hw : HasCompactSupport w) (hsub : tsupport w ⊆ c.source) :
    HasCompactSupport (extend c w) := by
  have hc : IsCompact (c '' tsupport w) :=
    IsCompact.image_of_continuousOn hw (c.continuousOn.mono hsub)
  exact hc.of_isClosed_subset (isClosed_tsupport _) (support_image c w hw hsub)

omit [NormedSpace ℝ E] in
theorem inside (hw : HasCompactSupport w) (hsub : tsupport w ⊆ c.source) :
    tsupport (extend c w) ⊆ c.target := by
  intro y hy
  obtain ⟨s, hs, rfl⟩ := support_image c w hw hsub hy
  exact c.map_source (hsub hs)

/-- The extension is smooth on the entire vector space, including
points on the boundary of the chart target. -/
theorem smooth [ChartedSpace E S]
    (hc : ∀ y ∈ c.target, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ c.symm y)
    (hw : HasCompactSupport w) (hsub : tsupport w ⊆ c.source)
    (hs : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ w) : ContDiff ℝ ∞ (extend c w) := by
  refine contDiff_iff_contDiffAt.mpr fun y => ?_
  by_cases hy : y ∈ c.target
  · have h := contMDiffAt_iff_contDiffAt.mp ((hs (c.symm y)).comp y (hc y hy))
    apply h.congr_of_eventuallyEq
    filter_upwards [c.open_target.mem_nhds hy] with z hz
    exact indicator_of_mem hz _
  · have hz : y ∉ tsupport (extend c w) := fun h => hy (inside c w hw hsub h)
    exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      (notMem_tsupport_iff_eventuallyEq.mp hz)

end ChartCutoff

variable [MeasurableSpace E] [MeasurableSpace S] [ChartedSpace E S]

/-- A covering by smooth coordinate charts with the local change of
volume formula. There are no weights or cutoffs in these data. -/
structure VolumeCover (μ : Measure S) (ν : Measure E) (ι : Type*) where
  patch : ι → DensityChart μ ν
  forward : ∀ i s, s ∈ (patch i).chart.source →
    ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (patch i).chart s
  inverse : ∀ i y, y ∈ (patch i).chart.target →
    ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (patch i).chart.symm y
  covers : ∀ s, ∃ i, s ∈ (patch i).chart.source

namespace VolumeCover

variable {μ : Measure S} {ν : Measure E}

/-- In the preferred manifold charts, both smoothness requirements and
the open cover property already follow from the manifold structure. -/
def ofChartAt [IsManifold 𝓘(ℝ, E) ∞ S]
    (p : S → DensityChart μ ν) (h : ∀ x, (p x).chart = chartAt E x) :
    VolumeCover μ ν S where
  patch := p
  forward x s hs := by
    rw [h x] at hs ⊢
    exact contMDiffOn_chart.contMDiffAt ((chartAt E x).open_source.mem_nhds hs)
  inverse x y hy := by
    rw [h x] at hy ⊢
    exact contMDiffOn_chart_symm.contMDiffAt ((chartAt E x).open_target.mem_nhds hy)
  covers s := ⟨s, by rw [h s]; exact mem_chart_source E s⟩

variable (C : VolumeCover μ ν ι) [CompactSpace S]

/-- A finite subcover, indexed so the coordinates can be used directly
by the divergence formula. No nonemptiness condition is imposed. -/
theorem finite_subcover :
    ∃ k : ℕ, ∃ r : Fin k → ι, ∀ s, ∃ i, s ∈ (C.patch (r i)).chart.source := by
  classical
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun i => (C.patch i).chart.source) (fun i => (C.patch i).chart.open_source)
    (fun s _ => mem_iUnion.mpr (C.covers s))
  let e := Fintype.equivFin (↥t)
  refine ⟨Fintype.card (↥t), fun i => (e.symm i).val, fun s => ?_⟩
  obtain ⟨i, hi, hs⟩ := mem_iUnion₂.mp (ht (mem_univ s))
  exact ⟨e ⟨i, hi⟩, by simpa using hs⟩

def count : ℕ := C.finite_subcover.choose
def index : Fin C.count → ι := C.finite_subcover.choose_spec.choose

theorem selected_covers (s : S) : ∃ i, s ∈ (C.patch (C.index i)).chart.source :=
  C.finite_subcover.choose_spec.choose_spec s

variable [FiniteDimensional ℝ E] [T2Space S] [IsManifold 𝓘(ℝ, E) ∞ S]

private theorem exists_weights :
    ∃ f : SmoothPartitionOfUnity (Fin C.count) 𝓘(ℝ, E) S univ,
      f.IsSubordinate (fun i => (C.patch (C.index i)).chart.source) :=
  SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, E) isClosed_univ _
    (fun i => (C.patch (C.index i)).chart.open_source)
    (fun s _ => mem_iUnion.mpr (C.selected_covers s))

def weights : SmoothPartitionOfUnity (Fin C.count) 𝓘(ℝ, E) S univ :=
  C.exists_weights.choose

theorem weights_subordinate (i : Fin C.count) :
    tsupport (C.weights i) ⊆ (C.patch (C.index i)).chart.source :=
  C.exists_weights.choose_spec i

/-- Assemble the finite atlas using any real basis of the model space. -/
def inBasis {d : ℕ} (b : Module.Basis (Fin d) ℝ E) : VolumeAtlas μ ν where
  count := C.count
  dim := d
  basis := b
  patch i := C.patch (C.index i)
  chart_diff i s hs := (C.forward _ _ hs).mdifferentiableAt (by simp)
  inverse_diff i y hy := (C.inverse _ _ hy).mdifferentiableAt (by simp)
  weight i := C.weights i
  nonneg := C.weights.nonneg
  partition s := C.weights.sum_finsupport' s (mem_univ _) (Finset.subset_univ _)
  subordinate := C.weights_subordinate
  cutoff i := ChartCutoff.extend (C.patch (C.index i)).chart (C.weights i)
  regular i := (ChartCutoff.smooth _ _ (C.inverse _) (HasCompactSupport.of_compactSpace _)
    (C.weights_subordinate i) (C.weights i).contMDiff).of_le (by simp)
  compact i := ChartCutoff.compact _ _ (HasCompactSupport.of_compactSpace _)
    (C.weights_subordinate i)
  inside i := ChartCutoff.inside _ _ (HasCompactSupport.of_compactSpace _)
    (C.weights_subordinate i)
  represents i _ hs := (ChartCutoff.read _ _ hs).symm

/-- The atlas for use when the basis is immaterial. -/
def toVolumeAtlas : VolumeAtlas μ ν := C.inBasis (Module.finBasis ℝ E)

theorem selected_patch (i : Fin C.count) :
    C.toVolumeAtlas.patch i = C.patch (C.index i) := rfl

theorem smooth_weight (i : Fin C.count) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (C.toVolumeAtlas.weight i) :=
  (C.weights i).contMDiff

theorem smooth_cutoff (i : Fin C.count) :
    ContDiff ℝ ∞ (C.toVolumeAtlas.cutoff i) :=
  ChartCutoff.smooth _ _ (C.inverse _) (HasCompactSupport.of_compactSpace _)
    (C.weights_subordinate i) (C.weights i).contMDiff

section Divergence

variable {d : ℕ} (b : Module.Basis (Fin d) ℝ E)
    (V : (s : S) → TangentSpace 𝓘(ℝ, E) s)

/-- Volume-weighted coordinates on the original cover, before extracting
any subcover or choosing a partition. -/
def weighted (i : ι) (j : Fin d) (y : E) : ℝ :=
  let s := (C.patch i).chart.symm y
  b.repr (mvfderiv 𝓘(ℝ, E) (C.patch i).chart s (V s)) j / (C.patch i).jac s

def divIn (i : ι) (s : S) : ℝ :=
  (C.patch i).jac s * ∑ j, fderiv ℝ (C.weighted b V i j) ((C.patch i).chart s) (b j)

/-- Check the usual divergence formula in the original charts. Passage to
the selected charts introduces no change of basis or regularity loss. -/
theorem hasDivergence (ρ : S → ℝ)
    (hr : ∀ i j y, y ∈ (C.patch i).chart.target → ContDiffAt ℝ 1 (C.weighted b V i j) y)
    (hρ : ∀ i s, s ∈ (C.patch i).chart.source → ρ s = C.divIn b V i s) :
    (C.inBasis b).HasDivergence V ρ where
  regular i := hr (C.index i)
  formula i := hρ (C.index i)

/-- Stokes given a smooth volume cover and a vector field with the
displayed coordinate divergence. The cover may have infinitely many members. -/
theorem stokes [BorelSpace E] [ν.IsAddHaarMeasure] (ρ : S → ℝ)
    (hr : ∀ i j y, y ∈ (C.patch i).chart.target → ContDiffAt ℝ 1 (C.weighted b V i j) y)
    (hρ : ∀ i s, s ∈ (C.patch i).chart.source → ρ s = C.divIn b V i s) :
    Integrable ρ μ ∧ (∫ s, ρ s ∂μ) = 0 :=
  (C.hasDivergence b V ρ hr hρ).stokes

end Divergence
end VolumeCover
end NonlinearBKNMorphism.Bochner
