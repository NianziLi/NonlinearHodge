import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# Parameter integrals on a compact manifold

For a fixed finite measure, a smooth family of functions on a compact
manifold has smooth integrals. Locally the measure can be pushed into
a compact subset of a chart. Measurable subdivisions then suffice to
pass from each such neighborhood to the entire manifold.
-/

noncomputable section
namespace NonlinearBKNMorphism.Coupling

open MeasureTheory Filter Set
open scoped Manifold Topology ContDiff

variable {B V Y : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace Y] [ChartedSpace V Y] [IsManifold 𝓘(ℝ,V) ∞ Y]
    [MeasurableSpace Y] [OpensMeasurableSpace Y] {U : Set B}
    (ν : Measure Y) [IsFiniteMeasure ν]
    (ho : IsOpen U) {F : B → Y → ℝ}
    (hs : ContMDiffOn (𝓘(ℝ,B).prod 𝓘(ℝ,V)) 𝓘(ℝ,ℝ) ∞ F.uncurry (U ×ˢ univ))

include ho hs in
private theorem integral_in_chart (y : Y) {K : Set Y} (hk : IsCompact K)
    (hc : K ⊆ (chartAt V y).source) (T : Set Y) (ht : T ⊆ K) (hm : MeasurableSet T) :
    ContDiffOn ℝ ∞ (fun s => ∫ z in T, F s z ∂ν) U := by
  let : MeasurableSpace V := borel V
  let : BorelSpace V := ⟨rfl⟩
  let e := chartAt V y
  let L := e '' K
  let μ := (ν.restrict T).map e
  let G := fun s : B => fun z : V => F s (e.symm z)
  have hL : IsCompact L := hk.image_of_continuousOn (e.continuousOn.mono hc)
  have hLt : L ⊆ e.target := by
    rintro _ ⟨z,hz,rfl⟩
    exact e.map_source (hc hz)
  have he : AEMeasurable e (ν.restrict T) :=
    (e.continuousOn.mono (ht.trans hc)).aemeasurable hm
  have ha : ∀ᵐ z ∂μ, z ∈ L := by
    apply (ae_map_iff he hL.measurableSet).mpr
    filter_upwards [ae_restrict_mem hm] with z hz
    exact mem_image_of_mem _ (ht hz)
  have hG : ContDiffOn ℝ ∞ G.uncurry (U ×ˢ L) := by
    have hf : ContMDiffOn 𝓘(ℝ,B × V) 𝓘(ℝ,B) ∞ Prod.fst (U ×ˢ L) :=
      contMDiffOn_iff_contDiffOn.mpr contDiff_fst.contDiffOn
    have hg : ContMDiffOn 𝓘(ℝ,B × V) 𝓘(ℝ,V) ∞ Prod.snd (U ×ˢ L) :=
      contMDiffOn_iff_contDiffOn.mpr contDiff_snd.contDiffOn
    have hi : ContMDiffOn 𝓘(ℝ,V) 𝓘(ℝ,V) ∞ e.symm e.target := contMDiffOn_chart_symm
    have hp := hf.prodMk (hi.comp hg (fun _ h => hLt h.2))
    exact contMDiffOn_iff_contDiffOn.mp (hs.comp hp (fun _ h => ⟨h.1, mem_univ _⟩))
  have hI : ContDiffOn ℝ ∞ (fun s => ∫ z in L, G s z ∂μ) U :=
    hG.parametric_integral ho hL Subset.rfl (measure_ne_top μ L)
  apply hI.congr
  intro s hu
  have hme : AEStronglyMeasurable (G s) μ := by
    have h := (hG.continuousOn.uncurry_left s hu).aestronglyMeasurable
      (μ := μ) hL.measurableSet
    rwa [Measure.restrict_eq_self_of_ae_mem ha] at h
  rw [Measure.restrict_eq_self_of_ae_mem ha, integral_map he hme]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem hm] with z hz
  change F s z = F s (e.symm (e z))
  rw [e.left_inv (hc (ht hz))]

include ho hs in
/-- Integration against any fixed finite measure on a compact manifold
preserves smooth dependence on parameters. -/
theorem contDiffOn_fiberIntegral [CompactSpace Y] [T2Space Y] :
    ContDiffOn ℝ ∞ (fun s => ∫ z, F s z ∂ν) U := by
  have hi (s : B) (hu : s ∈ U) : Integrable (F s) ν :=
    (continuousOn_univ.mp (hs.continuousOn.uncurry_left s hu)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  let P (K : Set Y) := ∃ L : Set Y, K ⊆ L ∧ MeasurableSet L ∧
    ∀ T : Set Y, T ⊆ L → MeasurableSet T →
      ContDiffOn ℝ ∞ (fun s => ∫ z in T, F s z ∂ν) U
  suffices P (univ : Set Y) by
    obtain ⟨L,hL,_,h⟩ := this
    simpa only [Measure.restrict_univ] using h univ hL MeasurableSet.univ
  apply isCompact_univ.induction_on (p := P)
  · refine ⟨∅, Subset.rfl, MeasurableSet.empty, ?_⟩
    intro T ht _
    rw [eq_empty_of_subset_empty ht]
    simp only [setIntegral_empty]
    exact contDiffOn_const
  · rintro K L hkl ⟨S,hS,hm,h⟩
    exact ⟨S,hkl.trans hS,hm,h⟩
  · rintro K L ⟨S,hS,ms,hs'⟩ ⟨R,hR,mr,hr⟩
    refine ⟨S ∪ R, union_subset_union hS hR, ms.union mr, ?_⟩
    intro T ht mt
    let A := T ∩ S
    let C := T \ A
    have ma : MeasurableSet A := mt.inter ms
    have mc : MeasurableSet C := mt.diff ma
    have hcr : C ⊆ R := fun z hz => (ht hz.1).resolve_left (fun h => hz.2 ⟨hz.1,h⟩)
    have h := (hs' A inter_subset_right ma).add (hr C hcr mc)
    apply h.congr
    intro s hu
    have ht' : A ∪ C = T := union_sdiff_cancel (show A ⊆ T from inter_subset_left)
    have he := setIntegral_union (μ := ν) (f := F s) (s := A) (t := C)
      disjoint_sdiff_right mc (hi s hu).integrableOn (hi s hu).integrableOn
    rw [ht'] at he
    exact he
  · intro y _
    obtain ⟨K,hk,hmem,hc⟩ := exists_compact_subset (chartAt V y).open_source
      (mem_chart_source V y)
    exact ⟨K, mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hmem),
      K, Subset.rfl, hk.measurableSet, integral_in_chart ν ho hs y hk hc⟩

end NonlinearBKNMorphism.Coupling
