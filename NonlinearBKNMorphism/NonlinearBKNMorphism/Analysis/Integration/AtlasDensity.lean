import NonlinearBKNMorphism.Analysis.Integration.CoordinateVolume
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Gluing the volume measure of an atlas

The Jacobian used in a density chart is the reciprocal of its volume
density. An arbitrary cover of a compact space suffices. The measure
is assembled using a disjoint refinement of a finite subcover, and is
then shown to have the requested density in *every* original chart.
-/

noncomputable section
namespace NonlinearBKNMorphism.Bochner
namespace DensityChart

open Filter Set MeasureTheory TopologicalSpace
open scoped Manifold Topology ContDiff ENNReal

variable {E X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    (ν : Measure E) (c : ι → OpenPartialHomeomorph X E) (J : ι → X → ℝ)

namespace Gluing

def weight (i : ι) (z : E) : ℝ≥0∞ := ENNReal.ofReal ((J i ((c i).symm z))⁻¹)

def patch (i : ι) : Measure X :=
  Measure.map (c i).symm ((ν.withDensity (weight c J i)).restrict (c i).target)

omit [NormedSpace ℝ E] in
private theorem preimage (i : ι) {A : Set X} (ha : MeasurableSet A) :
    MeasurableSet ((c i).symm ⁻¹' A ∩ (c i).target) := by
  classical
  let x := (c i).symm 0
  have hm := (c i).symm.continuousOn.measurable_piecewise
    (continuousOn_const (c := x)) (c i).open_target.measurableSet
  apply (ha.preimage hm).inter (c i).open_target.measurableSet |>.congr
  ext z
  by_cases hz : z ∈ (c i).target <;> simp [Set.piecewise, hz]

omit [NormedSpace ℝ E] in
theorem patch_apply (i : ι) {A : Set X} (ha : MeasurableSet A) :
    patch ν c J i A = ∫⁻ z in (c i).symm ⁻¹' A ∩ (c i).target, weight c J i z ∂ν := by
  have ht := (c i).open_target.measurableSet
  have hf : AEMeasurable (c i).symm ((ν.withDensity (weight c J i)).restrict (c i).target) :=
    (c i).symm.continuousOn.aemeasurable ht
  rw [patch, Measure.map_apply_of_aemeasurable hf ha, Measure.restrict_apply' ht,
    withDensity_apply _ (preimage c i ha)]

omit [NormedSpace ℝ E] in
theorem patch_image (i : ι) {A : Set X} (ha : MeasurableSet A) (hi : A ⊆ (c i).source) :
    patch ν c J i A = ∫⁻ z in (c i) '' A, weight c J i z ∂ν := by
  rw [patch_apply ν c J i ha, (c i).image_eq_target_inter_inv_preimage hi, inter_comm]

variable [FiniteDimensional ℝ E] [ν.IsAddHaarMeasure]
    (pos : ∀ i x, x ∈ (c i).source → 0 < J i x)
    (diff : ∀ i j x, x ∈ (c i).source → x ∈ (c j).source →
      DifferentiableAt ℝ (c j ∘ (c i).symm) (c i x))
    (change : ∀ i j x, x ∈ (c i).source → x ∈ (c j).source →
      J j x = J i x * |(fderiv ℝ (c j ∘ (c i).symm) (c i x)).det|)

include pos diff change in
theorem overlap (i j : ι) {A : Set X} (ha : MeasurableSet A)
    (hi : A ⊆ (c i).source) (hj : A ⊆ (c j).source) :
    patch ν c J i A = patch ν c J j A := by
  let f := c j ∘ (c i).symm
  have e : f '' (c i '' A) = c j '' A := by
    rw [image_image]
    exact image_congr (fun x hx => by simp only [f, Function.comp_apply, (c i).left_inv (hi hx)])
  have inj : InjOn f (c i '' A) := by
    rintro _ ⟨s,hs,rfl⟩ _ ⟨t,ht,rfl⟩ h
    simp only [f, Function.comp_apply, (c i).left_inv (hi hs), (c i).left_inv (hi ht)] at h
    exact congrArg (c i) ((c j).injOn (hj hs) (hj ht) h)
  have hd : ∀ z ∈ c i '' A, HasFDerivWithinAt f (fderiv ℝ f z) (c i '' A) z := by
    rintro _ ⟨s,hs,rfl⟩
    exact (diff i j s (hi hs) (hj hs)).hasFDerivAt.hasFDerivWithinAt
  have hm : MeasurableSet (c i '' A) := by
    rw [(c i).image_eq_target_inter_inv_preimage hi, inter_comm]
    exact preimage c i ha
  rw [patch_image ν c J i ha hi, patch_image ν c J j ha hj, ← e,
    lintegral_image_eq_lintegral_abs_det_fderiv_mul ν hm hd inj (weight c J j)]
  apply setLIntegral_congr_fun hm
  rintro _ ⟨s,hs,rfl⟩
  simp only [weight, f, Function.comp_apply, (c i).left_inv (hi hs), (c j).left_inv (hj hs),
    ← ENNReal.ofReal_mul (abs_nonneg _)]
  congr 1
  rw [← div_eq_mul_inv, eq_div_iff (pos j s (hj hs)).ne', change i j s (hi hs) (hj hs)]
  exact inv_mul_cancel_left₀ (pos i s (hi hs)).ne' _


include pos diff change in
theorem existsUnique_restrict [CompactSpace X] (cover : ∀ x, ∃ i, x ∈ (c i).source) :
    ∃! μ : Measure X, ∀ i, μ.restrict (c i).source = patch ν c J i := by
  classical
  cases isEmpty_or_nonempty X with
  | inl h =>
    refine ⟨0, fun i => isEmptyElim ((c i).symm 0), ?_⟩
    intro μ _
    ext A ha
    simp [Set.eq_empty_of_isEmpty A]
  | inr h =>
    let U (i : ι) := (c i).source
    obtain ⟨T,hT⟩ := isCompact_univ.elim_finite_subcover U (fun i => (c i).open_source)
      (fun x _ => mem_iUnion.mpr (cover x))
    have hn : (↑T : Set ι).Nonempty := by
      obtain ⟨x⟩ := h
      obtain ⟨i,hi,-⟩ := mem_iUnion₂.mp (hT (mem_univ x))
      exact ⟨i,hi⟩
    obtain ⟨r,hr⟩ := T.countable_toSet.exists_eq_range hn
    let V (i : ℕ) := U (r i)
    have hu : ⋃ i, V i = univ := by
      apply eq_univ_of_forall
      intro x
      obtain ⟨j,hj,hx⟩ := mem_iUnion₂.mp (hT (mem_univ x))
      obtain ⟨i,rfl⟩ := (show j ∈ Set.range r by rw [← hr]; exact hj)
      exact mem_iUnion.mpr ⟨i,hx⟩
    let D := disjointed V
    have hd : ∀ i, MeasurableSet (D i) :=
      MeasurableSet.disjointed (fun i => (c (r i)).open_source.measurableSet)
    have hd' : ⋃ i, D i = univ := iUnion_disjointed.trans hu
    let μ := Measure.sum fun i => (patch ν c J (r i)).restrict (D i)
    have hμ (j : ι) : μ.restrict (c j).source = patch ν c J j := by
      ext A ha
      let B := A ∩ (c j).source
      have hb := ha.inter (c j).open_source.measurableSet
      have he : patch ν c J j A = patch ν c J j B := by
        rw [patch_apply ν c J j ha, patch_apply ν c J j hb]
        have eq : (c j).symm ⁻¹' A ∩ (c j).target =
            (c j).symm ⁻¹' B ∩ (c j).target := by
          ext z
          exact ⟨fun h => ⟨⟨h.1,(c j).map_target h.2⟩,h.2⟩, fun h => ⟨h.1.1,h.2⟩⟩
        rw [eq]
      have hg := Measure.restrict_iUnion_apply (μ := patch ν c J j)
        (disjoint_disjointed V) hd hb
      rw [hd', Measure.restrict_univ] at hg
      rw [Measure.restrict_apply ha, he, hg, Measure.sum_apply _ hb]
      apply tsum_congr
      intro i
      rw [Measure.restrict_apply hb, Measure.restrict_apply hb]
      exact overlap ν c J pos diff change (r i) j (hb.inter (hd i))
        (inter_subset_right.trans (disjointed_le V i)) (inter_subset_left.trans inter_subset_right)
    exact ⟨μ,hμ, fun m hm => Measure.ext_of_iUnion_eq_univ hu fun i =>
      (hm (r i)).trans (hμ (r i)).symm⟩


private theorem map_with_weight {U V : Type*} [MeasurableSpace U] [MeasurableSpace V]
    {m : Measure U} {c : U → V} (hc : AEMeasurable c m)
    {f : V → ℝ≥0∞} (hf : AEMeasurable f (m.map c)) {j : U → ℝ≥0∞}
    (hj : j =ᵐ[m] f ∘ c) : Measure.map c (m.withDensity j) = (m.map c).withDensity f := by
  ext A ha
  have hp := hc.mono_ac (withDensity_absolutelyContinuous m j)
  rw [Measure.map_apply_of_aemeasurable hp ha,
    withDensity_apply₀ _ (hc.nullMeasurableSet_preimage ha), withDensity_apply _ ha,
    Measure.restrict_map_of_aemeasurable hc ha]
  have hh : AEMeasurable f ((m.restrict (c ⁻¹' A)).map c) := by
    rw [← Measure.restrict_map_of_aemeasurable hc ha]
    exact hf.restrict
  rw [lintegral_map' hh hc.restrict]
  exact lintegral_congr_ae (ae_restrict_of_ae hj)

omit [FiniteDimensional ℝ E] [NormedSpace ℝ E] [ν.IsAddHaarMeasure] in
theorem map_patch (μ : Measure X) (i : ι) (he : μ.restrict (c i).source = patch ν c J i) :
    Measure.map (c i) (μ.restrict (c i).source) =
      (ν.restrict (c i).target).withDensity (weight c J i) := by
  have hm := (c i).open_target.measurableSet
  let m := ν.withDensity (weight c J i)
  have hc : AEMeasurable (c i) (μ.restrict (c i).source) :=
    (c i).continuousOn.aemeasurable (c i).open_source.measurableSet
  rw [he] at hc ⊢
  have hf : AEMeasurable (c i).symm (m.restrict (c i).target) :=
    (c i).symm.continuousOn.aemeasurable hm
  change Measure.map (c i) (Measure.map (c i).symm (m.restrict (c i).target)) = _
  have hc' : AEMeasurable (c i) (Measure.map (c i).symm (m.restrict (c i).target)) := hc
  rw [hc'.map_map_of_aemeasurable hf, ← restrict_withDensity hm]
  have h : (c i) ∘ (c i).symm =ᵐ[m.restrict (c i).target] id := by
    filter_upwards [ae_restrict_mem (μ := m) hm] with y hy
    exact (c i).right_inv hy
  rw [Measure.map_congr h, Measure.map_id]

def inverseDensity (μ : Measure X) (i : ι) (he : μ.restrict (c i).source = patch ν c J i)
    (hp : ∀ x, x ∈ (c i).source → 0 < J i x)
    (hc : ContinuousOn (J i) (c i).source) : InverseDensity μ ν (c i) where
  J := J i
  positive := hp
  regular := hc
  pushforward := by
    let m := μ.restrict (c i).source
    let r (z : E) := J i ((c i).symm z)
    let f (z : E) := ENNReal.ofReal (r z)
    have hd : ContinuousOn r (c i).target :=
      hc.comp (c i).symm.continuousOn (fun _ hz => (c i).map_target hz)
    have hpos (z : E) (hz : z ∈ (c i).target) : 0 < r z := hp _ ((c i).map_target hz)
    have hρ : AEMeasurable (weight c J i) (ν.restrict (c i).target) :=
      ENNReal.continuous_ofReal.measurable.comp_aemeasurable
        ((hd.inv₀ (fun z hz => (hpos z hz).ne')).aemeasurable (c i).open_target.measurableSet)
    have hf : AEMeasurable f (ν.restrict (c i).target) :=
      ENNReal.continuous_ofReal.measurable.comp_aemeasurable
        (hd.aemeasurable (c i).open_target.measurableSet)
    have hcc : AEMeasurable (c i) m :=
      (c i).continuousOn.aemeasurable (c i).open_source.measurableSet
    have hmap : m.map (c i) = (ν.restrict (c i).target).withDensity (weight c J i) :=
      map_patch ν c J μ i he
    have hf' : AEMeasurable f (m.map (c i)) := by
      rw [hmap]
      exact hf.mono_ac (withDensity_absolutelyContinuous _ _)
    have hj : (fun s => ENNReal.ofReal (J i s)) =ᵐ[m] f ∘ (c i) := by
      filter_upwards [ae_restrict_mem (μ := μ) (c i).open_source.measurableSet] with s hs
      simp only [Function.comp_apply, f, r, (c i).left_inv hs]
    rw [map_with_weight hcc hf' hj, hmap, ← withDensity_mul₀ hρ hf]
    have h : (weight c J i) * f =ᵐ[ν.restrict (c i).target] 1 := by
      filter_upwards [ae_restrict_mem (μ := ν) (c i).open_target.measurableSet] with z hz
      change ENNReal.ofReal ((r z)⁻¹) * ENNReal.ofReal (r z) = 1
      rw [← ENNReal.ofReal_mul (inv_nonneg.mpr (hpos z hz).le),
        inv_mul_cancel₀ (hpos z hz).ne', ENNReal.ofReal_one]
    rw [withDensity_congr_ae h, withDensity_one]

end Gluing


/-- A positive continuous compatible family of coordinate Jacobians on
a compact space is realized by a single measure, with the exact specified
Jacobians. The atlas may be infinite. -/
theorem exists_measure [CompactSpace X] [FiniteDimensional ℝ E] [ν.IsAddHaarMeasure]
    (cover : ∀ x, ∃ i, x ∈ (c i).source)
    (pos : ∀ i x, x ∈ (c i).source → 0 < J i x)
    (reg : ∀ i, ContinuousOn (J i) (c i).source)
    (diff : ∀ i j x, x ∈ (c i).source → x ∈ (c j).source →
      DifferentiableAt ℝ (c j ∘ (c i).symm) (c i x))
    (change : ∀ i j x, x ∈ (c i).source → x ∈ (c j).source →
      J j x = J i x * |(fderiv ℝ (c j ∘ (c i).symm) (c i x)).det|) :
    ∃ μ : Measure X, ∃ D : ∀ i, InverseDensity μ ν (c i), ∀ i, (D i).J = J i := by
  obtain ⟨μ,hμ,-⟩ := Gluing.existsUnique_restrict ν c J pos diff change cover
  exact ⟨μ, fun i => Gluing.inverseDensity ν c J μ i (hμ i) (pos i) (reg i), fun _ => rfl⟩

end DensityChart
end NonlinearBKNMorphism.Bochner
