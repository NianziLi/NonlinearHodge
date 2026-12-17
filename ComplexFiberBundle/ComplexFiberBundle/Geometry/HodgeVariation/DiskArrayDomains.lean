import ComplexFiberBundle.Geometry.HodgeVariation.UnitSectionOrbit
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

noncomputable section
open Set Filter MeasureTheory TopologicalSpace
open scoped Topology ContDiff ENNReal
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.CompactJet

/-- Lebesgue area transported to the closed chart disk. -/
def area (W : Set ℂ) : Measure W := (volume : Measure ℂ).comap (Subtype.val : W → ℂ)

def DiskArea {W : Set ℂ} (μ : Measure W) : Prop :=
  (∃ x r, 0 < r ∧ W = Metric.closedBall x r) ∧ μ = area W

theorem disk_support (x : ℂ) {r : ℝ} (hr : 0 < r) :
    IsFiniteMeasure (area (Metric.closedBall x r)) ∧
    Measure.IsOpenPosMeasure (area (Metric.closedBall x r)) := by
  let W := Metric.closedBall x r
  have hw : MeasurableSet W := Metric.isClosed_closedBall.measurableSet
  have hm := MeasurableEmbedding.subtype_coe hw
  constructor
  · refine ⟨?_⟩
    rw [area,hm.comap_apply,image_univ,Subtype.range_coe]
    exact (isCompact_closedBall _ _).measure_lt_top
  · refine ⟨?_⟩
    intro U hu hn
    obtain ⟨O,ho,hU⟩ := isOpen_induced_iff.mp hu
    obtain ⟨z,hz⟩ := hn
    have hz' : z.val ∈ O := by rwa [← hU] at hz
    have hz'' : z.val ∈ closure (Metric.ball x r) := by
      rw [closure_ball _ hr.ne']
      exact z.property
    have hne := mem_closure_iff.mp hz'' O ho hz'
    rw [← hU,area,hm.comap_apply,image_preimage_eq_inter_range,Subtype.range_coe]
    have hp := (ho.inter Metric.isOpen_ball).measure_ne_zero volume hne
    exact (hp.bot_lt.trans_le (measure_mono
      (Set.inter_subset_inter_right O Metric.ball_subset_closedBall))).ne'

variable {S ι : Type*} [TopologicalSpace S]

/-- Compact chart domains can be selected with their interiors
covering the whole surface. The measures have full support. -/
theorem compact_domains [CompactSpace S] (j : CurveAtlas S ι) :
    ∃ (k : ℕ) (i : Fin k → ι) (W : Fin k → Set ℂ) (μ : ∀ a, Measure (W a)),
      (∀ a, CompactSpace (W a)) ∧ (∀ a, IsFiniteMeasure (μ a)) ∧
      (∀ a, Measure.IsOpenPosMeasure (μ a)) ∧ (∀ a, DiskArea (μ a)) ∧
      (∀ a, W a ⊆ (j.e (i a)).target) ∧
      ∀ x : S, ∃ a, x ∈ (j.e (i a)).source ∧ j.e (i a) x ∈ interior (W a) := by
  classical
  choose i hi using j.cover
  have h (x : S) := Metric.nhds_basis_closedBall.mem_iff.mp
    ((j.e (i x)).open_target.mem_nhds ((j.e (i x)).map_source (hi x)))
  choose r hr hsub using h
  let W := fun x => Metric.closedBall (j.e (i x) x) (r x)
  let U := fun x => (j.e (i x)).source ∩ (j.e (i x)) ⁻¹' interior (W x)
  have ho (x : S) : IsOpen (U x) :=
    (j.e (i x)).continuousOn.isOpen_inter_preimage (j.e (i x)).open_source isOpen_interior
  have hu : univ ⊆ ⋃ x, U x := fun x _ => mem_iUnion.mpr
    ⟨x,hi x,mem_interior_iff_mem_nhds.mpr (Metric.closedBall_mem_nhds _ (hr x))⟩
  obtain ⟨t,ht⟩ := isCompact_univ.elim_finite_subcover U ho hu
  let e := (Fintype.equivFin t).symm
  let p := fun a => (e a).val
  have hμ (a : Fin (Fintype.card t)) := disk_support (j.e (i (p a)) (p a)) (hr (p a))
  refine ⟨_,fun a => i (p a),fun a => W (p a),fun a => area (W (p a)),
    fun _ => isCompact_iff_compactSpace.mp (isCompact_closedBall _ _),
    fun a => (hμ a).1,fun a => (hμ a).2,
    fun a => ⟨⟨_,_,hr (p a),rfl⟩,rfl⟩,
    fun a => hsub (p a),?_⟩
  intro x
  obtain ⟨y,hy⟩ := mem_iUnion.mp (ht (mem_univ x))
  obtain ⟨hyt,hyu⟩ := mem_iUnion.mp hy
  obtain ⟨a,ha⟩ := e.surjective ⟨y,hyt⟩
  have he : p a = y := congrArg Subtype.val ha
  exact ⟨a,show x ∈ U (p a) by rwa [he]⟩

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.CompactJet
end
