import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import NonlinearBKNMorphism.Analysis.ChernLu.HalfPlaneTriangle
import NonlinearBKNMorphism.Analysis.Bochner.MetricCharts

/-!
# Hyperbolic area of a triangle in a surface chart

A chart is required to pull the metric back to the upper half-plane
metric on the triangle. Its volume is then computed from the Gram
determinant without a prescribed measure transport identity.
-/

noncomputable section
namespace NonlinearBKNMorphism.ChernLu.Normal.HalfPlane

open Real Filter Set MeasureTheory Bochner
open scoped Topology Manifold ContDiff
open private restrict_volume_chart localJac
  from NonlinearBKNMorphism.Analysis.Bochner.MetricCharts

section Plane

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]

def planeBasis : Module.Basis (Fin 2) ℝ (ℝ × ℝ) :=
  let f := (OrthonormalBasis.singleton (Fin 1) ℝ).toBasis
  (f.prod f).reindex finSumFinEquiv

theorem planeBasis_haar : planeBasis.addHaar = volume.prod volume := by
  unfold planeBasis
  dsimp only
  rw [Module.Basis.addHaar_reindex,Module.Basis.prod_addHaar]
  have he : (OrthonormalBasis.singleton (Fin 1) ℝ).toBasis.addHaar = volume :=
    OrthonormalBasis.addHaar_eq_volume _
  rw [he]

def mappedBasis (e : (ℝ × ℝ) ≃L[ℝ] B) : Module.Basis (Fin 2) ℝ B :=
  planeBasis.map e.toLinearEquiv

theorem mappedBasis_haar [FiniteDimensional ℝ B] [MeasurableSpace B] [BorelSpace B] (e : (ℝ × ℝ) ≃L[ℝ] B) :
    (mappedBasis e).addHaar = (volume.prod volume).map e := by
  rw [← planeBasis_haar,Module.Basis.map_addHaar]
  rfl

end Plane

variable {B S : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [TopologicalSpace S] [ChartedSpace B S] [IsManifold 𝓘(ℝ,B) ∞ S]

structure Tile (g : MetricTensor B S) where
  T : Triangle
  c : OpenPartialHomeomorph S B
  e : (ℝ × ℝ) ≃L[ℝ] B
  forward : ContMDiffOn 𝓘(ℝ,B) 𝓘(ℝ,B) ∞ c c.source
  back : ContMDiffOn 𝓘(ℝ,B) 𝓘(ℝ,B) ∞ c.symm c.target
  valid : e '' T.inside ⊆ c.target
  metric : ∀ p ∈ T.inside,
    LinearMap.BilinForm.toMatrix (mappedBasis e) (g.chartGram c (c.symm (e p))) =
      !![Triangle.density p,0;0,Triangle.density p]

namespace Tile

variable {g : MetricTensor B S} (A : Tile g)

def region := A.c.source ∩ A.c ⁻¹' (A.e '' A.T.inside)

theorem region_open : IsOpen A.region := by
  apply isOpen_iff_mem_nhds.mpr
  intro s hs
  have ho : IsOpen (A.e '' A.T.inside) := A.e.toHomeomorph.isOpenMap _ A.T.open_inside
  exact inter_mem (A.c.open_source.mem_nhds hs.1)
    ((A.c.continuousAt hs.1).preimage_mem_nhds (ho.mem_nhds hs.2))

theorem image_region : A.c '' A.region = A.e '' A.T.inside := by
  refine Subset.antisymm (image_subset_iff.mpr inter_subset_right) ?_
  intro z hz
  have ht := A.valid hz
  refine ⟨A.c.symm z,⟨A.c.map_target ht,?_⟩,A.c.right_inv ht⟩
  change A.c (A.c.symm z) ∈ A.e '' A.T.inside
  rwa [A.c.right_inv ht]

theorem chart_density {p : ℝ × ℝ} (hp : p ∈ A.T.inside) :
    g.chartDensity (mappedBasis A.e) 1 A.c (A.c.symm (A.e p)) = Triangle.density p := by
  have hn : 0 ≤ Triangle.density p := inv_nonneg.mpr (sq_nonneg _)
  rw [MetricTensor.chartDensity,A.metric p hp,Matrix.det_fin_two_of]
  rw [zero_mul,sub_zero,Nat.factorial_one,Nat.cast_one,one_mul,← sq,
    abs_of_nonneg (sq_nonneg (Triangle.density p)),Real.sqrt_sq hn]

variable [FiniteDimensional ℝ B] [MeasurableSpace B] [BorelSpace B]
    [MeasurableSpace S] [BorelSpace S] [SecondCountableTopology S]

theorem volume_chart {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℝ B)
    {U : Set S} (hu : MeasurableSet U) (hs : U ⊆ A.c.source) :
    g.volume b 1 U = ∫⁻ p in A.e ⁻¹' (A.c '' U), ENNReal.ofReal
      (g.chartDensity (mappedBasis A.e) 1 A.c (A.c.symm (A.e p))) ∂volume.prod volume := by
  have hres : g.volume (mappedBasis A.e) 1 U =
      ((g.volume (mappedBasis A.e) 1).restrict A.c.source) U := by
    rw [Measure.restrict_apply hu,inter_eq_self_of_subset_left hs]
  rw [MetricTensor.volume_basis g b 1 (mappedBasis A.e),hres,
    restrict_volume_chart g (mappedBasis A.e) 1 A.c A.forward A.back,
    DensityChart.Gluing.patch_image (mappedBasis A.e).addHaar (fun _ : Unit => A.c)
      (localJac g (mappedBasis A.e) 1 A.c) () hu hs]
  change (∫⁻ z in A.c '' U, ENNReal.ofReal
    (((g.chartDensity (mappedBasis A.e) 1 A.c (A.c.symm z))⁻¹)⁻¹)
    ∂(mappedBasis A.e).addHaar) = _
  have hm : MeasurableEmbedding A.e := A.e.toHomeomorph.measurableEmbedding
  simp only [inv_inv]
  rw [mappedBasis_haar, hm.restrict_map, hm.lintegral_map]

theorem measure_region {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℝ B) :
    (g.volume b 1).real A.region = π - ∑ i, A.T.angle i := by
  have hn : 0 ≤ᵐ[(volume.prod volume).restrict A.T.inside] Triangle.density :=
    Filter.Eventually.of_forall fun p => inv_nonneg.mpr (sq_nonneg _)
  rw [Measure.real,A.volume_chart b A.region_open.measurableSet inter_subset_left,
    A.image_region,Set.preimage_image_eq _ A.e.injective, ← A.T.area,
    integral_eq_lintegral_of_nonneg_ae hn A.T.integrable.aestronglyMeasurable]
  congr 1
  refine setLIntegral_congr_fun A.T.open_inside.measurableSet ?_
  intro p hp
  exact congrArg ENNReal.ofReal (A.chart_density hp)


theorem boundary_null (T : Triangle) :
    (volume.prod volume) (T.closed \ T.inside) = 0 := by
  apply Measure.measure_prod_null_of_ae_null
    (T.compact_closed.measurableSet.diff T.open_inside.measurableSet)
  have hd (a : ℝ) : ∀ᵐ x : ℝ, x ≠ a := by
    rw [ae_iff]
    simp
  filter_upwards [hd T.a,hd T.b] with x hx hy
  change volume (Prod.mk x ⁻¹' (T.closed \ T.inside)) = 0
  apply measure_mono_null (t := ({T.lower.height x,T.upper.height x} : Set ℝ))
  · intro y h
    have ha : x ∈ Ioo T.a T.b := ⟨lt_of_le_of_ne h.1.1.1 hx.symm,lt_of_le_of_ne h.1.1.2 hy⟩
    rcases eq_or_lt_of_le h.1.2.1 with e|hl
    · exact Or.inl e.symm
    rcases eq_or_lt_of_le h.1.2.2 with e|hu
    · exact Or.inr e
    exact (h.2 ⟨ha,hl,hu⟩).elim
  · exact ((Set.finite_singleton _).insert _).measure_zero _

def closedRegion := A.c.source ∩ A.c ⁻¹' (A.e '' A.T.closed)

omit [FiniteDimensional ℝ B] [MeasurableSpace B] [BorelSpace B] [SecondCountableTopology S] in
theorem closedRegion_measurable : MeasurableSet A.closedRegion := by
  have hm : IsClosed (A.e '' A.T.closed) := (A.T.compact_closed.image A.e.continuous).isClosed
  let U := A.c.source ∩ A.c ⁻¹' (A.e '' A.T.closed)ᶜ
  have ho : IsOpen U := by
    apply isOpen_iff_mem_nhds.mpr
    intro s hs
    exact inter_mem (A.c.open_source.mem_nhds hs.1)
      ((A.c.continuousAt hs.1).preimage_mem_nhds (hm.isOpen_compl.mem_nhds hs.2))
  have h : A.closedRegion = A.c.source \ U := by
    unfold closedRegion U
    ext s
    simp only [mem_inter_iff,Set.mem_sdiff,mem_preimage,mem_compl_iff]
    tauto
  rw [h]
  exact A.c.open_source.measurableSet.diff ho.measurableSet

theorem frontier_null {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℝ B) :
    g.volume b 1 (A.closedRegion \ A.region) = 0 := by
  rw [A.volume_chart b (A.closedRegion_measurable.diff A.region_open.measurableSet)
    (fun _ h => h.1.1)]
  have hs : A.e ⁻¹' (A.c '' (A.closedRegion \ A.region)) ⊆ A.T.closed \ A.T.inside := by
    rintro p ⟨x,hx,hp⟩
    have he : A.e p ∈ A.e '' A.T.closed := hp ▸ (show A.c x ∈ _ from hx.1.2)
    obtain ⟨q,hq,h⟩ := he
    have hm := A.e.injective h
    refine ⟨hm ▸ hq,fun hi => ?_⟩
    exact hx.2 ⟨hx.1.1,⟨p,hi,hp.symm⟩⟩
  rw [Measure.restrict_eq_zero.mpr (measure_mono_null hs (boundary_null A.T))]
  simp

end Tile
end NonlinearBKNMorphism.ChernLu.Normal.HalfPlane
