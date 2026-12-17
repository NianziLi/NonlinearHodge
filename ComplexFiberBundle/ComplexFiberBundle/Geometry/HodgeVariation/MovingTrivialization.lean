import ComplexFiberBundle.Geometry.HodgeVariation.MarkedMotion

open Filter Topology Set TopologicalSpace NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open scoped Manifold ContDiff ContinuousMap
noncomputable section
namespace ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix.DiskMotion.Cover
open SurfaceMarking SurfaceMarking.MarkedSeparation SurfaceMarking.MarkedPoints
open SurfaceMarking.MarkedGluing SurfaceMarking.MarkedAtlas

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
  {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
  {ι κ : Type} {D : CurveDisks X ι} {M : Cover D B κ} {S : Type*} [TopologicalSpace S]
  [ChartedSpace SurfaceMarking.Plane S] {o : SurfaceOrientation S} {m : S ≃ₜ X}

set_option maxHeartbeats 2400000

namespace Embeddings
variable (T : M.Embeddings)


/-- Express the reference marking in any of the larger coordinate disks. -/
private theorem reference_smooth (hm : DirectMark o m) (d : LargeCoordinate X)
    (x : S) (hx : m x ∈ d.e.source) :
    ContDiffAt ℝ ∞ (d.e ∘ m ∘ (chartAt SurfaceMarking.Plane x).symm)
      (chartAt SurfaceMarking.Plane x x) := by
  let r := chartAt SurfaceMarking.Plane x
  let h := chartAt ℂ (m x)
  have ha : ContDiffAt ℝ ∞ (h ∘ m ∘ r.symm) (r x) :=
    (contMDiffAt_iff.mp (hm.smooth x)).2.contDiffAt (by
      refine Filter.mem_of_superset Filter.univ_mem ?_
      exact fun z _ => ⟨z,rfl⟩)
  have hr : r.symm (r x) = x := r.left_inv (mem_chart_source SurfaceMarking.Plane x)
  have hb : ContDiffAt ℝ ∞ (d.e ∘ h.symm) ((h ∘ m ∘ r.symm) (r x)) := by
    simp only [Function.comp_apply,hr]
    exact (d.forward (m x) hx).contDiffAt.restrict_scalars ℝ
  apply (hb.comp _ ha).congr_of_eventuallyEq
  have hc : ContinuousAt (m ∘ r.symm) (r x) := m.continuous.continuousAt.comp
    (r.continuousAt_symm (r.map_source (mem_chart_source SurfaceMarking.Plane x)))
  have hi : (m ∘ r.symm) (r x) ∈ h.source := by
    rw [Function.comp_apply,hr]
    exact mem_chart_source ℂ (m x)
  filter_upwards [hc (h.open_source.mem_nhds hi)] with z hz
  exact congrArg d.e (h.left_inv hz).symm

/-- In the total complex chart the two variables enter the motion
together. The open base chart only restricts the first variable. -/
theorem total_marking_smooth (hm : DirectMark o m) :
    letI := T.totalCharts
    ContMDiff ((𝓘(ℝ,B)).prod (𝓘(ℝ,SurfaceMarking.Plane))) 𝓘(ℝ,B × ℂ) ∞
      (fun z : T.base × S => (T.marking m z.1 z.2).val) := by
  let _ := T.totalCharts
  rintro ⟨b,x⟩
  let i := M.pick (m x)
  let d := D.d (M.index i)
  let r := chartAt SurfaceMarking.Plane x
  have hx : m x ∈ d.inner (1/4) := M.incl i (M.pick_mem (m x))
  have h := reference_smooth hm d x hx.1
  let v (z : B × SurfaceMarking.Plane) := (z.1,d.e (m (r.symm z.2)))
  have h2 := h.comp (b.val,r x) (f := fun z : B × SurfaceMarking.Plane => z.2)
    (contDiffAt_snd (𝕜 := ℝ) (n := ∞))
  have hv : ContDiffAt ℝ ∞ v (b.val,r x) := contDiffAt_fst.prodMk h2
  have hf : ContDiffAt ℝ ∞ (M.F i) (v (b.val,r x)) := by
    have he : v (b.val,r x) = (b.val,d.e (m x)) :=
      Prod.ext rfl (congrArg (d.e ∘ m) (r.left_inv (mem_chart_source SurfaceMarking.Plane x)))
    rw [he]
    exact DiskMotion.smooth (M.l i) (M.smooth i _
      (Metric.ball_subset_ball (by norm_num : (1:ℝ)/4 ≤ 1) hx.2)) b.val
  have hs : ContDiffAt ℝ ∞ (fun z : B × SurfaceMarking.Plane =>
      T.totalChart i ((chartAt B b).symm z.1,m (r.symm z.2))) (b.val,r x) := by
    apply (hf.comp _ hv).congr_of_eventuallyEq
    have hb : b.val ∈ (chartAt B b).target :=
      (chartAt B b).map_source (mem_chart_source B b)
    filter_upwards [continuousAt_fst ((chartAt B b).open_target.mem_nhds hb)] with z hz
    have he : ((chartAt B b).symm z.1).val = z.1 := (chartAt B b).right_inv hz
    change T.chart i (((chartAt B b).symm z.1).val,m (r.symm z.2)) = M.F i (v z)
    rw [he,T.formula]
    rfl
  exact contMDiffAt_iff.mpr
    ⟨(T.continuous_marking m).continuousAt,hs.contDiffWithinAt⟩

/-- The inverse in chart coordinates factors through the smooth local
inverse of the full motion on B × ℂ. -/
theorem total_inverse_smooth [CompleteSpace B] (hm : DirectMark o m) :
    letI := T.totalCharts
    ContMDiff 𝓘(ℝ,B × ℂ) 𝓘(ℝ,SurfaceMarking.Plane) ∞
      (fun z : T.base × X => m.symm z.2) := by
  let _ := T.totalCharts
  rintro ⟨b,x⟩
  let i := M.pick x
  let d := D.d (M.index i)
  let q := T.chart i (b.val,x)
  let h := chartAt ℂ x
  let r := chartAt SurfaceMarking.Plane (m.symm x)
  have hx : x ∈ M.U i := M.pick_mem x
  have hd : x ∈ d.e.source := (M.incl i hx).1
  have ha : ContDiffAt ℝ ∞ (r ∘ m.symm ∘ h.symm) (h x) :=
    (contMDiffAt_iff.mp (hm.inverse x)).2.contDiffAt (by
      refine Filter.mem_of_superset Filter.univ_mem ?_
      exact fun z _ => ⟨z,rfl⟩)
  have hb : ContDiffAt ℝ ∞ (h ∘ d.e.symm) (d.e x) :=
    (d.inverse x hd).contDiffAt.restrict_scalars ℝ
  have hc : ContDiffAt ℝ ∞ (r ∘ m.symm ∘ d.e.symm) (d.e x) := by
    have he : ContDiffAt ℝ ∞ (r ∘ m.symm ∘ h.symm) ((h ∘ d.e.symm) (d.e x)) := by
      rw [Function.comp_apply,d.e.left_inv hd]
      exact ha
    apply (he.comp _ hb).congr_of_eventuallyEq
    have hs : d.e.symm (d.e x) ∈ h.source := by
      rw [d.e.left_inv hd]
      exact mem_chart_source ℂ x
    filter_upwards [(d.e.continuousAt_symm (d.e.map_source hd))
      (h.open_source.mem_nhds hs)] with z hz
    exact congrArg (r ∘ m.symm) (h.left_inv hz).symm
  have hi : ContDiffAt ℝ ∞ (T.e i).symm q := T.chart_inverse_smooth i b.property hx
  have he : ((T.e i).symm q).2 = d.e x :=
    congrArg Prod.snd ((T.e i).left_inv (T.point_mem i b.property hx))
  have hr : ContDiffAt ℝ ∞ (r ∘ m.symm ∘ d.e.symm) ((T.e i).symm q).2 := by
    rw [he]
    exact hc
  have hs := hr.comp q (f := fun z => ((T.e i).symm z).2) hi.snd
  exact contMDiffAt_iff.mpr
    ⟨(m.symm.continuous.comp continuous_snd).continuousAt,hs.contDiffWithinAt⟩

theorem total_trivialization [CompleteSpace B] (hm : DirectMark o m) :
    letI := T.totalCharts
    ContMDiff ((𝓘(ℝ,B)).prod (𝓘(ℝ,SurfaceMarking.Plane))) 𝓘(ℝ,B × ℂ) ∞
      (fun z : T.base × S => (T.marking m z.1 z.2).val) ∧
    ContMDiff 𝓘(ℝ,B × ℂ) 𝓘(ℝ,SurfaceMarking.Plane) ∞
      (fun z : T.base × X => m.symm z.2) :=
  ⟨T.total_marking_smooth hm,T.total_inverse_smooth hm⟩

end Embeddings
end ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix.DiskMotion.Cover
end
