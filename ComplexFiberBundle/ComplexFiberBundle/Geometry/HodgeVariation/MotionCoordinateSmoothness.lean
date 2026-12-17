import ComplexFiberBundle.Geometry.HodgeVariation.MotionParameterCharts

noncomputable section
open Filter Topology Set TopologicalSpace
open scoped ContDiff Manifold
namespace ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix.DiskMotion.Cover.Embeddings
open SurfaceMarking SurfaceMarking.MarkedAtlas SurfaceMarking.RadialMark
open DeRhamCharts OrbitDefect OrbitDefect.ProductChart

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ} {X S : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
  [TopologicalSpace S] {ι κ : Type}
  {D : CurveDisks X ι} {M : Cover D (Coord n) κ}
  (T : M.Embeddings) (m : S ≃ₜ X)


theorem total_real :
    letI := T.totalCharts
    IsManifold 𝓘(ℝ,Coord n × ℂ) ∞ (T.base × X) := by
  let _ := T.totalCharts
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨i,rfl⟩ ⟨j,rfl⟩ z hz
  have hi : z ∈ (T.totalChart i).target := hz.1.1
  have hj : (T.totalChart i).symm z ∈ (T.totalChart j).source := hz.1.2
  have ha := T.total_transition i j _ ((T.totalChart i).map_target hi) hj
  rw [(T.totalChart i).right_inv hi] at ha
  exact (ha.contDiffAt.restrict_scalars ℝ).contDiffWithinAt

variable [ChartedSpace ℂ S] (a : ComplexAtlas S) {m : S ≃ₜ X}

theorem reference_real (a : ComplexAtlas S) :
    let _ := smoothCharts S
    IsManifold 𝓘(ℝ,Plane) ∞ S := by
  let _ := smoothCharts S
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨i,rfl⟩ ⟨j,rfl⟩ z hz
  let p := real (chartAt ℂ i)
  let q := real (chartAt ℂ j)
  let x := p.symm z
  have hp : z ∈ p.target := hz.1.1
  have hx : x ∈ (chartAt ℂ i).source := p.map_target hp
  have hx' : x ∈ (chartAt ℂ j).source := hz.1.2
  have hd : ContDiffAt ℝ ∞ (q ∘ p.symm) (p x) :=
    (change_direct hx hx' (a i j x hx hx') (a j i x hx' hx)).smooth
  rw [show p x = z from p.right_inv hp] at hd
  exact hd.contDiffWithinAt

variable (hm : let _ := smoothCharts S; DirectMark (orientation a) m)

include hm in
theorem forward_smooth (b : T.base) (i : κ) (j x : S)
    (hx : x ∈ (T.familyCharts m b i).source) (hj : x ∈ ((surfaceAtlas a).c j).source) :
    ContDiffAt ℝ ∞ (fun z : Coord n × (Fin 2 → ℝ) =>
      T.familyCharts m ((chartAt (Coord n) b).symm z.1) i (((surfaceAtlas a).c j).symm z.2))
      (b.val,(surfaceAtlas a).c j x) := by
  let _ := smoothCharts S
  let _ := T.totalCharts
  let _ := T.total_real
  let _ := reference_real a
  let u := chartAt (Coord n) b
  let r := chartAt Plane j
  let p := (b.val,(surfaceAtlas a).c j x)
  let f (q : Coord n × (Fin 2 → ℝ)) := (u.symm q.1,((surfaceAtlas a).c j).symm q.2)
  have he : f p = (b,x) :=
    Prod.ext (u.left_inv (mem_chart_source _ b)) (((surfaceAtlas a).c j).left_inv hj)
  have hu : ContMDiffAt 𝓘(ℝ,Coord n) 𝓘(ℝ,Coord n) ∞ u.symm p.1 :=
    contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas (chart_mem_atlas _ b))
      (u.map_source (mem_chart_source _ b))
  have hr : ContMDiffAt 𝓘(ℝ,Plane) 𝓘(ℝ,Plane) ∞ r.symm (axes.symm p.2) :=
    contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas (chart_mem_atlas _ j))
      (((surfaceAtlas a).c j).map_source hj)
  have hf : ContMDiffAt 𝓘(ℝ,Coord n × (Fin 2 → ℝ))
      ((𝓘(ℝ,Coord n)).prod 𝓘(ℝ,Plane)) ∞ f p :=
    (hu.comp p (f := Prod.fst) contDiffAt_fst.contMDiffAt).prodMk
      (hr.comp p (f := fun q => axes.symm q.2)
        (axes.symm.contDiff.contDiffAt.comp p contDiffAt_snd).contMDiffAt)
  have ht := (T.total_marking_smooth hm (f p)).comp p hf
  have hm' : (T.marking m (f p).1 (f p).2).val ∈ (T.totalChart i).source := by
    rw [he]
    exact T.total_mem i _ ((T.mark_source m b i x).mp hx)
  have hc : ContMDiffAt 𝓘(ℝ,Coord n × ℂ) 𝓘(ℝ,Coord n × ℂ) ∞
      (T.totalChart i) (T.marking m (f p).1 (f p).2).val :=
    contMDiffAt_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas ⟨i,rfl⟩) hm'
  exact (contMDiffAt_iff_contDiffAt.mp (hc.comp p ht)).snd

include hm in
theorem backward_smooth (b : T.base) (i : κ) (z : ℂ)
    (hz : z ∈ (T.familyCharts m b i).target) :
    Into (surfaceAtlas a) (fun q : Coord n × ℂ =>
      (T.familyCharts m ((chartAt (Coord n) b).symm q.1) i).symm q.2) (b.val,z) := by
  let _ := smoothCharts S
  let _ := T.totalCharts
  let _ := T.total_real
  let _ := reference_real a
  let u := chartAt (Coord n) b
  let p := (b.val,z)
  let f (q : Coord n × ℂ) := (T.familyCharts m (u.symm q.1) i).symm q.2
  have hp : p ∈ (T.totalChart i).target := by
    let x := (T.familyCharts m b i).symm z
    have hx := (T.mark_source m b i x).mp ((T.familyCharts m b i).map_target hz)
    have he : T.totalChart i (T.marking m b x).val = p :=
      (T.total_fiber i b _).trans (Prod.ext rfl ((T.familyCharts m b i).right_inv hz))
    rw [← he]
    exact (T.totalChart i).map_source (T.total_mem _ _ hx)
  have hi : ContMDiffAt 𝓘(ℝ,Coord n × ℂ) 𝓘(ℝ,Coord n × ℂ) ∞
      (T.totalChart i).symm p :=
    contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas ⟨i,rfl⟩) hp
  have hf : ContMDiffAt 𝓘(ℝ,Coord n × ℂ) 𝓘(ℝ,Plane) ∞ f p := by
    apply ((T.total_inverse_smooth hm _).comp p hi).congr_of_eventuallyEq
    have hu : p.1 ∈ u.target := u.map_source (mem_chart_source _ b)
    filter_upwards [(T.totalChart i).open_target.mem_nhds hp,
      continuousAt_fst (u.open_target.mem_nhds hu)] with q hq hv
    have he : (u.symm q.1).val = q.1 := u.right_inv hv
    change m.symm (((T.chart i).symm ((u.symm q.1).val,q.2)).2) = _
    rw [he]
    exact congrArg (fun w => m.symm w.2) (T.total_cancel i hq).symm
  refine ⟨hf.continuousAt,?_⟩
  intro j hj
  have hr : ContMDiffAt 𝓘(ℝ,Plane) 𝓘(ℝ,Plane) ∞ (chartAt Plane j) (f p) :=
    contMDiffAt_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas (chart_mem_atlas _ j)) hj
  exact axes.contDiff.contDiffAt.comp p (contMDiffAt_iff_contDiffAt.mp (hr.comp p hf))

include hm in
theorem marked_coordinates : MarkedCoordinates
    (manifoldBase T.base n) (surfaceAtlas a) (T.familyCharts m) := by
  refine ⟨T.relative m,?_,?_,T.forward_smooth a hm,T.backward_smooth a hm⟩
  · intro i
    simp only [T.mark_source]
    exact (M.op i).preimage (m.continuous.comp continuous_snd)
  · intro i p hp
    have hc : Continuous (fun q : T.base × S => (q.1.val,m q.2)) :=
      (continuous_subtype_val.comp continuous_fst).prodMk (m.continuous.comp continuous_snd)
    have hi := T.mem_chart i p.1 ((T.mark_source m _ _ _).mp hp)
    exact ((T.chart i).continuousAt hi).snd.comp
      (f := fun q : T.base × S => (q.1.val,m q.2)) hc.continuousAt

end ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix.DiskMotion.Cover.Embeddings
end
