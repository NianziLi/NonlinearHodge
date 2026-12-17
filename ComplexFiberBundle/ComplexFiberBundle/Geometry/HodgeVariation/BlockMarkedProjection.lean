import ComplexFiberBundle.Geometry.HodgeVariation.MotionCoordinateSmoothness
import ComplexFiberBundle.Geometry.HodgeVariation.PrincipalFlowDescent

noncomputable section
open Set Filter
open scoped Topology ContDiff Manifold
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts
open ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking
open ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.MarkedAtlas
open ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.RadialMark
open ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix.DiskMotion.Cover.Embeddings
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked.Block
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {n : ℕ} {G E P S ι κ η Z : Type*} [Group G] [TopologicalSpace G]
    [TopologicalSpace P] [TopologicalSpace S] [ChartedSpace ℂ S]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    {H : Charts G Z η} {A : Atlas P E S G ι}
    {U : Set (Coord n)} {c : Coord n → κ → OpenPartialHomeomorph S ℂ}

/-- The projection in each smooth principal chart is smooth for the
plane atlas on the marked reference surface. -/
theorem projection_smooth (a : ComplexAtlas S) (pr : Principal A (surfaceAtlas a) H)
    (i : ι) (p : E) (hp : p ∈ (A.c i).target) :
    let _ := smoothCharts S
    ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,Plane) ∞ (fun x => A.π ((A.c i).symm x)) p := by
  let _ := smoothCharts S
  let _ := reference_real a
  let f := fun x => A.π ((A.c i).symm x)
  let s := f p
  have hs : f p ∈ ((surfaceAtlas a).c s).source := mem_chart_source ℂ s
  have h₁ := pr.projection i s p hp hs
  have h₂ : ContMDiffAt 𝓘(ℝ,Plane) 𝓘(ℝ,Plane) ∞ (chartAt Plane s).symm
      (axes.symm ((surfaceAtlas a).c s (f p))) :=
    contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas (chart_mem_atlas _ s))
      (((surfaceAtlas a).c s).map_source hs)
  have h := h₂.comp p (f := fun x => axes.symm ((surfaceAtlas a).c s (f x)))
    (axes.symm.contDiff.contDiffAt.comp p h₁).contMDiffAt
  have hf : ContinuousAt f p :=
    A.cπ.continuousAt.comp ((A.c i).symm.continuousAt hp)
  apply h.congr_of_eventuallyEq
  filter_upwards [hf.eventually (((surfaceAtlas a).c s).open_source.eventually_mem hs)] with x hx
  exact (((surfaceAtlas a).c s).left_inv hx).symm

/-- Pull a marked family of curve coordinates back along the smooth
principal projection. Holding the bundle coordinate fixed holds its
image fixed, so holomorphic dependence on the parameter is preserved. -/
theorem marked_projection (a : ComplexAtlas S) (pr : Principal A (surfaceAtlas a) H)
    (hc : let _ := smoothCharts S
          ∀ k t, t ∈ U → ∀ s, s ∈ (c t k).source →
            (∀ᶠ y : Coord n × S in 𝓝 (t,s), y.2 ∈ (c y.1 k).source) ∧
            ContMDiffAt ((𝓘(ℝ,Coord n)).prod 𝓘(ℝ,Plane)) 𝓘(ℝ,ℂ) ∞
              (fun y => c y.1 k y.2) (t,s) ∧
            DifferentiableAt ℂ (fun x => c x k s) t) :
    ∀ i k t, t ∈ U → ∀ p ∈ (A.c i).target, A.π ((A.c i).symm p) ∈ (c t k).source →
      (∀ᶠ q : Coord n × E in 𝓝 (t,p), A.π ((A.c i).symm q.2) ∈ (c q.1 k).source) ∧
      ContDiffAt ℝ ∞ (fun q : Coord n × E => c q.1 k (A.π ((A.c i).symm q.2))) (t,p) ∧
      DifferentiableAt ℂ (fun s => c s k (A.π ((A.c i).symm p))) t := by
  let _ := smoothCharts S
  intro i k t ht p hp hj
  let f := fun q : Coord n × E => (q.1,A.π ((A.c i).symm q.2))
  have hf : ContMDiffAt 𝓘(ℝ,Coord n × E) ((𝓘(ℝ,Coord n)).prod 𝓘(ℝ,Plane)) ∞ f (t,p) :=
    contDiffAt_fst.contMDiffAt.prodMk
      ((projection_smooth a pr i p hp).comp (t,p) (f := Prod.snd) contDiffAt_snd.contMDiffAt)
  obtain ⟨ho,hs,hd⟩ := hc k t ht _ hj
  exact ⟨hf.continuousAt.eventually ho,contMDiffAt_iff_contDiffAt.mp
    (hs.comp (t,p) (f := f) hf),hd⟩

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked.Block
end
