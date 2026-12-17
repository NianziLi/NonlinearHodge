import ComplexFiberBundle.Geometry.HodgeVariation.BlockFiberCharts
import ComplexFiberBundle.Geometry.HodgeVariation.UniformMovingCoordinates

open Filter Topology Set TopologicalSpace NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open scoped Manifold ContDiff Classical
noncomputable section
namespace ComplexFiberBundle.Geometry.HodgeVariation.SliceNN
open SurfaceMarking SurfaceMarking.MarkedGluing SurfaceMarking.MarkedAtlas SurfaceMarking.MarkedClassification
open DiskParametrix DiskParametrix.ProductComparison
open OrbitDefect DeRhamCharts

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ} {B : Opens (Coord n)} {S : Type*} [TopologicalSpace S]

def chooseParam (b : B) (u : Coord n) : B := if h : u ∈ B then ⟨u,h⟩ else b

theorem choose_val (b : B) {u : Coord n} (hu : u ∈ B) :
    (chooseParam b u).val = u := by simp [chooseParam,hu]

@[simp] theorem choose_apply (b v : B) : chooseParam b v.val = v :=
  Subtype.ext (choose_val b v.property)

theorem choose_hol (b : B) {u : Coord n} (hu : u ∈ B) :
    ContMDiffAt 𝓘(ℂ,Coord n) 𝓘(ℂ,Coord n) 1 (chooseParam b) u := by
  suffices h : ContMDiffAt 𝓘(ℂ,Coord n) 𝓘(ℂ,Coord n) ∞ (chooseParam b) u from h.of_le (by simp)
  apply (ContMDiffAt.subtypeVal_comp_iff B (chooseParam b) u).mp
  apply contMDiffAt_id.congr_of_eventuallyEq
  filter_upwards [B.isOpen.mem_nhds hu] with v hv
  exact choose_val b hv

theorem choose_smooth (b : B) {u : Coord n} (hu : u ∈ B) :
    ContMDiffAt 𝓘(ℝ,Coord n) 𝓘(ℝ,Coord n) ∞ (chooseParam b) u := by
  apply (ContMDiffAt.subtypeVal_comp_iff B (chooseParam b) u).mp
  apply contMDiffAt_id.congr_of_eventuallyEq
  filter_upwards [B.isOpen.mem_nhds hu] with v hv
  exact choose_val b hv

def chooseMotion (U : Opens B) (t : B) (ht : t ∈ U) (x : Coord n) : U :=
  if h : chooseParam t x ∈ U then ⟨chooseParam t x,h⟩ else ⟨t,ht⟩

theorem chooseMotion_val (U : Opens B) (t : B) (ht : t ∈ U) {x : Coord n}
    (hx : chooseParam t x ∈ U) : (chooseMotion U t ht x).val = chooseParam t x := by
  simp [chooseMotion,hx]

theorem chooseMotion_smooth (U : Opens B) (t : B) (ht : t ∈ U) {x : Coord n}
    (hx : x ∈ B) (hx' : chooseParam t x ∈ U) :
    ContMDiffAt 𝓘(ℝ,Coord n) 𝓘(ℝ,Coord n) ∞ (chooseMotion U t ht) x := by
  apply (ContMDiffAt.subtypeVal_comp_iff U (chooseMotion U t ht) x).mp
  have hs := choose_smooth t hx
  apply hs.congr_of_eventuallyEq
  filter_upwards [hs.continuousAt.eventually (U.isOpen.eventually_mem hx')] with y hy
  exact chooseMotion_val U t ht hy

section
variable [ChartedSpace SurfaceMarking.Plane S] {o : SurfaceOrientation S}

def motionHomeo (a : DirectDiffeo o) : S ≃ₜ S :=
  ⟨a.e,a.smooth.continuous,a.inverse_smooth.continuous⟩

theorem RelativeCharts.hol_in_marking (H : RelativeCharts B S) (h : H.Smooth)
    (hc : ∀ s : S, letI := H.totalCharts
       ContMDiff 𝓘(ℂ,Coord n) 𝓘(ℂ,Coord n × ℂ) 1 (fun z : B => (z,s)))
    (b : B) {f : B × S → ℂ} {u : Coord n} (hu : u ∈ B) {s : S}
    (hd : letI := H.totalCharts
          ∀ᶠ y in 𝓝 (chooseParam b u,s), ContMDiffAt 𝓘(ℂ,Coord n × ℂ) 𝓘(ℂ,ℂ) 1 f y) :
    ContMDiffAt ((𝓘(ℝ,Coord n)).prod (𝓘(ℝ,SurfaceMarking.Plane))) 𝓘(ℝ,ℂ) ∞
      (fun y => f (chooseParam b y.1,y.2)) (u,s) ∧
    DifferentiableAt ℂ (fun t => f (chooseParam b t,s)) u := by
  let _ := H.totalCharts
  let _ := H.total_manifold
  let y := (chooseParam b u,s)
  have hy := H.mem y
  have ne := ((H.E y).symm.continuousAt ((H.E y).map_source hy)).tendsto
  rw [(H.E y).left_inv hy] at ne
  have hf' : ∀ᶠ z in 𝓝 (H.E y y), DifferentiableAt ℂ (f ∘ (H.E y).symm) z := by
    filter_upwards [ne.eventually hd,(H.E y).open_target.eventually_mem ((H.E y).map_source hy)]
      with z hz hz'
    have hs : ContMDiffAt 𝓘(ℂ,Coord n × ℂ) 𝓘(ℂ,Coord n × ℂ) 1 (H.E y).symm z :=
      contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas
        (chart_mem_atlas (Coord n × ℂ) y)) hz'
    exact ((hz.comp z hs).contDiffAt).differentiableAt (by simp)
  have hs := NonlinearHodge.PaperGeometry.MultiComplexRegularity.contDiffAt_of_eventually_differentiableAt hf'
  have hq := (h.1 y y hy)
  have hq' : ContMDiffAt ((𝓘(ℝ,Coord n)).prod (𝓘(ℝ,SurfaceMarking.Plane))) 𝓘(ℝ,ℂ) ∞ f y := by
    apply (hs.contMDiffAt.comp y hq).congr_of_eventuallyEq
    filter_upwards [(H.E y).open_source.eventually_mem hy] with z hz
    simp only [Function.comp_apply,(H.E y).left_inv hz]
  refine ⟨hq'.comp (u,s) (f := fun v => (chooseParam b v.1,v.2)) ?_,?_⟩
  · have hx : ContMDiffAt ((𝓘(ℝ,Coord n)).prod (𝓘(ℝ,SurfaceMarking.Plane))) 𝓘(ℝ,Coord n) ∞ Prod.fst (u,s) := contMDiffAt_fst
    exact ((choose_smooth b hu).comp (u,s) hx).prodMk contMDiffAt_snd
  · exact (((hd.self_of_nhds.comp (f := fun z : B => (z,s)) (chooseParam b u) (hc s _)).comp u (choose_hol b hu)).contDiffAt).differentiableAt (by simp)

end
end ComplexFiberBundle.Geometry.HodgeVariation.SliceNN
end
