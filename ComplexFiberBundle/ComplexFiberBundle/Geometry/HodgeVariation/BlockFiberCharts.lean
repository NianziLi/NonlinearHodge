import ComplexFiberBundle.Geometry.HodgeVariation.RegularTrial

open Filter Topology Set TopologicalSpace NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open scoped Manifold ContDiff ContinuousMap
noncomputable section
namespace ComplexFiberBundle.Geometry.HodgeVariation.SliceNN
open SurfaceMarking SurfaceMarking.MarkedSeparation SurfaceMarking.MarkedPoints
open SurfaceMarking.MarkedGluing SurfaceMarking.MarkedAtlas SurfaceMarking.MarkedClassification
open DiskParametrix

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W]
  {B : Opens W} {S : Type*} [TopologicalSpace S]

set_option maxHeartbeats 2400000

/-- The marking furnished by the fixed differentiable product. -/
def mark (B : Opens W) (S : Type*) [TopologicalSpace S] (b : B) :
    S ≃ₜ Fiber (Prod.fst : B × S → B) b where
  toFun := fun x => ⟨(b,x),rfl⟩
  invFun := fun x => x.val.2
  left_inv := fun _ => rfl
  right_inv := fun x => Subtype.ext (Prod.ext x.property.symm rfl)
  continuous_toFun := (continuous_const.prodMk continuous_id).subtype_mk _
  continuous_invFun := continuous_subtype_val.snd

/-- Relative complex coordinates on an open parameter set times a fixed surface. -/
structure RelativeCharts (B : Opens W) (S : Type*) [TopologicalSpace S] where
  E : B × S → OpenPartialHomeomorph (B × S) (W × ℂ)
  mem : ∀ p, p ∈ (E p).source
  fst : ∀ p x, x ∈ (E p).source → (E p x).1 = x.1.val
  hol : ∀ p q x, x ∈ (E p).source → x ∈ (E q).source →
    AnalyticAt ℂ (E q ∘ (E p).symm) (E p x)

namespace RelativeCharts
variable (H : RelativeCharts B S)

/-- Smooth compatibility in both directions with the original product. -/
def Smooth [ChartedSpace SurfaceMarking.Plane S] : Prop :=
  (∀ p y, y ∈ (H.E p).source →
    ContMDiffAt ((𝓘(ℝ,W)).prod (𝓘(ℝ,SurfaceMarking.Plane))) 𝓘(ℝ,W × ℂ) ∞ (H.E p) y) ∧
  (∀ p z, z ∈ (H.E p).target →
    ContMDiffAt 𝓘(ℝ,W × ℂ) ((𝓘(ℝ,W)).prod (𝓘(ℝ,SurfaceMarking.Plane))) ∞ (H.E p).symm z)

abbrev totalCharts : ChartedSpace (W × ℂ) (B × S) where
  atlas := range H.E
  chartAt := H.E
  mem_chart_source := H.mem
  chart_mem_atlas := fun _ => ⟨_,rfl⟩

theorem total_manifold [CompleteSpace W] :
    letI := H.totalCharts
    IsManifold 𝓘(ℂ,W × ℂ) 1 (B × S) := by
  let _ := H.totalCharts
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨i,rfl⟩ ⟨j,rfl⟩ z hz
  have hi : z ∈ (H.E i).target := hz.1.1
  have hj : (H.E i).symm z ∈ (H.E j).source := hz.1.2
  have ha := H.hol i j _ ((H.E i).map_target hi) hj
  rw [(H.E i).right_inv hi] at ha
  exact ha.contDiffAt.contDiffWithinAt

theorem inv_fst (p : B × S) {z : W × ℂ} (hz : z ∈ (H.E p).target) :
    ((H.E p).symm z).1.val = z.1 :=
  (H.fst p _ ((H.E p).map_target hz)).symm.trans (congrArg Prod.fst ((H.E p).right_inv hz))

theorem projection_holomorphic :
    letI := H.totalCharts
    ContMDiff 𝓘(ℂ,W × ℂ) 𝓘(ℂ,W) 1 (Prod.fst : B × S → B) := by
  let _ := H.totalCharts
  intro q
  have h : ContDiffAt ℂ 1 (fun z => ((H.E q).symm z).1.val) (H.E q q) := by
    apply contDiffAt_fst.congr_of_eventuallyEq
    filter_upwards [(H.E q).open_target.mem_nhds ((H.E q).map_source (H.mem q))] with z hz
    exact H.inv_fst q hz
  exact contMDiffAt_iff.mpr ⟨continuousAt_fst,h.contDiffWithinAt⟩

variable (b : B)

theorem inv_point (p : B × S) {z : ℂ} (hz : (b.val,z) ∈ (H.E p).target) :
    (b,((H.E p).symm (b.val,z)).2) = (H.E p).symm (b.val,z) :=
  Prod.ext (Subtype.ext (H.inv_fst p hz).symm) rfl

theorem pair (p : B × S) {x : Fiber (Prod.fst : B × S → B) b}
    (hx : x.val ∈ (H.E p).source) : (b.val,(H.E p x.val).2) = H.E p x.val :=
  Prod.ext ((H.fst p x.val hx).trans (congrArg Subtype.val x.property)).symm rfl

/-- Restriction of the total coordinates to an actual projection fiber. -/
def fiberChart (p : B × S) :
    OpenPartialHomeomorph (Fiber (Prod.fst : B × S → B) b) ℂ where
  toFun := fun x => (H.E p x.val).2
  invFun := fun z => mark B S b ((H.E p).symm (b.val,z)).2
  source := {x | x.val ∈ (H.E p).source}
  target := {z | (b.val,z) ∈ (H.E p).target}
  map_source' := by
    intro x hx
    change (b.val,(H.E p x.val).2) ∈ (H.E p).target
    rw [H.pair b p (x := x) hx]
    exact (H.E p).map_source hx
  map_target' := by
    intro z hz
    change (b,((H.E p).symm (b.val,z)).2) ∈ (H.E p).source
    rw [H.inv_point b p hz]
    exact (H.E p).map_target hz
  left_inv' := by
    intro x hx
    apply Subtype.ext
    apply Prod.ext x.property.symm
    change ((H.E p).symm (b.val,(H.E p x.val).2)).2 = x.val.2
    rw [H.pair b p (x := x) hx,(H.E p).left_inv hx]
  right_inv' := by
    intro z hz
    change (H.E p (b,((H.E p).symm (b.val,z)).2)).2 = z
    change (b.val,z) ∈ (H.E p).target at hz
    rw [H.inv_point b p hz,(H.E p).right_inv hz]
  continuousOn_toFun := by
    intro x hx
    exact (((H.E p).continuousAt hx).comp continuous_subtype_val.continuousAt).snd.continuousWithinAt
  continuousOn_invFun := by
    intro z hz
    have hc : ContinuousAt (fun w : ℂ => (b.val,w)) z := continuousAt_const.prodMk continuousAt_id
    exact ((mark B S b).continuous.continuousAt.comp
      (((H.E p).continuousAt_symm hz).comp hc).snd).continuousWithinAt
  open_source := (H.E p).open_source.preimage continuous_subtype_val
  open_target := (H.E p).open_target.preimage (continuous_const.prodMk continuous_id)

abbrev fiberCharts : ChartedSpace ℂ (Fiber (Prod.fst : B × S → B) b) where
  atlas := range (H.fiberChart b)
  chartAt := fun x => H.fiberChart b x.val
  mem_chart_source := fun x => H.mem x.val
  chart_mem_atlas := fun _ => ⟨_,rfl⟩

theorem fiber_transition (p q : B × S) (x : Fiber (Prod.fst : B × S → B) b)
    (hp : x.val ∈ (H.E p).source) (hq : x.val ∈ (H.E q).source) :
    AnalyticAt ℂ (H.fiberChart b q ∘ (H.fiberChart b p).symm) (H.fiberChart b p x) := by
  let f := fun z : ℂ => (b.val,z)
  have hf : AnalyticAt ℂ f (H.fiberChart b p x) := analyticAt_const.prod analyticAt_id
  have hg : AnalyticAt ℂ (H.E q ∘ (H.E p).symm) (f (H.fiberChart b p x)) := by
    change AnalyticAt ℂ _ (b.val,(H.E p x.val).2)
    rw [H.pair b p (x := x) hp]
    exact H.hol p q x.val hp hq
  have h : AnalyticAt ℂ (Prod.snd ∘ (H.E q ∘ (H.E p).symm) ∘ f)
      (H.fiberChart b p x) := analyticAt_snd.comp (hg.comp hf)
  apply h.congr
  filter_upwards [(H.fiberChart b p).open_target.mem_nhds
    ((H.fiberChart b p).map_source hp)] with z hz
  exact congrArg (fun v => (H.E q v).2) (H.inv_point b p hz).symm

theorem fiber_atlas :
    letI := H.fiberCharts b
    ComplexAtlas (Fiber (Prod.fst : B × S → B) b) := by
  let _ := H.fiberCharts b
  exact fun x y z hx hy => H.fiber_transition b x.val y.val z hx hy

theorem adapted (p : B × S) (x : Fiber (Prod.fst : B × S → B) b)
    (hx : x.val ∈ (H.E p).source) :
    letI := H.fiberCharts b
    Adapted (H.fiberChart b p) x :=
  ⟨hx,H.fiber_transition b p x.val x hx (H.mem x.val),
    H.fiber_transition b x.val p x (H.mem x.val) hx⟩

end RelativeCharts
end ComplexFiberBundle.Geometry.HodgeVariation.SliceNN
end
