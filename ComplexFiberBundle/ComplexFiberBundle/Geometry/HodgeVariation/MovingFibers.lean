import ComplexFiberBundle.Geometry.HodgeVariation.MovingTangentCharts
import ComplexFiberBundle.Geometry.HodgeVariation.MovingHolomorphicComparisons

open Filter Topology Set TopologicalSpace NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open scoped Manifold ContDiff ContinuousMap
noncomputable section
namespace ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix.DiskMotion.Cover
open SurfaceMarking SurfaceMarking.MarkedSeparation SurfaceMarking.MarkedPoints
open SurfaceMarking.MarkedGluing SurfaceMarking.MarkedAtlas

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
  {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
  {ι κ : Type} {D : CurveDisks X ι} {M : Cover D B κ} {S : Type*} [TopologicalSpace S]

set_option maxHeartbeats 2400000

def pick (M : Cover D B κ) (x : X) := (M.all x).choose

theorem pick_mem (M : Cover D B κ) (x : X) : x ∈ M.U (M.pick x) := (M.all x).choose_spec

namespace Embeddings
variable (T : M.Embeddings)

def base : Opens B := ⟨T.V,T.op⟩

def origin : T.base := ⟨0,T.zero⟩

def projection : T.base × X → T.base := Prod.fst

def includeFiber (b : T.base) : X ≃ₜ Fiber T.projection b where
  toFun := fun x => ⟨(b,x),rfl⟩
  invFun := fun x => x.val.2
  left_inv := fun _ => rfl
  right_inv := fun x => Subtype.ext (Prod.ext x.property.symm rfl)
  continuous_toFun := (continuous_const.prodMk continuous_id).subtype_mk _
  continuous_invFun := continuous_subtype_val.snd

theorem chart_fst (i : κ) (q : B × X) : (T.chart i q).1 = q.1 := by
  rw [← Prod.eta q,T.formula]

theorem chart_pair (i : κ) (b : B) (x : X) :
    (b,(T.chart i (b,x)).2) = T.chart i (b,x) :=
  Prod.ext (T.chart_fst i (b,x)).symm rfl

theorem inv_fst (i : κ) {q : B × ℂ} (hq : q ∈ (T.chart i).target) :
    ((T.chart i).symm q).1 = q.1 := by
  rw [← T.chart_fst i ((T.chart i).symm q),(T.chart i).right_inv hq]

theorem inv_pair (i : κ) {b : B} {z : ℂ} (hz : (b,z) ∈ (T.chart i).target) :
    (b,((T.chart i).symm (b,z)).2) = (T.chart i).symm (b,z) :=
  Prod.ext (T.inv_fst i hz).symm rfl

theorem mem_chart (i : κ) (b : T.base) {x : X} (hx : x ∈ M.U i) :
    (b.val,x) ∈ (T.chart i).source := by
  rw [T.source_eq]
  exact ⟨b.property,hx⟩

/-- Relative coordinates restricted to the actual level set of the projection. -/
def fiberChart (i : κ) (b : T.base) : OpenPartialHomeomorph (Fiber T.projection b) ℂ where
  toFun := fun x => (T.chart i (b.val,x.val.2)).2
  invFun := fun z => T.includeFiber b ((T.chart i).symm (b.val,z)).2
  source := {x | x.val.2 ∈ M.U i}
  target := {z | (b.val,z) ∈ (T.chart i).target}
  map_source' := by
    intro x hx
    change (b.val,(T.chart i (b.val,x.val.2)).2) ∈ (T.chart i).target
    rw [T.chart_pair]
    exact (T.chart i).map_source (T.mem_chart i b hx)
  map_target' := by
    intro z hz
    have h := (T.chart i).map_target (show (b.val,z) ∈ (T.chart i).target from hz)
    rw [T.source_eq] at h
    exact h.2
  left_inv' := by
    intro x hx
    apply Subtype.ext
    apply Prod.ext x.property.symm
    change ((T.chart i).symm (b.val,(T.chart i (b.val,x.val.2)).2)).2 = x.val.2
    rw [T.chart_pair,(T.chart i).left_inv (T.mem_chart i b hx)]
  right_inv' := by
    intro z hz
    change (T.chart i (b.val,((T.chart i).symm (b.val,z)).2)).2 = z
    change (b.val,z) ∈ (T.chart i).target at hz
    rw [T.inv_pair i hz,(T.chart i).right_inv hz]
  continuousOn_toFun := by
    intro x hx
    have hc : ContinuousAt (fun y : Fiber T.projection b => (b.val,y.val.2)) x :=
      continuousAt_const.prodMk continuous_subtype_val.snd.continuousAt
    exact (((T.chart i).continuousAt (T.mem_chart i b (x := x.val.2) hx)).comp
      (f := fun y : Fiber T.projection b => (b.val,y.val.2)) hc).snd.continuousWithinAt
  continuousOn_invFun := by
    intro z hz
    have hc : ContinuousAt (fun w : ℂ => (b.val,w)) z := continuousAt_const.prodMk continuousAt_id
    exact ((T.includeFiber b).continuous.continuousAt.comp
      (((T.chart i).continuousAt_symm hz).comp hc).snd).continuousWithinAt
  open_source := (M.op i).preimage continuous_subtype_val.snd
  open_target := (T.chart i).open_target.preimage (continuous_const.prodMk continuous_id)

instance fiberCharts (b : T.base) : ChartedSpace ℂ (Fiber T.projection b) where
  atlas := range fun i => T.fiberChart i b
  chartAt := fun x => T.fiberChart (M.pick x.val.2) b
  mem_chart_source := fun x => M.pick_mem x.val.2
  chart_mem_atlas := fun _ => ⟨_,rfl⟩

variable [CompleteSpace B]

theorem fiber_transition (i j : κ) (b : T.base) (x : Fiber T.projection b)
    (hi : x.val.2 ∈ M.U i) (hj : x.val.2 ∈ M.U j) :
    AnalyticAt ℂ (T.fiberChart j b ∘ (T.fiberChart i b).symm) (T.fiberChart i b x) := by
  let f := fun z : ℂ => (b.val,z)
  have hf : AnalyticAt ℂ f (T.fiberChart i b x) := analyticAt_const.prod analyticAt_id
  have hg : AnalyticAt ℂ (T.chart j ∘ (T.chart i).symm) (f (T.fiberChart i b x)) := by
    change AnalyticAt ℂ _ (b.val,(T.chart i (b.val,x.val.2)).2)
    rw [T.chart_pair]
    exact T.analytic_transition i j b.property hi hj
  have h : AnalyticAt ℂ (Prod.snd ∘ (T.chart j ∘ (T.chart i).symm) ∘ f)
      (T.fiberChart i b x) := analyticAt_snd.comp (hg.comp hf)
  apply h.congr
  filter_upwards [(T.fiberChart i b).open_target.mem_nhds
    ((T.fiberChart i b).map_source (show x ∈ (T.fiberChart i b).source from hi))] with z hz
  change (T.chart j ((T.chart i).symm (b.val,z))).2 =
    (T.chart j (b.val,((T.chart i).symm (b.val,z)).2)).2
  rw [T.inv_pair i (show (b.val,z) ∈ (T.chart i).target from hz)]

theorem fiber_analytic (b : T.base) : ComplexAtlas (Fiber T.projection b) := by
  intro i j x hi hj
  exact T.fiber_transition (M.pick i.val.2) (M.pick j.val.2) b x hi hj

def curveFamily (m : S ≃ₜ X) : T.base → Curve S :=
  curve T.fiber_analytic fun b => m.trans (T.includeFiber b)

end Embeddings
end ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix.DiskMotion.Cover
end
