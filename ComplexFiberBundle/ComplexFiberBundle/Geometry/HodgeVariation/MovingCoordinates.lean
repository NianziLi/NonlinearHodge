import ComplexFiberBundle.Geometry.HodgeVariation.MovingFibers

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

namespace Embeddings
variable (T : M.Embeddings)

variable [CompleteSpace B]

theorem adapted_fiberChart (i : κ) (b : T.base) (x : Fiber T.projection b)
    (hi : x.val.2 ∈ M.U i) : Adapted (T.fiberChart i b) x :=
  ⟨hi,T.fiber_transition i (M.pick x.val.2) b x hi (M.pick_mem _),
    T.fiber_transition (M.pick x.val.2) i b x (M.pick_mem _) hi⟩

theorem moving_source (m : S ≃ₜ X) (i : κ) (b : T.base) {x : X} (hx : x ∈ M.U i) :
    ∀ᶠ z : T.base × S in 𝓝 (b,m.symm x),
      Adapted (T.fiberChart i z.1) ((T.curveFamily m z.1).mark z.2) ∧
        ContinuousAt (coordinate (T.curveFamily m) (T.fiberChart i)) z := by
  have hm : Continuous (fun z : T.base × S => (z.1.val,m z.2)) :=
    continuous_fst.subtype_val.prodMk (m.continuous.comp continuous_snd)
  have h : m (m.symm x) ∈ M.U i := by rwa [m.apply_symm_apply]
  filter_upwards [(m.continuous.comp continuous_snd).continuousAt
    (x := (b,m.symm x)) ((M.op i).mem_nhds h)] with z hz
  change m z.2 ∈ M.U i at hz
  refine ⟨T.adapted_fiberChart i z.1 _ hz,?_⟩
  exact (((T.chart i).continuousAt (T.mem_chart i z.1 hz)).comp
    (f := fun y : T.base × S => (y.1.val,m y.2)) hm.continuousAt).snd

theorem moving_target (m : S ≃ₜ X) (i : κ) (b : T.base) {x : X} (hx : x ∈ M.U i) :
    ∀ᶠ z : T.base × ℂ in 𝓝 (b,T.fiberChart i b (T.includeFiber b x)),
      z.2 ∈ (T.fiberChart i z.1).target ∧
        ContinuousAt (MarkedSeparation.lift (T.curveFamily m) (T.fiberChart i)) z := by
  let f : T.base × ℂ → B × ℂ := fun z => (z.1.val,z.2)
  have hf : Continuous f := continuous_fst.subtype_val.prodMk continuous_snd
  have h : f (b,T.fiberChart i b (T.includeFiber b x)) ∈ (T.chart i).target :=
    (T.fiberChart i b).map_source (show T.includeFiber b x ∈ (T.fiberChart i b).source from hx)
  filter_upwards [hf.continuousAt (x := (b,T.fiberChart i b (T.includeFiber b x)))
    ((T.chart i).open_target.mem_nhds h)] with z hz
  refine ⟨hz,?_⟩
  exact m.symm.continuous.continuousAt.comp (f := fun y => ((T.chart i).symm (f y)).2)
    (((T.chart i).continuousAt_symm hz).comp (f := f) hf.continuousAt).snd

theorem moving_charts (m : S ≃ₜ X) : MovingCharts (T.curveFamily m) := by
  intro b s
  let i := M.pick (m s)
  have hi : m s ∈ M.U i := M.pick_mem _
  refine ⟨T.fiberChart i,?_,T.moving_target m i b hi⟩
  have hs := T.moving_source m i b hi
  rw [m.symm_apply_apply] at hs
  exact hs

omit [CompleteSpace B] in
theorem central_forward : HolomorphicMap (T.includeFiber T.origin) := by
  intro x
  let i := M.pick x
  have h : ∀ y : X, T.fiberChart i T.origin (T.includeFiber T.origin y) = D.e (M.index i) y := by
    intro y
    change (T.chart i (0,y)).2 = _
    rw [T.formula]
    simp
  change AnalyticAt ℂ (fun z =>
      T.fiberChart i T.origin (T.includeFiber T.origin ((chartAt ℂ x).symm z))) _
  simp_rw [h]
  exact (D.d (M.index i)).forward x (M.incl i (M.pick_mem x)).1

omit [CompleteSpace B] in
theorem central_inverse : HolomorphicMap (T.includeFiber T.origin).symm := by
  intro y
  let x := y.val.2
  let i := M.pick x
  let e := D.e (M.index i)
  let u := T.fiberChart i T.origin
  have hx : x ∈ M.U i := M.pick_mem x
  have h : ∀ a : Fiber T.projection T.origin, u a = e a.val.2 := by
    intro a
    change (T.chart i (0,a.val.2)).2 = _
    rw [T.formula]
    simp [e]
  change AnalyticAt ℂ (fun z => chartAt ℂ x (u.symm z).val.2) (u y)
  have ha : AnalyticAt ℂ (chartAt ℂ x ∘ e.symm) (u y) := by
    rw [h]
    exact (D.d (M.index i)).inverse x (M.incl i hx).1
  apply ha.congr
  filter_upwards [u.open_target.mem_nhds (u.map_source (show y ∈ u.source from hx))] with z hz
  have he : e (u.symm z).val.2 = z := (h _).symm.trans (u.right_inv hz)
  exact congrArg (chartAt ℂ x) (show e.symm z = (u.symm z).val.2 from
    (congrArg e.symm he.symm).trans (e.left_inv (M.incl i (u.map_target hz)).1))

end Embeddings
end ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix.DiskMotion.Cover
end
