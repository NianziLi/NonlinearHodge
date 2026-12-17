import ComplexFiberBundle.Geometry.HodgeVariation.MarkedParameterProduct

noncomputable section
open Set Filter
open scoped Topology ContDiff
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.ProductChart
open BundleTypes
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {S B κ α : Type*} [TopologicalSpace S] [TopologicalSpace B]
    {D : Charts S (Fin 2 → ℝ) κ} {T : Parameter}
    {N : ComplexBase B} {c : B → α → OpenPartialHomeomorph S ℂ} {p : T.Pts → B}


variable (hT : IsOpen T.region) (h : MarkedCoordinates N D c) (hp : N.plots T p)

namespace MarkedCoordinates

include hp h in
theorem marking : Marking T D (fun t => c (p t)) := by
  constructor
  · exact fun t => h.hol.1 (p t)
  · intro i
    exact (h.op i).preimage ((hp.1.comp continuous_snd).prodMk continuous_fst)
  · intro i q hq
    exact (h.cont i (p q.2,q.1) hq).comp
      (f := fun v : S × T.Pts => (p v.2,v.1))
      ((hp.1.comp continuous_snd).prodMk continuous_fst).continuousAt
  · intro t i j x hx hj
    let b := p t
    let k := fun u : Fin 2 → ℝ => (N.c b b,u)
    have hk : ContDiffAt ℝ ∞ k (D.c j x) := contDiffAt_const.prodMk contDiffAt_id
    have hm := (h.smooth b i j x hx hj).comp (f := k) (D.c j x) hk
    simpa only [Function.comp_def,k,(N.c b).left_inv (N.mem b)] using hm

include hp h hT in
theorem joint : ChartsJoint T D (fun t => c (p t)) := by
  intro i q j hq hj
  let a := fun z : (Fin 2 → ℝ) × Coord T.dim => (z.2,z.1)
  have ha : ContDiffAt ℝ ∞ a (D.c j q.1,q.2.val) := contDiffAt_snd.prodMk contDiffAt_fst
  have h' : q.1 ∈ (c (p (ret q.2 q.2.val)) i).source := by rwa [ret_val]
  have hf := pulled_forward hT h hp q.2 i q.2.property h' j hj
  refine ⟨_,hf.comp (f := a) (D.c j q.1,q.2.val) ha,?_⟩
  have hc : ContinuousAt Prod.fst q := continuousAt_fst
  filter_upwards [hc.eventually ((D.c j).open_source.eventually_mem hj)] with v hv
  change c (p v.2) i v.1 = c (p (ret q.2 v.2.val)) i ((D.c j).symm (D.c j v.1))
  rw [ret_val,(D.c j).left_inv hv]

end MarkedCoordinates
end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.ProductChart
end
