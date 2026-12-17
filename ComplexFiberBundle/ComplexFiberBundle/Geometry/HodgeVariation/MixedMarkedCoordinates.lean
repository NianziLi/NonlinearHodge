import ComplexFiberBundle.Geometry.HodgeVariation.MarkedParameterTransition

noncomputable section
open Set Filter
open scoped Topology ContDiff
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts

namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.ProductChart.MarkedCoordinates

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {S B κ α β : Type*} [TopologicalSpace S] [TopologicalSpace B]
    {D : Charts S (Fin 2 → ℝ) κ} {N : ComplexBase B}
    {c : B → α → OpenPartialHomeomorph S ℂ}
    {d : B → β → OpenPartialHomeomorph S ℂ}
    (hc : MarkedCoordinates N D c) (hd : MarkedCoordinates N D d)

include hc in
theorem inverse_continuous_mixed (i : α) (y : B × ℂ) (hu : y.2 ∈ (c y.1 i).target) :
    ContinuousAt (fun q : B × ℂ => (c q.1 i).symm q.2) y := by
  let a := N.c y.1
  have he : ContinuousAt a y.1 := a.continuousAt (N.mem y.1)
  have hz : ContinuousAt (fun q : B × ℂ => (a q.1,q.2)) y :=
    (he.comp (f := Prod.fst) continuousAt_fst).prodMk continuousAt_snd
  apply ((hc.inverse y.1 i y.2 hu).1.comp (f := fun q : B × ℂ => (a q.1,q.2)) hz).congr_of_eventuallyEq
  filter_upwards [(show ContinuousAt Prod.fst y from continuousAt_fst).eventually
      (a.open_source.eventually_mem (N.mem y.1))] with q hq
  change (c q.1 i).symm q.2 = (c (a.symm (a q.1)) i).symm q.2
  rw [a.left_inv hq]

include hc hd in
/-- The overlap is open even when the marked charts come from two
different families of complex structures on the same smooth surface. -/
theorem mixed_open (i : α) (j : β) :
    IsOpen {y : B × ℂ | y.2 ∈ (c y.1 i).target ∧
      (c y.1 i).symm y.2 ∈ (d y.1 j).source} := by
  apply isOpen_iff_mem_nhds.mpr
  rintro y ⟨hu,hx⟩
  have hp : ContinuousAt (fun q : B × ℂ => (q.1,(c q.1 i).symm q.2)) y :=
    continuousAt_fst.prodMk (hc.inverse_continuous_mixed i y hu)
  exact ((hc.hol.2.1 i).eventually_mem (show y ∈ {q | q.2 ∈ (c q.1 i).target} from hu)).and
    (hp.eventually ((hd.op j).eventually_mem hx))

include hc hd in
private theorem mixed_center (b : B) (i : α) (j : β) (u : ℂ)
    (hu : u ∈ (c b i).target) (hx : (c b i).symm u ∈ (d b j).source) :
    ContDiffAt ℝ ∞ (fun w : Coord (N.dim b) × ℂ =>
      d ((N.c b).symm w.1) j ((c ((N.c b).symm w.1) i).symm w.2)) (N.c b b,u) := by
  let z := (N.c b b,u)
  let x := (c b i).symm u
  let X := fun q : Coord (N.dim b) × ℂ => (c ((N.c b).symm q.1) i).symm q.2
  have he : X z = x := by simp only [X,z,(N.c b).left_inv (N.mem b),x]
  obtain ⟨k,hk⟩ := D.cover x
  have hk' : X z ∈ (D.c k).source := he.symm ▸ hk
  have h₀ := hc.inverse b i u hu
  let Y := fun q : Coord (N.dim b) × ℂ => (q.1,D.c k (X q))
  let g := fun q : Coord (N.dim b) × (Fin 2 → ℝ) =>
    d ((N.c b).symm q.1) j ((D.c k).symm q.2)
  have hY : ContDiffAt ℝ ∞ Y z := contDiffAt_fst.prodMk (h₀.2 k hk')
  have hg : ContDiffAt ℝ ∞ g (Y z) := by
    change ContDiffAt ℝ ∞ g (N.c b b,D.c k (X z))
    rw [he]
    exact hd.smooth b j k x hx hk
  apply (hg.comp z hY).congr_of_eventuallyEq
  filter_upwards [h₀.1.eventually ((D.c k).open_source.eventually_mem hk')] with q hq
  exact congrArg (d ((N.c b).symm q.1) j) ((D.c k).left_inv hq).symm

include hc hd in
/-- Joint real smoothness of mixed transitions in an arbitrary base chart.
Exchanging the two marked atlases gives the inverse transition. -/
theorem mixed_smooth (b : B) (i : α) (j : β) (z : Coord (N.dim b) × ℂ)
    (hz : z.1 ∈ (N.c b).target)
    (hu : z.2 ∈ (c ((N.c b).symm z.1) i).target)
    (hx : (c ((N.c b).symm z.1) i).symm z.2 ∈ (d ((N.c b).symm z.1) j).source) :
    ContDiffAt ℝ ∞ (fun w : Coord (N.dim b) × ℂ =>
      d ((N.c b).symm w.1) j ((c ((N.c b).symm w.1) i).symm w.2)) z := by
  let t := (N.c b).symm z.1
  let r := N.c t ∘ (N.c b).symm
  have ht : ContinuousAt (N.c b).symm z.1 := (N.c b).symm.continuousAt hz
  have hr : ContDiffAt ℝ ∞ r z.1 := by
    apply NonlinearHodge.PaperGeometry.MultiComplexRegularity.contDiffAt_of_eventually_differentiableAt
    filter_upwards [(N.c b).open_target.eventually_mem hz,
      ht.eventually ((N.c t).open_source.eventually_mem (N.mem t))] with w hw hw'
    exact N.change b t w hw hw'
  let k := fun q : Coord (N.dim b) × ℂ => (r q.1,q.2)
  have hk : ContDiffAt ℝ ∞ k z :=
    (hr.comp (f := Prod.fst) z contDiffAt_fst).prodMk contDiffAt_snd
  apply ((mixed_center hc hd t i j z.2 hu hx).comp (f := k) z hk).congr_of_eventuallyEq
  have hp : ContinuousAt (fun q : Coord (N.dim b) × ℂ => (N.c b).symm q.1) z :=
    ht.comp (f := Prod.fst) continuousAt_fst
  filter_upwards [hp.eventually ((N.c t).open_source.eventually_mem (N.mem t))] with w hw
  exact congrArg (fun a => d a j ((c a i).symm w.2)) ((N.c t).left_inv hw).symm

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.ProductChart.MarkedCoordinates
end