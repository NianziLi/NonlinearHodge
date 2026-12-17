import ComplexFiberBundle.Geometry.HodgeVariation.DifferentialFlatFamilies
import ComplexFiberBundle.Analysis.ComplexAnalysis.MultiComplexAnalytic
import ComplexFiberBundle.Cohomology.Dolbeault.DolbeaultKernelCriterion

noncomputable section
open Set Filter Topology
open scoped ContDiff
open NonlinearHodge.PaperGeometry.LocalDolbeault
open NonlinearHodge.PaperGeometry.MultiComplexRegularity
namespace ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.LieCharts

set_option maxHeartbeats 2400000

variable {G : Type*} [Group G] [TopologicalSpace G] (L : LieCharts G)

theorem change_diff (a b : G) {v : Coord L.dim}
    (hv : v ∈ (L.coord a).target) (hb : (L.coord a).symm v ∈ (L.coord b).source) :
    DifferentiableAt ℂ (L.coord b ∘ (L.coord a).symm) v := by
  exact (L.compatible a b).differentiableAt
    (inter_mem ((L.coord a).open_target.mem_nhds hv)
      (((L.coord a).continuousAt_symm hv) ((L.coord b).open_source.mem_nhds hb)))

theorem product_diff (a b c : G) {v w : Coord L.dim}
    (hv : v ∈ (L.coord a).target) (hw : w ∈ (L.coord b).target)
    (hc : (L.coord a).symm v * (L.coord b).symm w ∈ (L.coord c).source) :
    DifferentiableAt ℂ (fun q : Coord L.dim × Coord L.dim =>
      L.coord c ((L.coord a).symm q.1 * (L.coord b).symm q.2)) (v,w) := by
  let g := (L.coord a).symm v
  let k := (L.coord b).symm w
  let f := fun q : Coord L.dim × Coord L.dim =>
    (L.coord g ((L.coord a).symm q.1),L.coord k ((L.coord b).symm q.2))
  have df : DifferentiableAt ℂ f (v,w) :=
    ((L.change_diff a g hv (L.mem g)).comp (v,w) (f := Prod.fst) differentiableAt_fst).prodMk
      ((L.change_diff b k hw (L.mem k)).comp (v,w) (f := Prod.snd) differentiableAt_snd)
  let r := fun q : Coord L.dim × Coord L.dim =>
    L.coord (g*k) ((L.coord g).symm q.1 * (L.coord k).symm q.2)
  have dr : DifferentiableAt ℂ r (f (v,w)) := L.holMul g k
  have hr : r (f (v,w)) = L.coord (g*k) (g*k) := by
    change L.coord (g*k) ((L.coord g).symm (L.coord g g) *
      (L.coord k).symm (L.coord k k)) = _
    rw [(L.coord g).left_inv (L.mem _),(L.coord k).left_inv (L.mem _)]
  have du : DifferentiableAt ℂ (L.coord c ∘ (L.coord (g*k)).symm) (r (f (v,w))) := by
    rw [hr]
    apply L.change_diff _ _ ((L.coord _).map_source (L.mem _))
    rw [(L.coord _).left_inv (L.mem _)]
    exact hc
  let p := fun q : Coord L.dim × Coord L.dim => ((L.coord a).symm q.1,(L.coord b).symm q.2)
  have cp : ContinuousAt p (v,w) :=
    (((L.coord a).continuousAt_symm hv).comp (f := Prod.fst) continuousAt_fst).prodMk
      (((L.coord b).continuousAt_symm hw).comp (f := Prod.snd) continuousAt_snd)
  apply (du.comp (v,w) (dr.comp (v,w) df)).congr_of_eventuallyEq
  filter_upwards [cp.fst ((L.coord g).open_source.mem_nhds (L.mem g)),
    cp.snd ((L.coord k).open_source.mem_nhds (L.mem k)),
    (L.contMul.continuousAt.comp cp) ((L.coord (g*k)).open_source.mem_nhds (L.mem (g*k)))]
    with q h₁ h₂ h₃
  change L.coord c ((p q).1 * (p q).2) = L.coord c ((L.coord (g*k)).symm
    (L.coord (g*k) ((L.coord g).symm (L.coord g (p q).1) *
      (L.coord k).symm (L.coord k (p q).2))))
  rw [(L.coord g).left_inv h₁,(L.coord k).left_inv h₂]
  exact congrArg (L.coord c) ((L.coord (g*k)).left_inv h₃).symm

theorem product_smooth_near :
    ∀ᶠ q in 𝓝 (L.coord 1 1,L.coord 1 1),
      ContDiffAt ℂ ∞ (groupProductInChart (L.coord 1)) q := by
  let e := L.coord 1
  let p := fun q : Coord L.dim × Coord L.dim => (e.symm q.1,e.symm q.2)
  have h : e 1 ∈ e.target := e.map_source (L.mem 1)
  have hp : ContinuousAt p (e 1,e 1) :=
    ((e.continuousAt_symm h).comp (f := Prod.fst) continuousAt_fst).prodMk
      ((e.continuousAt_symm h).comp (f := Prod.snd) continuousAt_snd)
  have hm : (p (e 1,e 1)).1 * (p (e 1,e 1)).2 ∈ e.source := by
    simp only [p,e, (L.coord 1).left_inv (L.mem 1),one_mul]
    exact L.mem 1
  have hd : ∀ᶠ q in 𝓝 (e 1,e 1), DifferentiableAt ℂ (groupProductInChart e) q := by
    filter_upwards [(e.open_target.prod e.open_target).mem_nhds
      (show (e 1,e 1) ∈ e.target ×ˢ e.target from ⟨h,h⟩),
      (L.contMul.continuousAt.comp hp) (e.open_source.mem_nhds hm)] with q hq hq'
    exact L.product_diff 1 1 1 hq.1 hq.2 hq'
  obtain ⟨s,hs,hopen,hmem⟩ := _root_.mem_nhds_iff.mp hd
  have ha := differentiableOn_analyticOnNhd hopen
    (show DifferentiableOn ℂ (groupProductInChart e) s from fun q hq =>
      (show DifferentiableAt ℂ _ q from hs hq).differentiableWithinAt)
  filter_upwards [hopen.mem_nhds hmem] with q hq
  exact (ha q hq).contDiffAt

end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.LieCharts
end
