import ComplexFiberBundle.Geometry.HodgeVariation.PartialHolCenter
import ComplexFiberBundle.Geometry.HodgeVariation.SmoothQuotientAtlas

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

theorem PartialHol.of_all_components {T : Parameter} {n : ℕ}
    {f : T.Pts → Option (Coord n)}
    (h : ∀ l : Coord n →L[ℂ] ℂ, PartialHol T (fun t => (f t).map l)) : PartialHol T f := by
  intro x c hx
  have ha (l : Coord n →L[ℂ] ℂ) := h l x (l c) (by simp only [hx,Option.map_some])
  choose u du eu using ha
  let p : Fin n → Coord n →L[ℂ] ℂ := fun i => ContinuousLinearMap.proj i
  refine ⟨fun t i => u (p i) t,?_,?_⟩
  · filter_upwards [eventually_all.mpr (fun i => du (p i))] with t ht
    exact differentiableAt_pi.mpr ht
  · filter_upwards [eventually_all.mpr (fun i => eu (p i)),eu 0] with t ht ht₀
    cases he : f t with
    | none => simp [he] at ht₀
    | some d =>
      congr 1
      funext i
      have hv := ht i
      rw [he] at hv
      exact Option.some.inj hv

variable {M : Type*} {r : Plots M}

open scoped Classical in
def GeometricChart.coordinates (C : GeometricChart r) (x : M) : Option (Coord C.D.dim) :=
  if h : x ∈ range C.c then some h.choose.val else none

theorem GeometricChart.coord_read (C : GeometricChart r) (x : C.D.Pts) :
    C.coordinates (C.c x) = some x.val := by
  have h : C.c x ∈ range C.c := ⟨x,rfl⟩
  rw [coordinates,dite_eq_left h,C.inj h.choose_spec]

theorem chartPlot_of_scalar_coordinates {T : Parameter} {q : T.Pts → M}
    (hs : ∀ x : T.Pts, ∃ C : GeometricChart r, q x ∈ range C.c ∧
      ∀ l : Coord C.D.dim →L[ℂ] ℂ, PartialHol T (fun t => (C.coordinates (q t)).map l)) :
    ChartPlot r T q ∧ Saturated r T q := by
  classical
  suffices hp : ChartPlot r T q from ⟨hp,hp.saturated⟩
  intro x
  obtain ⟨C,hx,hl⟩ := hs x
  have hd : PartialHol T (C.coordinates ∘ q) := PartialHol.of_all_components hl
  let U := q ⁻¹' range C.c
  have hu : IsOpen U := by
    apply isOpen_iff_mem_nhds.mpr
    intro t ht
    obtain ⟨c,hc⟩ := show q t ∈ range C.c from ht
    obtain ⟨g,_,he⟩ := hd t c.val (by rw [Function.comp_apply,← hc,C.coord_read])
    filter_upwards [he] with y hy
    change C.coordinates (q y) = _ at hy
    by_contra hn
    have hn' : q y ∉ range C.c := hn
    rw [GeometricChart.coordinates,dite_eq_right hn'] at hy
    cases hy
  let B := paramPart T U hu
  let p : B.Pts → T.Pts := pin T U hu
  have hp (y : B.Pts) : q (p y) ∈ range C.c := by
    obtain ⟨t,ht,hy⟩ := y.property
    have hpy : p y = t := Subtype.ext hy.symm
    rw [hpy]
    exact ht
  have ph : ParamHol B T p := by
    constructor
    · have hc' : Continuous (fun y : B.Pts => y.val) := continuous_subtype_val
      exact hc'.subtype_mk (fun y => (p y).property)
    · intro y
      exact ⟨id,Eventually.of_forall (fun _ => differentiableAt_id),
        Eventually.of_forall (fun _ => rfl)⟩
  choose a ha using hp
  have eq (y : B.Pts) : (C.coordinates ∘ q ∘ p) y = some (a y).val := by
    change C.coordinates (q (p y)) = _
    rw [← ha y,C.coord_read]
  refine ⟨U,hu,hx,C,a,?_,ha⟩
  have hparam (y : B.Pts) : ParamAt B (fun z => (a z).val) y := by
    obtain ⟨g,dg,eg⟩ := hd.precomp ph y _ (eq y)
    exact ⟨g,dg,eg.mono (fun t ht => Option.some.inj (ht.symm.trans (eq t)))⟩
  have hcont : Continuous (fun z : B.Pts => (a z).val) := by
    apply continuous_iff_continuousAt.mpr
    intro y
    obtain ⟨g,dg,eg⟩ := hparam y
    have cg : ContinuousAt (fun z : B.Pts => g z.val) y :=
      dg.self_of_nhds.continuousAt.comp continuous_subtype_val.continuousAt
    exact cg.congr eg
  exact ⟨hcont.subtype_mk (fun z => (a z).property),hparam⟩

end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts
end
