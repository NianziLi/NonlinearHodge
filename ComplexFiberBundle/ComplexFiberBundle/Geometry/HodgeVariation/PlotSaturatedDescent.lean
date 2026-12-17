import ComplexFiberBundle.Geometry.HodgeVariation.PlotChartDescent
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff Interval Classical
open NonlinearHodge.PaperGeometry.MultiComplexRegularity
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts
namespace ComplexFiberBundle.Geometry.HodgeVariation.FinitePlot
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

open ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked.FamilyParam

variable {X : Type*} {r : Plots X}

theorem pin_eventually {T : Parameter} {W : Set T.Pts} {hW : IsOpen W}
    {t : T.Pts} (ht : t ∈ W) {p : T.Pts → Prop}
    (he : ∀ᶠ y in 𝓝 (⟨t.val,t,ht,rfl⟩ : (paramPart T W hW).Pts),
      p (pin T W hW y)) : ∀ᶠ y in 𝓝 t, p y := by
  let y₀ : (paramPart T W hW).Pts := ⟨t.val,t,ht,rfl⟩
  have he' : {z : (paramPart T W hW).Pts | p (pin T W hW z)} ∈
      Filter.comap Subtype.val (𝓝 y₀.val) := by
    exact (nhds_subtype (paramPart T W hW).region y₀) ▸
      (show {z : (paramPart T W hW).Pts | p (pin T W hW z)} ∈ 𝓝 y₀ from he)
  obtain ⟨S,hS,hS'⟩ := Filter.mem_comap.mp he'
  have hS'' : ∀ᶠ z in 𝓝 t.val, z ∈ S := hS
  filter_upwards [hW.mem_nhds ht,continuous_subtype_val.continuousAt.eventually hS''] with z hz hz'
  let y : (paramPart T W hW).Pts := ⟨z.val,z,hz,rfl⟩
  exact hS' (show y ∈ Subtype.val ⁻¹' S from hz')

/-- Checking actual families with open parameters implies the same test
on arbitrary reduced parameters of the saturated coarse space, pointwise
on the common chart locus. -/
theorem saturated_descent (hr : ParamStable r) (F : X → Option ℂ)
    (hF : ∀ P : Parameter, IsOpen P.region → ∀ q : P.Pts → X, r P q → PartialHol P (F ∘ q))
    {T : Parameter} {q : T.Pts → X} (hq : Saturated r T q)
    (hG : ∀ t : T.Pts, ∃ C : GeometricChart r, q t ∈ range C.c)
    (hO : ∀ t : T.Pts, ∃ (n : ℕ) (O : OrbitChart r n), q t ∈ range O.w) :
    PartialHol T (F ∘ q) := by
  intro t c hc
  obtain ⟨C,hC⟩ := hG t
  obtain ⟨n,O,hO'⟩ := hO t
  let W := q ⁻¹' range C.c
  have hW : IsOpen W := saturated_preimage_open C.open_range hq
  let P := paramPart T W hW
  let y : P.Pts := ⟨t.val,t,hC,rfl⟩
  obtain ⟨a,ha,he⟩ := C.inverse_on_plot hr hq
  have hy : C.c (a y) = q t := he y
  have hz : C.c (a y) ∈ range O.w := hy.symm ▸ hO'
  have hcy : ambient C.D (F ∘ C.c) (a y).val = some c :=
    (ambient_eq C.D (F ∘ C.c) _).trans ((congrArg F hy).trans hc)
  obtain ⟨g,hg,eg⟩ := chart_descent_at C hr F hF (a y) O hz c hcy
  obtain ⟨l,hl,el⟩ := ha.2 y
  have hg' : ∀ᶠ z in 𝓝 (l y.val), DifferentiableAt ℂ g z := by
    rw [el.self_of_nhds]
    exact hg
  refine ⟨g ∘ l,?_,pin_eventually (hW := hW) (t := t) hC ?_⟩
  · filter_upwards [hl,hl.self_of_nhds.continuousAt.eventually hg'] with z hz hz'
    exact hz'.comp _ hz
  · have hu : Continuous (fun z : P.Pts => (a z).val) := continuous_subtype_val.comp ha.1
    filter_upwards [el,hu.continuousAt.eventually eg] with z hz hz'
    change F (q (pin T W hW z)) = some (g (l z.val))
    rw [← he z,hz]
    exact (ambient_eq C.D (F ∘ C.c) _).symm.trans hz'

end ComplexFiberBundle.Geometry.HodgeVariation.FinitePlot
