import ComplexFiberBundle.Geometry.HodgeVariation.PlotOpenOrbit
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff Interval Classical
open NonlinearHodge.PaperGeometry.MultiComplexRegularity
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts
namespace ComplexFiberBundle.Geometry.HodgeVariation.FinitePlot
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

open ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked.FamilyParam

variable {n : ℕ} {V : Set (Coord n)} {f : Coord n → Coord n}
    {x : Coord n} {Γ : Type} [Group Γ] [Finite Γ]

def LocalHol (F : Coord n → Option ℂ) (x : Coord n) : Prop :=
  ∀ c : ℂ, F x = some c →
    ∃ g : Coord n → ℂ, (∀ᶠ z in 𝓝 x, DifferentiableAt ℂ g z) ∧
      ∀ᶠ y in 𝓝 x, F y = some (g y)

/-- Restrict both source and target to the domain of definition of a
partial observable. This restriction keeps complete orbits. -/
theorem OpenOrbit.partial_descent {a : Γ → Coord n → Coord n} (C : OpenOrbit V f a)
    (hx : x ∈ V) (F : Coord n → Option ℂ)
    (hF : ∀ z ∈ V, LocalHol (F ∘ f) z) : LocalHol F (f x) := by
  intro c hc
  let U := {z ∈ V | ∃ w, F (f z) = some w}
  let u := fun t => (F t).getD 0
  have hu (z : Coord n) (hz : z ∈ U) : DifferentiableAt ℂ (u ∘ f) z ∧
      ∀ᶠ y in 𝓝 z, ∃ w, F (f y) = some w := by
    obtain ⟨w,hw⟩ := hz.2
    obtain ⟨g,dg,eg⟩ := hF z hz.1 w hw
    refine ⟨dg.self_of_nhds.congr_of_eventuallyEq ?_,eg.mono fun y hy => ⟨g y,hy⟩⟩
    filter_upwards [eg] with y hy
    change F (f y) = some (g y) at hy
    simp only [Function.comp_apply,u,hy,Option.getD_some]
  have hop : IsOpen U := isOpen_iff_mem_nhds.mpr fun z hz =>
    (C.op.eventually_mem hz.1).and (hu z hz).2
  have D : OpenOrbit U f a :=
    ⟨hop,fun W hW => C.open_map W (fun _ hy => (hW hy).1),
      fun z hz => C.hol z hz.1,
      fun g z hz => ⟨C.mem g z hz.1,by rw [C.invariant g hz.1]; exact hz.2⟩,
      fun g z hz => C.act g z hz.1,fun z hz => C.identity z hz.1,
      fun g h z hz => C.composition g h z hz.1,fun z hz y hy => C.orbits z hz.1 y hy.1⟩
  have hxu : x ∈ U := ⟨hx,c,hc⟩
  refine ⟨u,open_transfer hop hxu D.open_map ((hop.eventually_mem hxu).mono
    fun _ hz => D.descent hz (fun z hz => (hu z hz).1)),open_transfer hop hxu D.open_map ?_⟩
  filter_upwards [hop.mem_nhds hxu] with y hy
  obtain ⟨d,hd⟩ := hy.2
  simp [u,hd]

theorem express_hol (P : Parameter) (hP : IsOpen P.region)
    (a : P.Pts → Coord n) (ha : ∀ p, ParamAt P a p) (x : Coord P.dim) (hx : x ∈ P.region) :
    DifferentiableAt ℂ (express P a) x := by
  let p : P.Pts := ⟨x,hx⟩
  obtain ⟨g,hg,he⟩ := ha p
  apply hg.self_of_nhds.congr_of_eventuallyEq
  have hn : Subtype.val '' {y : P.Pts | g y.val = a y} ∈ 𝓝 x :=
    hP.isOpenMap_subtype_val.image_mem_nhds he
  filter_upwards [hn] with z hz
  obtain ⟨y,hy,rfl⟩ := hz
  exact (express_eq P a y).trans hy.symm

def ambient (P : Parameter) (F : P.Pts → Option ℂ) (x : Coord P.dim) : Option ℂ :=
  if h : x ∈ P.region then F ⟨x,h⟩ else none

theorem ambient_eq (P : Parameter) (F : P.Pts → Option ℂ) (x : P.Pts) :
    ambient P F x.val = F x := by
  simp only [ambient,dite_eq_left x.property]

theorem ambient_hol (P : Parameter) (hP : IsOpen P.region)
    (F : P.Pts → Option ℂ) (hF : PartialHol P F)
    (W : Set P.Pts) (hW : IsOpen W) (v : Coord P.dim → Option ℂ)
    (he : ∀ p : (paramPart P W hW).Pts, v p.val = F (pin P W hW p))
    (x : Coord P.dim) (hx : x ∈ (paramPart P W hW).region) :
    LocalHol v x := by
  let p : (paramPart P W hW).Pts := ⟨x,hx⟩
  intro c hc
  obtain ⟨g,hg,eg⟩ := hF (pin P W hW p) c ((he p).symm.trans hc)
  refine ⟨g,hg,?_⟩
  have hn : Subtype.val '' {y : P.Pts | F y = some (g y.val)} ∈ 𝓝 x :=
    hP.isOpenMap_subtype_val.image_mem_nhds eg
  have ho : IsOpen (paramPart P W hW).region := hP.isOpenMap_subtype_val _ hW
  filter_upwards [hn,ho.mem_nhds hx] with z hz hz'
  obtain ⟨y,hy,rfl⟩ := hz
  let q : (paramPart P W hW).Pts := ⟨y.val,hz'⟩
  have hid : pin P W hW q = y := Subtype.ext rfl
  exact (he q).trans ((congrArg F hid).trans hy)

end ComplexFiberBundle.Geometry.HodgeVariation.FinitePlot
