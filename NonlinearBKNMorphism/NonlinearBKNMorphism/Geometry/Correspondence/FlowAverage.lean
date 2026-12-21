import NonlinearBKNMorphism.Geometry.Correspondence.AveragePullback
import NonlinearBKNMorphism.Geometry.Correspondence.CompactFlow
import NonlinearBKNMorphism.Geometry.Correspondence.PathFiberMetric
import Mathlib.MeasureTheory.Measure.Haar.Basic

/-!
# Haar averaging over the real orbit closure

The closure of the real one-parameter subgroup is compact for a velocity
tangent to the compact real form. Its matrix logarithms give the local
ambient parameters used to differentiate the normalized Haar integral.
-/

noncomputable section

namespace NonlinearBKNMorphism.ProjectiveMonodromy

open NonlinearHodge.PaperGeometry NzLean.NonlinearHarmonicMetrics.Definition520
open Filter Set MeasureTheory MeasureTheory.Measure TopologicalSpace
open Coupling Coupling.Global Graphs.Suspension.PathCover
open scoped Manifold ContDiff Topology

universe u

attribute [local instance] realModel realTower realManifold

variable {K : KahlerBase.{u}} (L : ReductiveOfKahlerType K)
local notation "V" => ComplexManifold.model (ReductiveOfKahlerType.Y L)
local notation "Y" => ComplexManifold.carrier (ReductiveOfKahlerType.Y L)
local notation "W" => ReductiveGroup.Lie (ReductiveOfKahlerType.G L)
local notation "J" => 𝓘(ℝ,V)
local notation "P" => (ModelWithCorners.prod 𝓘(ℝ,W) 𝓘(ℝ,V))

theorem param_action_smooth (g : L.G.Points) :
    ContMDiff P J ∞ (fun z : W × Y => L.act (L.G.param g z.1) z.2) := by
  rintro ⟨r,y⟩
  let e := chartAt V y
  let U := (univ : Set W) ×ˢ e.target
  let b := fun z : W × V => L.act (L.G.param g z.1) (e.symm z.2)
  have ho : IsOpen U := isOpen_univ.prod e.open_target
  have hm : Differentiable ℂ (L.G.coord ∘ (fun z : W × V => L.G.param g z.1)) :=
    (L.G.param_diff g).comp differentiable_fst
  have hb : MDifferentiableOn 𝓘(ℂ,W × V) 𝓘(ℂ,V) b U := by
    apply L.act_on_parameters ho hm.differentiableOn (y := fun z => e.symm z.2)
    intro z hz
    have hd := (mdifferentiable_chart (I := 𝓘(ℂ,V)) y).symm.mdifferentiableAt hz.2
    exact (hd.comp z (ContinuousLinearMap.snd ℂ W V).differentiableAt.mdifferentiableAt).mdifferentiableWithinAt
  have hr := Subfibrations.smoothOn_of_complex ho (Subfibrations.holomorphic_smoothOn ho hb)
  have hy : y ∈ e.source := mem_chart_source _ _
  have he := (contMDiffOn_chart (I := J) (x := y) (n := ∞)).contMDiffAt
    (e.open_source.mem_nhds hy)
  have hq : ContMDiffAt P 𝓘(ℝ,W × V) ∞ (fun z : W × Y => (z.1,e z.2)) (r,y) :=
    contMDiffAt_fst.prodMk_space (he.comp (r,y) contMDiffAt_snd)
  have hu : (r,e y) ∈ U := ⟨mem_univ _,e.map_source hy⟩
  apply ((hr.contMDiffAt (ho.mem_nhds hu)).comp (r,y) hq).congr_of_eventuallyEq
  filter_upwards [(isOpen_univ.prod e.open_source).mem_nhds
    (show (r,y) ∈ (univ : Set W) ×ˢ e.source from ⟨mem_univ _,hy⟩)] with t ht
  exact congrArg (L.act (L.G.param g t.1)) (e.left_inv ht.2).symm

theorem matrix_translates {T : Type*} [TopologicalSpace T] (g : T → L.G.Points)
    (hg : Continuous (L.G.coord ∘ g)) : SmoothActionFamily W V (fun t => L.act (g t)) := by
  intro k
  obtain ⟨s,hs,he⟩ := L.G.local_parameter g (x := k) hg.continuousAt
  refine ⟨s,fun z => L.act (L.G.param (g k) z),hs,param_action_smooth L _,?_⟩
  filter_upwards [he] with t ht using congrArg L.act ht.symm

variable (v : L.G.Lie)
local notation "C" => (L.G.flowClosure v : Type)

theorem closure_translates :
    SmoothActionFamily W V (fun k : C => L.act k.val) :=
  matrix_translates L _ (L.G.embedding.continuous.comp continuous_subtype_val)

local instance flowBorelSpace (G : ReductiveGroup) (v : G.Lie) :
    MeasurableSpace (G.flowClosure v) := borel _

local instance flowBorel (G : ReductiveGroup) (v : G.Lie) :
    BorelSpace (G.flowClosure v) := ⟨rfl⟩

variable [CompactSpace (L.G.flowClosure v)]

/-- Haar probability measure on the closure of the real one-parameter group. -/
def flowHaar : Measure C := haarMeasure (⊤ : PositiveCompacts C)

instance flowHaar_probability : IsProbabilityMeasure (flowHaar L v) :=
  ⟨by simpa only [flowHaar,PositiveCompacts.coe_top] using
    (haarMeasure_self (K₀ := (⊤ : PositiveCompacts C)))⟩

instance flowHaar_left : IsMulLeftInvariant (flowHaar L v) := by
  unfold flowHaar
  infer_instance

instance flowHaar_right : IsMulRightInvariant (flowHaar L v) := by
  have : IsMulCommutative C := by
    unfold ReductiveGroup.flowClosure
    infer_instance
  constructor
  intro g
  rw [show (· * g) = (g * ·) from funext fun k => mul_comm' k g]
  exact map_mul_left_eq_self _ g

variable (Ω : Subfibrations.TwoForm L.Y.model L.Y.carrier)

/-- Normalized average of the pullbacks by elements of the real flow closure. -/
def avgTwo : Subfibrations.TwoForm V Y :=
  SmoothActionFamily.average (flowHaar L v) (fun k : C => L.act k.val) Ω

theorem flow_pull_integrable (hs : Subfibrations.SmoothTwo Ω) (y : Y) :
    Integrable (fun k : C => val (Subfibrations.pullTwo V (L.act k.val) Ω) y) (flowHaar L v) :=
  (closure_translates L v).integrable_at hs _ y

theorem avgTwo_apply (hs : Subfibrations.SmoothTwo Ω) (y : Y) (u w : V) :
    val (avgTwo L v Ω) y ![u,w] =
      ∫ k : C, val Ω (L.act k.val y)
        ![D V V (L.act k.val) y u,D V V (L.act k.val) y w] ∂flowHaar L v :=
  (closure_translates L v).average_apply hs _ y u w

section Plots

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : E → L.Y.carrier} {U : Set E} (hs : Subfibrations.SmoothTwo Ω) (ho : IsOpen U)
    (hp : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,L.Y.model) ∞ p U) {x : E} (hx : x ∈ U)

include hs ho hp hx

theorem avgTwo_plot :
    plot (avgTwo L v Ω) p x = ∫ k : C, plot Ω (L.act k.val ∘ p) x ∂flowHaar L v :=
  (closure_translates L v).average_plot hs ho hp _ hx

variable [FiniteDimensional ℝ E]

theorem flow_plot_integrable :
    Integrable (fun k : C => plot Ω (L.act k.val ∘ p) x) (flowHaar L v) :=
  (closure_translates L v).integrable_plot hs ho hp _ hx

theorem avgTwo_plot_extDeriv :
    extDeriv (plot (avgTwo L v Ω) p) x =
      ∫ k : C, extDeriv (plot Ω (L.act k.val ∘ p)) x ∂flowHaar L v :=
  (closure_translates L v).average_plot_extDeriv hs ho hp _ hx

end Plots

theorem avgTwo_smooth (hs : Subfibrations.SmoothTwo Ω) :
    Subfibrations.SmoothTwo (avgTwo L v Ω) :=
  (closure_translates L v).average_smooth hs _

theorem avgTwo_closed (hs : Subfibrations.SmoothTwo Ω) (hc : Subfibrations.ClosedTwo Ω) :
    Subfibrations.ClosedTwo (avgTwo L v Ω) :=
  (closure_translates L v).average_closed hs _ hc

theorem avgTwo_closure_invariant (hs : Subfibrations.SmoothTwo Ω)
    (g : C) (y : Y) (u w : V) :
    val (avgTwo L v Ω) (L.act g.val y)
      ![D V V (L.act g.val) y u,D V V (L.act g.val) y w] =
      val (avgTwo L v Ω) y ![u,w] := by
  apply (closure_translates L v).average_invariant hs (flowHaar L v) _ g y u w
  intro k l
  have m (a b : L.G.Points) : L.act (a * b) = L.act a ∘ L.act b := by
    rw [ReductiveOfKahlerType.act,map_mul]
    rfl
  exact m k.val l.val

theorem avgTwo_invariant (hs : Subfibrations.SmoothTwo Ω)
    (t : ℝ) (y : Y) (u w : V) :
    val (avgTwo L v Ω) (flow L v (t : ℂ) y)
      ![D V V (flow L v (t : ℂ)) y u,D V V (flow L v (t : ℂ)) y w] =
      val (avgTwo L v Ω) y ![u,w] :=
  avgTwo_closure_invariant L v Ω hs ⟨_,L.G.realExp_mem_flowClosure v t⟩ y u w

end NonlinearBKNMorphism.ProjectiveMonodromy
