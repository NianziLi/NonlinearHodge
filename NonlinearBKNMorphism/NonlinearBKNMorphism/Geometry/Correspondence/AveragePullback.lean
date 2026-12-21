import NonlinearBKNMorphism.Geometry.Correspondence.CompactIntegration
import NonlinearBKNMorphism.Geometry.Coupling.GlobalMinimal
import Mathlib.MeasureTheory.Group.Integral

/-!
# Averaging pullbacks of smooth closed two-forms

A family of maps has a local extension in its compact parameter, with
smooth dependence on that extended parameter and on the source. Pulling
back along a plot and then averaging is the same as averaging first.
-/

noncomputable section

namespace NonlinearBKNMorphism.ProjectiveMonodromy

open MeasureTheory Filter Set Coupling Coupling.Global
open scoped Manifold ContDiff Topology

variable {K : Type*} [TopologicalSpace K]
    {W E V : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace V Y]

/-- A family of self-maps admitting smooth ambient extensions near each
parameter. There is no manifold structure on the parameter set. -/
def SmoothActionFamily (W V : Type*) [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [ChartedSpace V Y]
    (a : K → Y → Y) : Prop :=
  ∀ k : K, ∃ (s : K → W) (b : W → Y → Y), ContinuousAt s k ∧
    ContMDiff (𝓘(ℝ,W).prod 𝓘(ℝ,V)) 𝓘(ℝ,V) ∞ b.uncurry ∧
    ∀ᶠ l in 𝓝 k, a l = b (s l)

namespace SmoothActionFamily

variable {a : K → Y → Y} (ha : SmoothActionFamily W V a)
    {Ω : Subfibrations.TwoForm V Y} (hs : Subfibrations.SmoothTwo Ω)

include ha in
theorem slice (k : K) : ContMDiff 𝓘(ℝ,V) 𝓘(ℝ,V) ∞ (a k) := by
  obtain ⟨s,b,_,hb,he⟩ := ha k
  rw [he.self_of_nhds]
  exact hb.comp ((contMDiff_const (c := s k)).prodMk contMDiff_id)

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ W]
    {p : E → Y} {U : Set E} (ho : IsOpen U)
    (hp : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,V) ∞ p U)

include ha hs ho hp in
theorem translates : SmoothFamily W U (fun x k => plot Ω (a k ∘ p) x) := by
  intro k
  obtain ⟨s,b,hs',hb,he⟩ := ha k
  let q (z : E × W) := b z.2 (p z.1)
  have hq : ContMDiffOn 𝓘(ℝ,E × W) 𝓘(ℝ,V) ∞ q (U ×ˢ univ) := by
    have h₁ : ContMDiffOn 𝓘(ℝ,E × W) 𝓘(ℝ,E) ∞ Prod.fst (U ×ˢ (univ : Set W)) :=
      contDiff_fst.contMDiff.contMDiffOn
    have h₂ : ContMDiffOn 𝓘(ℝ,E × W) 𝓘(ℝ,W) ∞ Prod.snd (U ×ˢ (univ : Set W)) :=
      contDiff_snd.contMDiff.contMDiffOn
    exact hb.comp_contMDiffOn (h₂.prodMk (hp.comp h₁ (fun _ hz => hz.1)))
  let i := ContinuousLinearMap.inl ℝ E W
  let T := ContinuousAlternatingMap.compContinuousLinearMapCLM (ι := Fin 2) (F := ℝ) i
  have hreg := (regularity_plot hs (ho.prod isOpen_univ) hq).1
  refine ⟨s,fun x z => T (plot Ω q (x,z)),hs',T.contDiff.comp_contDiffOn hreg,?_⟩
  filter_upwards [he] with l hl x hx
  rw [hl]
  have hi : HasFDerivAt (fun y : E => (y,s l)) i x :=
    (hasFDerivAt_id (𝕜 := ℝ) x).prodMk (hasFDerivAt_const (s l) x)
  have hd := (hq.contMDiffAt ((ho.prod isOpen_univ).mem_nhds
    (show (x,s l) ∈ U ×ˢ univ from ⟨hx,mem_univ _⟩))).mdifferentiableAt (by simp)
  have hd' := plot_comp (f := fun y : E => (y,s l)) (p := q) Ω hd hi.differentiableAt
  rw [hi.fderiv] at hd'
  exact hd'

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ W] in
include ha ho hp in
theorem plot_pull {x : E} (hx : x ∈ U) (k : K)
    (Ω : Subfibrations.TwoForm V Y) :
    plot (Subfibrations.pullTwo V (a k) Ω) p x = plot Ω (a k ∘ p) x := by
  unfold plot Subfibrations.pullTwo D
  rw [mfderiv_comp x ((ha.slice k).mdifferentiable (by simp) _)
    ((hp.contMDiffAt (ho.mem_nhds hx)).mdifferentiableAt (by simp))]
  rfl

variable [MeasurableSpace K] [OpensMeasurableSpace K] [CompactSpace K]
    (μ : Measure K) [IsFiniteMeasure μ]

include ha hs ho hp in
theorem integrable_plot {x : E} (hx : x ∈ U) :
    Integrable (fun k => plot Ω (a k ∘ p) x) μ :=
  (ha.translates hs ho hp).integrable ho μ hx

variable [IsManifold 𝓘(ℝ,V) ∞ Y] [FiniteDimensional ℝ V]

omit [FiniteDimensional ℝ V] in
private theorem center (y : Y) (η : Subfibrations.TwoForm V Y) :
    plot η (chartAt V y).symm (chartAt V y y) = val η y := by
  let e := chartAt V y
  have hy := mem_chart_source V y
  have h₁ := (mdifferentiable_chart (I := 𝓘(ℝ,V)) y).mdifferentiableAt hy
  have h₂ := (mdifferentiable_chart (I := 𝓘(ℝ,V)) y).symm.mdifferentiableAt (e.map_source hy)
  have hg : e.symm ∘ e =ᶠ[𝓝 y] id := by
    filter_upwards [e.open_source.mem_nhds hy] with z hz using e.left_inv hz
  have hd := mfderiv_comp y h₂ h₁
  rw [hg.mfderiv_eq,mfderiv_id] at hd
  have he : D V V e.symm (e y) = ContinuousLinearMap.id ℝ V := by
    ext u
    have hu : D V V e y u = u :=
      DFunLike.congr_fun (mfderiv_extChartAt_self (I := 𝓘(ℝ,V)) (x := y)) u
    exact (congrArg (D V V e.symm (e y)) hu.symm).trans (DFunLike.congr_fun hd.symm u)
  change (val η (e.symm (e y))).compContinuousLinearMap (D V V e.symm (e y)) = _
  rw [e.left_inv hy,he]
  rfl

include ha hs in
theorem integrable_at (y : Y) :
    Integrable (fun k => val (Subfibrations.pullTwo V (a k) Ω) y) μ := by
  let e := chartAt V y
  have hc : ContMDiffOn 𝓘(ℝ,V) 𝓘(ℝ,V) ∞ e.symm e.target := contMDiffOn_chart_symm
  have hx := e.map_source (mem_chart_source V y)
  have he (k : K) : val (Subfibrations.pullTwo V (a k) Ω) y =
      plot Ω (a k ∘ e.symm) (e y) :=
    (center y _).symm.trans (ha.plot_pull e.open_target hc hx k Ω)
  simp_rw [he]
  exact ha.integrable_plot hs e.open_target hc μ hx

/-- Bochner integral of the actual tangent-space pullbacks. -/
def average (a : K → Y → Y) (Ω : Subfibrations.TwoForm V Y) :
    Subfibrations.TwoForm V Y := fun y =>
  show Coupling.TwoForm V from ∫ k, val (Subfibrations.pullTwo V (a k) Ω) y ∂μ

include ha hs in
theorem average_apply (y : Y) (u w : V) :
    val (average μ a Ω) y ![u,w] =
      ∫ k, val Ω (a k y) ![D V V (a k) y u,D V V (a k) y w] ∂μ := by
  have hi := ha.integrable_at hs μ y
  refine ((ContinuousAlternatingMap.apply ℝ V ℝ ![u,w]).integral_comp_comm hi).symm.trans ?_
  exact integral_congr_ae (Eventually.of_forall fun k => val_pull (a k) Ω y u w)

omit [FiniteDimensional ℝ E] in
include ha hs ho hp in
theorem average_plot {x : E} (hx : x ∈ U) :
    plot (average μ a Ω) p x = ∫ k, plot Ω (a k ∘ p) x ∂μ := by
  let T := ContinuousAlternatingMap.compContinuousLinearMapCLM (ι := Fin 2)
    (F := ℝ) (D E V p x)
  refine (T.integral_comp_comm (ha.integrable_at hs μ (p x))).symm.trans ?_
  exact integral_congr_ae (Eventually.of_forall fun k => ha.plot_pull ho hp hx k Ω)

include ha hs in
theorem average_smooth : Subfibrations.SmoothTwo (average μ a Ω) := by
  intro n p U ho hp
  exact ((ha.translates hs ho hp).integral_smooth ho μ).congr
    (fun x hx => ha.average_plot hs ho hp μ hx)

include ha hs ho hp in
theorem average_plot_extDeriv {x : E} (hx : x ∈ U) :
    extDeriv (plot (average μ a Ω) p) x =
      ∫ k, extDeriv (plot Ω (a k ∘ p)) x ∂μ := by
  have he : plot (average μ a Ω) p =ᶠ[𝓝 x]
      fun z => ∫ k, plot Ω (a k ∘ p) z ∂μ := by
    filter_upwards [ho.mem_nhds hx] with z hz using ha.average_plot hs ho hp μ hz
  exact he.extDeriv_eq.trans
    (SmoothFamily.integral_extDeriv ho μ (ha.translates hs ho hp) hx)

include ha hs in
theorem average_closed (hc : Subfibrations.ClosedTwo Ω) :
    Subfibrations.ClosedTwo (average μ a Ω) := by
  intro n p U ho hp x hx
  change extDeriv (plot (average μ a Ω) p) x = 0
  rw [ha.average_plot_extDeriv hs ho hp μ hx]
  have hz (k : K) : extDeriv (plot Ω (a k ∘ p)) x = 0 :=
    hc _ _ ho ((ha.slice k).comp_contMDiffOn hp) x hx
  simp_rw [hz,integral_zero]

include ha hs in
theorem average_invariant [Group K] [MeasurableMul K] [μ.IsMulRightInvariant]
    (hm : ∀ k l, a (k * l) = a k ∘ a l) (g : K) (y : Y) (u w : V) :
    val (average μ a Ω) (a g y) ![D V V (a g) y u,D V V (a g) y w] =
      val (average μ a Ω) y ![u,w] := by
  rw [ha.average_apply hs μ,ha.average_apply hs μ]
  refine Eq.trans ?_ (integral_mul_right_eq_self (μ := μ)
    (fun k => val Ω (a k y) ![D V V (a k) y u,D V V (a k) y w]) g)
  apply integral_congr_ae
  filter_upwards with k
  rw [hm]
  unfold D
  rw [mfderiv_comp y ((ha.slice k).mdifferentiable (by simp) _)
    ((ha.slice g).mdifferentiable (by simp) _)]
  rfl

end SmoothActionFamily
end NonlinearBKNMorphism.ProjectiveMonodromy
