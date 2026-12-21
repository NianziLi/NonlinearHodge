import NonlinearBKNMorphism.Geometry.Correspondence.InvariantContraction
import NonlinearBKNMorphism.Geometry.Correspondence.MomentChart
import NonlinearBKNMorphism.Geometry.Correspondence.CompactChart

/-!
# Contracting an invariant two-form with a real orbit generator

In an arbitrary preferred chart the derivative in real time agrees with
the complex orbit field. Pullback along the inverse chart intertwines
the orbit maps with their local representatives. Hence the space-time
contraction argument applies pointwise on the whole chart domain.
-/

noncomputable section
namespace NonlinearBKNMorphism.ProjectiveMonodromy

open NonlinearHodge.PaperGeometry NzLean.NonlinearHarmonicMetrics.Definition520
open Coupling Coupling.Global Graphs.Suspension.PathCover
open Filter Set
open scoped Manifold ContDiff Topology

open private param_chart_analytic from NonlinearBKNMorphism.Geometry.Correspondence.CompactChart

universe u

attribute [local instance] realModel realTower realManifold

variable {K : KahlerBase.{u}} (L : ReductiveOfKahlerType K) (v : L.G.Lie)

variable (Ω : Subfibrations.TwoForm L.Y.model L.Y.carrier)

/-- Contraction in the first argument, with the positive orbit velocity. -/
def contraction (y : L.Y.carrier) : L.Y.model →L[ℝ] ℝ :=
  Primitive.insertVector (val Ω y) (field L v y (chartAt L.Y.model y y))

theorem contraction_apply (y : L.Y.carrier) (u : L.Y.model) :
    contraction L v Ω y u = val Ω y ![field L v y (chartAt L.Y.model y y), u] :=
  Primitive.insertVector_apply _ _ _

theorem contraction_zero (y : L.Y.carrier) (h : field L v y (chartAt L.Y.model y y) = 0) :
    contraction L v Ω y = 0 := by
  apply ContinuousLinearMap.ext
  intro u
  rw [contraction_apply, h]
  exact (val Ω y).map_coord_zero 0 rfl

variable (p : L.Y.carrier)

def chartFlow (z : ℝ × L.Y.model) : L.Y.model := (chartAt L.Y.model p) (flow L v (z.1 : ℂ) ((chartAt L.Y.model p).symm z.2))

theorem chartFlow_zero {x : L.Y.model} (hx : x ∈ (chartAt L.Y.model p).target) : chartFlow L v p (0, x) = x := by
  change (chartAt L.Y.model p) (flow L v ((0 : ℝ) : ℂ) ((chartAt L.Y.model p).symm x)) = _
  rw [Complex.ofReal_zero, flow_zero, (chartAt L.Y.model p).right_inv hx]

theorem chartFlow_smooth {x : L.Y.model} (hx : x ∈ (chartAt L.Y.model p).target) :
    ContDiffAt ℝ ∞ (chartFlow L v p) (0, x) := by
  let b (z : ℝ × L.Y.model) := (z.2, (z.1 : ℂ) • v)
  have hb : ContDiff ℝ ∞ b := contDiff_snd.prodMk
    ((Complex.ofRealCLM.contDiff.comp contDiff_fst).smul contDiff_const)
  have hy : L.act (L.G.param 1 (b (0, x)).2) ((chartAt L.Y.model p).symm x) ∈ (chartAt L.Y.model p).source := by
    change flow L v ((0 : ℝ) : ℂ) ((chartAt L.Y.model p).symm x) ∈ (chartAt L.Y.model p).source
    rw [Complex.ofReal_zero, flow_zero]
    exact (chartAt L.Y.model p).map_target hx
  have ha := param_chart_analytic L p 1 x _ hx hy
  have hs : ContDiffAt ℝ ∞
      ((fun z : L.Y.model × L.G.Lie => chartAct L p (L.G.param 1 z.2) z.1) ∘ b) (0, x) :=
    (ha.contDiffAt.restrict_scalars ℝ).comp (0, x) hb.contDiffAt
  exact hs

theorem chartFlow_deriv {x : L.Y.model} (hx : x ∈ (chartAt L.Y.model p).target) :
    deriv (fun t : ℝ => chartFlow L v p (t, x)) 0 = field L v p x := by
  have hy : flow L v 0 ((chartAt L.Y.model p).symm x) ∈ (chartAt L.Y.model p).source := by
    rw [flow_zero]
    exact (chartAt L.Y.model p).map_target hx
  have hd := flow_chart_deriv L v p ((chartAt L.Y.model p).symm x) 0 hy
  rw [flow_zero, (chartAt L.Y.model p).right_inv hx] at hd
  have hd' := hd.hasFDerivAt.restrictScalars ℝ
  have ht : HasDerivAt Complex.ofRealCLM 1 (0 : ℝ) := by
    simpa using Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))
  have h := (hd'.comp_hasDerivAt_of_eq 0 ht rfl).deriv
  exact h.trans (one_smul ℂ _)

/-- Return to the manifold after computing the spatial derivative of the
local orbit map. -/
theorem chartFlow_spatial {x : L.Y.model} (hx : x ∈ (chartAt L.Y.model p).target) (t : ℝ)
    (ht : flow L v (t : ℂ) ((chartAt L.Y.model p).symm x) ∈ (chartAt L.Y.model p).source) (u : L.Y.model) :
    D L.Y.model L.Y.model (chartAt L.Y.model p).symm (chartFlow L v p (t, x))
        (fderiv ℝ (fun y => chartFlow L v p (t, y)) x u) =
      D L.Y.model L.Y.model (flow L v (t : ℂ)) ((chartAt L.Y.model p).symm x) (D L.Y.model L.Y.model (chartAt L.Y.model p).symm x u) := by
  let a := flow L v (t : ℂ)
  let F := a ∘ (chartAt L.Y.model p).symm
  let b := (chartAt L.Y.model p) ∘ F
  have ha : MDifferentiable 𝓘(ℝ, L.Y.model) 𝓘(ℝ, L.Y.model) a :=
    (Graphs.Suspension.real_smooth (actionHol L (L.G.param 1 ((t : ℂ) • v)))).mdifferentiable (by simp)
  have hq := (mdifferentiable_chart (I := 𝓘(ℝ, L.Y.model)) p).symm.mdifferentiableAt hx
  have hF : MDifferentiableAt 𝓘(ℝ, L.Y.model) 𝓘(ℝ, L.Y.model) F x := (ha _).comp _ hq
  have hb : MDifferentiableAt 𝓘(ℝ, L.Y.model) 𝓘(ℝ, L.Y.model) b x :=
    ((mdifferentiable_chart (I := 𝓘(ℝ, L.Y.model)) p).mdifferentiableAt ht).comp x hF
  have hs : MDifferentiableAt 𝓘(ℝ, L.Y.model) 𝓘(ℝ, L.Y.model) (chartAt L.Y.model p).symm (b x) :=
    (mdifferentiable_chart (I := 𝓘(ℝ, L.Y.model)) p).symm.mdifferentiableAt ((chartAt L.Y.model p).map_source ht)
  have he : (chartAt L.Y.model p).symm ∘ b =ᶠ[𝓝 x] F := by
    filter_upwards [hF.continuousAt.eventually ((chartAt L.Y.model p).open_source.eventually_mem ht)]
      with y hy using (chartAt L.Y.model p).left_inv hy
  have hd := he.mfderiv_eq (I := 𝓘(ℝ, L.Y.model)) (I' := 𝓘(ℝ, L.Y.model))
  rw [mfderiv_comp x hs hb, mfderiv_eq_fderiv,
    show mfderiv 𝓘(ℝ, L.Y.model) 𝓘(ℝ, L.Y.model) F x = _ from mfderiv_comp x (ha _) hq] at hd
  exact DFunLike.congr_fun hd u

/-- The pullback of the contracted field to any preferred chart. -/
theorem contraction_plot {x : L.Y.model} (hx : x ∈ (chartAt L.Y.model p).target) (u : L.Y.model) :
    Bochner.plotOne (contraction L v Ω) (chartAt L.Y.model p).symm x u =
      plot Ω (chartAt L.Y.model p).symm x ![field L v p x, u] := by
  rw [Bochner.plotOne, ContinuousLinearMap.comp_apply, contraction_apply, plot_eval,
    back_field L p v hx]

theorem contraction_closed (hs : Subfibrations.SmoothTwo Ω) (hc : Subfibrations.ClosedTwo Ω)
    (hinv : ∀ (t : ℝ) (y : L.Y.carrier) (u w : L.Y.model),
      val Ω (flow L v (t : ℂ) y)
        ![D L.Y.model L.Y.model (flow L v (t : ℂ)) y u, D L.Y.model L.Y.model (flow L v (t : ℂ)) y w] = val Ω y ![u, w]) :
    Primitive.ClosedOne (contraction L v Ω) := by
  let _ : FiniteDimensional ℝ L.Y.model := FiniteDimensional.trans ℝ ℂ L.Y.model
  intro i x hx
  let q := chartAt L.Y.model i
  have hh : ContMDiffOn 𝓘(ℝ, L.Y.model) 𝓘(ℝ, L.Y.model) ∞ q.symm q.target := contMDiffOn_chart_symm
  obtain ⟨hΩ, hclosed⟩ := regularity_plot hs q.open_target hh
  refine Primitive.invariant_contraction (chartFlow_smooth L v i hx) ?_
    (hΩ.contDiffAt (q.open_target.mem_nhds hx)) (hclosed hc x hx) ?_ ?_
  · filter_upwards [q.open_target.mem_nhds hx] with y hy using chartFlow_zero L v i hy
  · have h : ContinuousAt (fun t : ℝ => flow L v (t : ℂ) (q.symm x)) 0 :=
      (flow_holomorphic L v (q.symm x)).continuous.continuousAt.comp Complex.continuous_ofReal.continuousAt
    have hz : flow L v ((0 : ℝ) : ℂ) (q.symm x) ∈ q.source := by
      rw [Complex.ofReal_zero, flow_zero]
      exact q.map_target hx
    filter_upwards [h.eventually (q.open_source.eventually_mem hz)] with t ht u w
    rw [plot_eval, plot_eval, chartFlow_spatial L v i hx t ht,
      chartFlow_spatial L v i hx t ht]
    have he : q.symm (chartFlow L v i (t, x)) = flow L v (t : ℂ) (q.symm x) := q.left_inv ht
    rw [he, hinv]
  · filter_upwards [q.open_target.mem_nhds hx] with y hy u
    rw [chartFlow_deriv L v i hy]
    exact contraction_plot L v Ω i hy u

end NonlinearBKNMorphism.ProjectiveMonodromy
