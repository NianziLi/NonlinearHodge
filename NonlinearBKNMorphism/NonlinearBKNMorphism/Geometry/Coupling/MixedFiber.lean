import NonlinearBKNMorphism.Geometry.Correspondence.MixedGraph

/-!
# Restriction of a mixed closed form

It suffices to test the mixed exterior derivative in the model space of
the total space. The test then holds on arbitrary plots, giving a closed
form after pullback to every parameterized fiber.
-/

noncomputable section
namespace NonlinearBKNMorphism.Graphs.MixedClosed

open Coupling.Global Subfibrations Filter
open scoped Manifold ContDiff Topology

variable {A B C V X S Y : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup C] [NormedSpace ℝ C]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace X] [ChartedSpace A X] [IsManifold 𝓘(ℝ,A) ∞ X]
    [TopologicalSpace S] [ChartedSpace B S]
    [TopologicalSpace Y] [ChartedSpace V Y]
    {f : X → S} {W : Subfibrations.TwoForm A X}
    (hc : MixedClosed A B f W) (hf : ContMDiff 𝓘(ℝ,A) 𝓘(ℝ,B) ∞ f)
    (hw : SmoothTwo W)

include hc hf hw

theorem plots : MixedClosed C B f W := by
  intro p U ho hp t ht u v w hv hw'
  let c := chartAt A (p t)
  let r := c ∘ p
  have hx : p t ∈ c.source := mem_chart_source A (p t)
  have hi : ContMDiffOn 𝓘(ℝ,A) 𝓘(ℝ,A) ∞ c.symm c.target := contMDiffOn_chart_symm
  have hd := hp.contMDiffAt (ho.mem_nhds ht)
  have hr : ContDiffAt ℝ ∞ r t := contMDiffAt_iff_contDiffAt.mp
    ((contMDiffOn_chart.contMDiffAt (c.open_source.mem_nhds hx)).comp t hd)
  have he : c.symm ∘ r =ᶠ[𝓝 t] p :=
    (hd.continuousAt.eventually (c.open_source.eventually_mem hx)).mono fun _ h => c.left_inv h
  have hm (a : C) (ha : D C B (f ∘ p) t a = 0) :
      D A B (f ∘ c.symm) (r t) (fderiv ℝ r t a) = 0 := by
    have h : (f ∘ c.symm) ∘ r =ᶠ[𝓝 t] f ∘ p := he.fun_comp f
    have eq := h.mfderiv_eq (I := 𝓘(ℝ,C)) (I' := 𝓘(ℝ,B))
    have df := (hf.comp_contMDiffOn hi).contMDiffAt (c.open_target.mem_nhds (c.map_source hx))
    rw [mfderiv_comp t (df.mdifferentiableAt (by simp))
      (hr.differentiableAt (by simp)).mdifferentiableAt,mfderiv_eq_fderiv] at eq
    exact (DFunLike.congr_fun eq a).trans ha
  have eq : plot W p =ᶠ[𝓝 t] (fun y =>
      (plot W c.symm (r y)).compContinuousLinearMap (fderiv ℝ r y)) := by
    filter_upwards [he.eventuallyEq_nhds,(hr.of_le (show 1 ≤ (∞ : WithTop ℕ∞) by simp)).eventually (by simp),
      hr.continuousAt.preimage_mem_nhds (c.open_target.mem_nhds (c.map_source hx))] with y hy hr' hy'
    have hdi := (hi.contMDiffAt (c.open_target.mem_nhds hy')).mdifferentiableAt (by simp)
    refine Eq.trans ?_ (plot_comp W hdi (hr'.differentiableAt (by simp)))
    unfold plot D
    rw [hy.eq_of_nhds,hy.mfderiv_eq]
    rfl
  have hreg : DifferentiableAt ℝ (plot W c.symm) (r t) := ((regularity_plot hw c.open_target hi).1.contDiffAt
    (c.open_target.mem_nhds (c.map_source hx))).differentiableAt (by simp)
  rw [eq.extDeriv_eq,extDeriv_pullback hreg hr (by simp)]
  change extDeriv (plot W c.symm) (r t) (fderiv ℝ r t ∘ ![u,v,w]) = 0
  have hvw : fderiv ℝ r t ∘ ![u,v,w] =
      ![fderiv ℝ r t u,fderiv ℝ r t v,fderiv ℝ r t w] := by
    funext i
    fin_cases i <;> rfl
  rw [hvw]
  exact hc _ _ c.open_target hi _ (c.map_source hx) _ _ _ (hm v hv) (hm w hw')

theorem closed_fiber {s : S} {j : Y → X} (hj : ContMDiff 𝓘(ℝ,V) 𝓘(ℝ,A) ∞ j)
    (h : ∀ y, f (j y) = s) : ClosedTwo (pullTwo V j W) := by
  intro n p U ho hp x hx
  have he := (onPlot_pullTwo hj W ho hp).eventuallyEq_of_mem (ho.mem_nhds hx)
  rw [he.extDeriv_eq]
  have hz (v : Fin n → ℝ) : D (Fin n → ℝ) B (f ∘ j ∘ p) x v = 0 := by
    unfold D
    rw [show f ∘ j ∘ p = fun _ => s from funext fun y => h (p y),mfderiv_const]
    rfl
  ext a
  have ha : a = ![a 0,a 1,a 2] := by
    funext i
    fin_cases i <;> rfl
  rw [ha]
  exact hc.plots hf hw _ _ ho (hj.comp_contMDiffOn hp) _ hx _ _ _ (hz _) (hz _)

end NonlinearBKNMorphism.Graphs.MixedClosed
