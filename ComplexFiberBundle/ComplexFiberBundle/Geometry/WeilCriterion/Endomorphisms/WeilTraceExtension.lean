import ComplexFiberBundle.Geometry.WeilCriterion.WeilAtiyah
import ComplexFiberBundle.Geometry.WeilCriterion.Cech.WeilRefinedLogs

/-! # Extending the scalar Atiyah test across chart centers

Pulling back to a punctured complex disc lets us remove two exceptional
points from an overlap without any separation assumption on the base.
-/

noncomputable section

open TopologicalSpace Topology Filter
open scoped Manifold

namespace NonlinearHodge.PaperGeometry.Weil.Remak

local notation "IC" => 𝓘(ℂ, ℂ)

variable {S ι V : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
  {O : ι → Opens S} {J : ι → ι → S → ℂ →L[ℂ] ℂ}

private theorem eq_of_off_centers (e : CurveFrames O J) {s : S} {i j : ι}
    (hi : s ∈ O i) (hj : s ∈ O j) (p q : S) {f g : S → ℂ}
    (hf : ContinuousAt f s) (hg : ContinuousAt g s)
    (h : ∀ x, x ∈ O i → x ∈ O j → x ≠ p → x ≠ q → f x = g x) : f s = g s := by
  have ht := (e.chart i).open_target.mem_nhds ((e.chart i).map_source (e.mem hi))
  have hs : Tendsto (e.chart i).symm (𝓝[≠] (e.chart i s)) (𝓝 s) := by
    have hc := ((e.chart i).continuousOn_symm.continuousAt ht).tendsto
    rw [(e.chart i).left_inv (e.mem hi)] at hc
    exact hc.mono_left nhdsWithin_le_nhds
  have avoid (w : ℂ) : ∀ᶠ z in 𝓝[≠] (e.chart i s), z ≠ w := by
    by_cases hw : e.chart i s = w
    · subst w
      exact self_mem_nhdsWithin
    · exact (eventually_ne_nhds hw).filter_mono nhdsWithin_le_nhds
  have away (a : S) : ∀ᶠ z in 𝓝[≠] (e.chart i s), (e.chart i).symm z ≠ a := by
    filter_upwards [avoid (e.chart i a), mem_nhdsWithin_of_mem_nhds ht] with z hz hz'
    intro heq
    exact hz (((e.chart i).right_inv hz').symm.trans (congrArg (e.chart i) heq))
  refine tendsto_nhds_unique_of_eventuallyEq (hf.tendsto.comp hs) (hg.tendsto.comp hs) ?_
  filter_upwards [hs ((O i).isOpen.mem_nhds hi), hs ((O j).isOpen.mem_nhds hj),
    away p, away q] with z hzi hzj hp hq
  exact h _ hzi hzj hp hq

/-- A holomorphic scalar splitting verified off both chart centers holds everywhere. -/
theorem scalarExact_of_off_centers [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] (e : CurveFrames O J) {A : Bundle O V} (L : Hom A A)
    (c : ι → S) (b : ι → S → ℂ →L[ℂ] ℂ)
    (hb : ∀ i, MDifferentiableOn IC 𝓘(ℂ,ℂ →L[ℂ] ℂ) (b i) (O i))
    (h : ∀ i j s, s ∈ O i → s ∈ O j → s ≠ c i → s ≠ c j → ∀ v,
      (atiyah e A).test L i j s v = b j s (J i j s v) - b i s v) :
    ScalarExact O J ((atiyah e A).test L) := by
  refine ⟨b, hb, ?_⟩
  intro i j s hi hj v
  have hiN := (O i).isOpen.mem_nhds hi
  have hjN := (O j).isOpen.mem_nhds hj
  have hv : MDifferentiableAt IC IC (fun _ : S => v) s := mdifferentiableAt_const
  have hJ : MDifferentiableAt IC 𝓘(ℂ,ℂ →L[ℂ] ℂ) (J i j) s := by
    have hn : ∀ᶠ x in 𝓝 s, MDifferentiableAt IC IC (e.chart j) x := by
      filter_upwards [hjN] with x hx
      exact (e.hol j).mdifferentiableAt ((O j).isOpen.mem_nhds hx)
    apply (e.hol_D_of_eventually hi hn).congr_of_eventuallyEq
    filter_upwards [hiN, hjN] with x hxi hxj
    exact e.change i j x hxi hxj
  have hl : ContinuousAt (fun x => (atiyah e A).test L i j x v) s := by
    let tr : (V →L[ℂ] V) →L[ℂ] ℂ :=
      ((LinearMap.trace ℂ V).comp (ContinuousLinearMap.coeLM ℂ)).toContinuousLinearMap
    have hz := ((atiyah e A).hol i j).mdifferentiableAt (inter_mem hiN hjN)
    have ht := (A.hol j i).mdifferentiableAt (inter_mem hjN hiN)
    have hm := (L.hol j).mdifferentiableAt hjN
    exact tr.continuous.continuousAt.comp (hm.clm_comp ((hz.clm_apply hv).clm_comp ht)).continuousAt
  have hr : ContinuousAt (fun x => b j x (J i j x v) - b i x v) s :=
    (((hb j).mdifferentiableAt hjN).clm_apply (hJ.clm_apply hv)).continuousAt.sub
      (((hb i).mdifferentiableAt hiN).clm_apply hv).continuousAt
  exact eq_of_off_centers e hi hj (c i) (c j) hl hr
    (fun x hxi hxj hp hq => h i j x hxi hxj hp hq v)

end NonlinearHodge.PaperGeometry.Weil.Remak
