import Mathlib
import ComplexFiberBundle.Geometry.HodgeVariation.SmoothQuotientAtlas
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

/-- A tail of predicates that holds locally along each original plot
also holds locally in a geometric chart. The chart itself need not have
a lift to a family. -/
theorem plot_uniform_tail {M : Type*} {r : Plots M} (C : GeometricChart r)
    (a : C.D.Pts) (P : ℕ → M → Prop)
    (ha : ∀ᶠ n in atTop, P n (C.c a))
    (h : ∀ (Q : Parameter) (q : Q.Pts → M), r Q q → ∀ s,
      ∀ᶠ p : ℕ × Q.Pts in atTop ×ˢ 𝓝 s, P p.1 (q p.2)) :
    ∃ n, ∀ᶠ x in 𝓝 a, P n (C.c x) := by
  classical
  by_contra hh
  have bad (n : ℕ) : ∃ x ∈ ball a ((n : ℝ) + 1)⁻¹, ¬ P n (C.c x) := by
    by_contra! hn
    exact hh ⟨n,Filter.eventually_of_mem (ball_mem_nhds _ (by positivity)) hn⟩
  choose b hb hbad using bad
  obtain ⟨N,hN⟩ := eventually_atTop.mp ha
  let W := {x | ∀ n ≥ N, x ≠ b n}
  have hW : IsOpen W := by
    apply (C.open_iff W).mp
    intro Q q hq
    apply isOpen_iff_mem_nhds.mpr
    intro s hs
    obtain ⟨y,hy,hys⟩ := hs
    obtain ⟨A',ha',B',hb',hP⟩ := eventually_prod_iff.mp (h Q q hq s)
    obtain ⟨K,hK⟩ := eventually_atTop.mp ha'
    let V : Set C.D.Pts := (b '' (Ico N K))ᶜ
    have ho : IsOpen V := (Set.finite_Ico N K).image b |>.isClosed.isOpen_compl
    have hv : y ∈ V := by
      rintro ⟨n,hn,hny⟩
      exact hy n hn.1 hny.symm
    have hloc := ((C.open_iff V).mpr ho Q q hq).mem_nhds
      (show s ∈ q ⁻¹' (C.c '' V) from ⟨y,hv,hys⟩)
    filter_upwards [hloc,hb'] with t ht ht'
    obtain ⟨x,hx,hxt⟩ := ht
    refine ⟨x,?_,hxt⟩
    intro n hn he
    rcases lt_or_ge n K with hk | hk
    · exact hx ⟨n,⟨hn,hk⟩,he.symm⟩
    · exact hbad n (by rw [← he,hxt]; exact hP (hK n hk) ht')
  have haw : a ∈ W := fun n hn he => hbad n (he ▸ hN n hn)
  obtain ⟨δ,hδ,hsub⟩ := Metric.isOpen_iff.mp hW a haw
  have hr : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    by simpa only [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  obtain ⟨n,hn,hd⟩ := ((eventually_ge_atTop N).and (hr.eventually (gt_mem_nhds hδ))).exists
  exact hsub (ball_subset_ball (le_of_lt hd) (hb n)) n hn rfl

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked
end
