import Mathlib.Geometry.Manifold.SmoothApprox

/-!
# Smoothing one patch of a manifold-valued map

A bump function localizes the target coordinates. Smooth approximation
with support control gives a small correction in these coordinates. A
tube around the graph on the compact support ensures that correction
can be made without violating a prescribed open constraint.
-/

noncomputable section

open Filter Set Metric Function
open scoped Topology ContDiff Manifold

namespace NonlinearBKNMorphism.Bochner

namespace Smoothing

private theorem chart_radius {M N F : Type*} [TopologicalSpace M] [TopologicalSpace N]
    [NormedAddCommGroup F] {f : M → N} (hf : Continuous f)
    (e : OpenPartialHomeomorph N F) {K : Set M} (hK : IsCompact K)
    (he : ∀ x ∈ K, f x ∈ e.source) {R : Set (M × N)}
    (ho : IsOpen R) (hR : ∀ x, (x,f x) ∈ R) :
    ∃ r : ℝ, 0 < r ∧ ∀ x ∈ K, ∀ v : F, ‖v‖ < r →
      e (f x) + v ∈ e.target ∧ (x,e.symm (e (f x) + v)) ∈ R := by
  let V (p : M × F) := e (f p.1) + p.2
  let A := {p : M × F | V p ∈ e.target ∧ (p.1,e.symm (V p)) ∈ R}
  have hA : K ×ˢ ({0} : Set F) ⊆ interior A := by
    rintro ⟨x,v⟩ ⟨hx,hv⟩
    change v = 0 at hv
    subst v
    have he' := he x hx
    have hx' : ContinuousAt (fun t : M × F => f t.1) (x,0) := (hf.comp continuous_fst).continuousAt
    have hV : ContinuousAt V (x,0) :=
      ((e.continuousAt he').comp_of_eq hx' rfl).add continuousAt_snd
    have ht : V (x,0) ∈ e.target := by simpa [V] using e.map_source he'
    have hc : ContinuousAt (fun p : M × F => (p.1,e.symm (V p))) (x,0) :=
      continuousAt_fst.prodMk_nhds ((e.continuousAt_symm ht).comp hV)
    have hr : (x,e.symm (V (x,0))) ∈ R := by simpa [V,e.left_inv he'] using hR x
    exact mem_interior_iff_mem_nhds.mpr (inter_mem (hV.preimage_mem_nhds (e.open_target.mem_nhds ht))
      (hc.preimage_mem_nhds (ho.mem_nhds hr)))
  obtain ⟨U,B,_,hB,hU,h₀,hAB⟩ :=
    generalized_tube_lemma hK isCompact_singleton isOpen_interior hA
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp (hB.mem_nhds (h₀ (mem_singleton _)))
  exact ⟨r,hr,fun x hx v hv => interior_subset
    (hAB (show (x,v) ∈ U ×ˢ B from ⟨hU hx,hsub (mem_ball_zero_iff.mpr hv)⟩))⟩

variable {E H M F N : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [SigmaCompactSpace M] [T2Space M]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ,F) ∞ N]

/-- Modify a map only on the support of the given bump. Smoothness is
gained on the plateau and preserved wherever it already held. -/
theorem smooth_patch {f : M → N} (hf : Continuous f) {c : M} (χ : SmoothBumpFunction I c)
    (p : N) (he : ∀ x ∈ tsupport χ, f x ∈ (chartAt F p).source)
    {R : Set (M × N)} (ho : IsOpen R) (hR : ∀ x, (x,f x) ∈ R) :
    ∃ g : M → N, Continuous g ∧ EqOn g f (tsupport χ)ᶜ ∧ (∀ x, (x,g x) ∈ R) ∧
      ∀ x, (χ =ᶠ[𝓝 x] (1 : M → ℝ)) ∨ ContMDiffAt I 𝓘(ℝ,F) ∞ f x →
        ContMDiffAt I 𝓘(ℝ,F) ∞ g x := by
  classical
  let e := chartAt F p
  obtain ⟨r,hr,hr'⟩ := chart_radius hf e χ.hasCompactSupport he ho hR
  let u (x : M) := χ x • e (f x)
  have hu : Continuous u := by
    apply continuous_of_tsupport
    intro x hx
    have hx' := tsupport_smul_subset_left _ _ hx
    exact χ.continuous.continuousAt.smul ((e.continuousAt (he x hx')).comp hf.continuousAt)
  obtain ⟨a,ha,hsub⟩ := hu.exists_contMDiff_approx I ⊤ (continuous_const (y := r)) (fun _ => hr)
  let v (x : M) := e (f x) + (a x - u x)
  have hsub' : support a ⊆ tsupport χ :=
    hsub.trans ((subset_tsupport _).trans (tsupport_smul_subset_left _ _))
  have hv (x : M) (hx : x ∈ tsupport χ) : v x ∈ e.target ∧ (x,e.symm (v x)) ∈ R :=
    hr' x hx _ (by rw [← dist_eq_norm]; exact ha x)
  let g (x : M) := if f x ∈ e.source then e.symm (v x) else f x
  have hgf : EqOn g f (tsupport χ)ᶜ := by
    intro x hx
    have hχ : χ x = 0 := notMem_support.mp (fun h => hx (subset_tsupport χ h))
    have ha₀ : a x = 0 := notMem_support.mp (fun h => hx (hsub' h))
    by_cases h : f x ∈ e.source
    · simp [g,h,v,ha₀,u,hχ,e.left_inv h]
    · simp [g,h]
  have hg (x : M) (hx : x ∈ tsupport χ) : g =ᶠ[𝓝 x] e.symm ∘ v := by
    filter_upwards [hf.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds (he x hx))] with y hy
    simp [g,show f y ∈ e.source from hy]
  have hgf' (x : M) (hx : x ∉ tsupport χ) : g =ᶠ[𝓝 x] f :=
    hgf.eventuallyEq_of_mem ((isClosed_tsupport _).isOpen_compl.mem_nhds hx)
  refine ⟨g,continuous_iff_continuousAt.mpr ?_,hgf,?_,?_⟩
  · intro x
    by_cases hx : x ∈ tsupport χ
    · have hc : ContinuousAt v x := ((e.continuousAt (he x hx)).comp hf.continuousAt).add
        (a.2.continuous.continuousAt.sub hu.continuousAt)
      exact ((e.continuousAt_symm (hv x hx).1).comp hc).congr (hg x hx).symm
    · exact hf.continuousAt.congr (hgf' x hx).symm
  · intro x
    by_cases hx : x ∈ tsupport χ
    · rw [(hg x hx).eq_of_nhds]
      exact (hv x hx).2
    · rw [hgf hx]
      exact hR x
  · intro x h
    by_cases hx : x ∈ tsupport χ
    · have hsymm : ContMDiffAt 𝓘(ℝ,F) 𝓘(ℝ,F) ∞ e.symm (v x) :=
        contMDiffOn_chart_symm.contMDiffAt (e.open_target.mem_nhds (hv x hx).1)
      refine (hsymm.comp x ?_).congr_of_eventuallyEq (hg x hx)
      rcases h with h|h
      · refine a.2.contMDiffAt.congr_of_eventuallyEq ?_
        filter_upwards [h] with y hy
        change χ y = 1 at hy
        simp [v,u,hy]
        rfl
      · have hchart : ContMDiffAt 𝓘(ℝ,F) 𝓘(ℝ,F) ∞ e (f x) :=
          contMDiffOn_chart.contMDiffAt (e.open_source.mem_nhds (he x hx))
        exact (hchart.comp x h).add
          (a.2.contMDiffAt.sub (χ.contMDiffAt.smul (hchart.comp x h)))
    · rcases h with h|h
      · have h₀ : χ x = 0 := notMem_support.mp (fun h => hx (subset_tsupport χ h))
        exact (one_ne_zero (h.eq_of_nhds.symm.trans h₀)).elim
      · exact h.congr_of_eventuallyEq (hgf' x hx)

end Smoothing

end NonlinearBKNMorphism.Bochner
