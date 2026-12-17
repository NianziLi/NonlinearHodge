import ComplexFiberBundle.Geometry.WeilCriterion.WeilCurveFrames
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Complex.ReImTopology

/-! # Real periods on a compact connected complex curve

For a holomorphic cochain whose differences are real constants, the imaginary
parts glue. At a maximum of the glued function the holomorphic open mapping
theorem forces constancy on the whole coordinate domain. Connectedness
propagates the maximum to the entire curve.
-/

noncomputable section

open Filter TopologicalSpace Topology Set
open scoped Manifold

namespace NonlinearHodge.PaperGeometry.Weil

local notation "IC" => 𝓘(ℂ, ℂ)
variable {S ι : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
  {O : ι → Opens S} {J : ι → ι → S → ℂ →L[ℂ] ℂ}
  (e : Remak.CurveFrames O J)

include e in
/-- A holomorphic function attaining a maximum of its imaginary part
on a connected chart is constant there. -/
theorem constant_of_im_max {i : ι} (conn : IsPreconnected (O i : Set S))
    {f : S → ℂ} (hol : MDifferentiableOn IC IC f (O i))
    {x : S} (hx : x ∈ O i) (hm : ∀ y ∈ O i, (f y).im ≤ (f x).im) :
    ∃ c, ∀ y ∈ O i, f y = c := by
  let g := f ∘ (e.chart i).symm
  have hconn : IsPreconnected (e.chart i).target := by
    rw [← (e.chart i).image_source_eq_target, e.source]
    apply conn.image
    rw [← e.source]
    exact (e.chart i).continuousOn
  have hd : DifferentiableOn ℂ g (e.chart i).target := by
    intro z hz
    have hs : (e.chart i).symm z ∈ (O i : Set S) := by
      rw [← e.source]
      exact (e.chart i).map_target hz
    have h := e.in_chart hs (hol.mdifferentiableAt ((O i).isOpen.mem_nhds hs))
    rw [(e.chart i).right_inv hz] at h
    exact h.differentiableWithinAt
  rcases (hd.analyticOnNhd (e.chart i).open_target).is_constant_or_isOpen hconn with h | h
  · obtain ⟨c,hc⟩ := h
    refine ⟨c, fun y hy => ?_⟩
    simpa only [g, Function.comp_apply, (e.chart i).left_inv (e.mem hy)] using
      hc _ ((e.chart i).map_source (e.mem hy))
  · have ho := Complex.isOpenMap_im _ (h _ subset_rfl (e.chart i).open_target)
    have hx' : (f x).im ∈ Complex.im '' (g '' (e.chart i).target) := by
      refine ⟨f x, ⟨e.chart i x, (e.chart i).map_source (e.mem hx), ?_⟩, rfl⟩
      simp only [g, Function.comp_apply, (e.chart i).left_inv (e.mem hx)]
    obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds hx')
    have hb : (f x).im + r / 2 ∈ Metric.ball (f x).im r := by
      rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hr)]
      exact half_lt_self hr
    obtain ⟨_,⟨z,hz,rfl⟩,heq⟩ := hsub hb
    have hle : (g z).im ≤ (f x).im := hm _ (by
      change (e.chart i).symm z ∈ (O i : Set S)
      rw [← e.source]
      exact (e.chart i).map_target hz)
    rw [heq] at hle
    exact (not_le.mpr (lt_add_of_pos_right _ (half_pos hr)) hle).elim

variable [CompactSpace S] [ConnectedSpace S]

include e in
/-- Injectivity of the natural real-to-holomorphic map on Čech H¹,
stated on cocycles. It suffices that the cochain becomes a holomorphic
coboundary. No harmonic representative is assumed. -/
theorem realPeriods_exact (cover : ∀ s, ∃ i, s ∈ O i)
    (conn : ∀ i, IsPreconnected (O i : Set S))
    (a : ι → ι → ℝ) (F : ι → S → ℂ)
    (hol : ∀ i, MDifferentiableOn IC IC (F i) (O i))
    (ha : ∀ i j s, s ∈ O i → s ∈ O j → F j s - F i s = (a i j : ℂ)) :
    ∃ b : ι → ℝ, ∀ i j s, s ∈ O i → s ∈ O j → a i j = b j - b i := by
  choose u hu using cover
  let H := fun s => (F (u s) s).im
  have agree (i : ι) (s : S) (hs : s ∈ O i) : H s = (F i s).im := by
    have h := congrArg Complex.im (ha i (u s) s hs (hu s))
    rw [Complex.sub_im, Complex.ofReal_im] at h
    exact sub_eq_zero.mp h
  have cont : Continuous H := by
    apply continuous_iff_continuousAt.mpr
    intro x
    have hx := (O (u x)).isOpen.mem_nhds (hu x)
    apply (Complex.continuous_im.continuousAt.comp
      (((hol (u x)).mdifferentiableAt hx).continuousAt)).congr_of_eventuallyEq
    filter_upwards [hx] with y hy
    exact agree _ _ hy
  obtain ⟨x,_,hmax⟩ := isCompact_univ.exists_isMaxOn univ_nonempty cont.continuousOn
  have peak (i : ι) (y : S) (hy : y ∈ O i) (h : H y = H x) :
      ∃ c, ∀ z ∈ O i, F i z = c := by
    apply constant_of_im_max e (conn i) (hol i) hy
    intro z hz
    rw [← agree i z hz, ← agree i y hy, h]
    exact hmax (mem_univ z)
  have top : IsClopen {y | H y = H x} := by
    refine ⟨isClosed_eq cont continuous_const, isOpen_iff_mem_nhds.mpr ?_⟩
    intro y hy
    obtain ⟨c,hc⟩ := peak (u y) y (hu y) hy
    filter_upwards [(O (u y)).isOpen.mem_nhds (hu y)] with z hz
    change H y = H x at hy
    rw [← hy, agree (u y) z hz, agree (u y) y (hu y), hc z hz, hc y (hu y)]
  have all : ∀ y, H y = H x := fun y =>
    show y ∈ {z | H z = H x} from (top.eq_univ ⟨x,rfl⟩).symm ▸ mem_univ y
  have localConst (i : ι) : ∃ c, ∀ y ∈ O i, F i y = c := by
    by_cases h : (O i : Set S).Nonempty
    · exact peak i h.choose h.choose_spec (all h.choose)
    · exact ⟨0, fun y hy => (h ⟨y,hy⟩).elim⟩
  choose c hc using localConst
  refine ⟨fun i => (c i).re, fun i j s hi hj => ?_⟩
  have h := congrArg Complex.re (ha i j s hi hj)
  rw [hc j s hj, hc i s hi, Complex.sub_re, Complex.ofReal_re] at h
  exact h.symm

end NonlinearHodge.PaperGeometry.Weil
