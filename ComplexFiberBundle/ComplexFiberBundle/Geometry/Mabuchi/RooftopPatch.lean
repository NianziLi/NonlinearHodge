import ComplexFiberBundle.Geometry.Mabuchi.PositiveEndpoint
import ComplexFiberBundle.Geometry.Mabuchi.KahlerMeasure

noncomputable section
open Set Metric Filter Topology
open scoped Manifold ContDiff
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open ComplexFiberBundle.Geometry.Mabuchi.Orbit

namespace ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
    [MeasurableSpace Y] {Ω : Forms n Y} {u v w : Y → ℝ}


lemma Endpoint.strict_at (hw : Endpoint Ω w) (c : Patch n Y) (z : Coord n)
    (hz : z ∈ c.dom) (a : Coord n) (ha : a ≠ 0) :
    0 < Ω c z a (Complex.I • a) + ddc w c z a (Complex.I • a) := by
  obtain ⟨A,hA,he⟩ := hw.positive
  rw [← he c z hz]
  exact ((hA.1 c).2.2 z hz).2.2.1 a ha

lemma ddc_strict_iff (Ω : Forms n Y) (w : Y → ℝ) (c : Patch n Y) (z a : Coord n) :
    0 < Ω c z a (Complex.I • a) + ddc w c z a (Complex.I • a) ↔
    0 < 2 * Ω c z a (Complex.I • a) + fderiv ℝ (fderiv ℝ (w ∘ c.param)) z a a +
      fderiv ℝ (fderiv ℝ (w ∘ c.param)) z (Complex.I • a) (Complex.I • a) := by
  unfold ddc
  dsimp only
  rw [smul_smul,Complex.I_mul_I,neg_one_smul,map_neg]
  constructor <;> intro h <;> linarith only [h]

private lemma smooth_from_patch {F : Y → ℝ} (c d : Patch n Y)
    {z t : Coord n} (hz : z ∈ c.dom) (ht : t ∈ d.dom) (he : c.param z = d.param t)
    (hF : ContDiffAt ℝ ∞ (F ∘ d.param) t) : ContDiffAt ℝ ∞ (F ∘ c.param) z := by
  let g := recover d ∘ c.param
  obtain ⟨hm,hg,heq⟩ := transition c d z hz ⟨t,ht,he.symm⟩
  have hh := overlap_holomorphic c d hz hm hg heq
  have ha : ContDiffAt ℝ ∞ g z :=
    NonlinearHodge.PaperGeometry.MultiComplexRegularity.contDiffAt_of_eventually_differentiableAt hh
  have he' : g z = t := by
    change recover d (c.param z) = t
    rw [he,(recover_spec d t ht).1]
  rw [← he'] at hF
  exact (hF.comp z ha).congr_of_eventuallyEq
    (heq.mono fun _ hx => congrArg F hx)

variable [T2Space Y]

/-- Glue a function that agrees on a collar to a fixed potential. The compact
inner ball keeps the modification away from the chart boundary. -/
theorem patch_germs (hw : Endpoint Ω w) (c : Patch n Y) (x : Coord n)
    {R S : ℝ} (hRS : R < S) (hdom : ball x S ⊆ c.dom)
    (q : Coord n → ℝ) (hq : ContDiffOn ℝ ∞ q (ball x S))
    (hp : ∀ z ∈ ball x S, ∀ a : Coord n, a ≠ 0 →
      0 < 2 * Ω c z a (Complex.I • a) + fderiv ℝ (fderiv ℝ q) z a a +
        fderiv ℝ (fderiv ℝ q) z (Complex.I • a) (Complex.I • a))
    (he : ∀ z ∈ ball x S, R ≤ dist z x → q z = w (c.param z)) :
    ∃ F : Y → ℝ, SmoothPotential (n := n) F ∧
      (∀ (d : Patch n Y) z, z ∈ d.dom → ∀ a : Coord n, a ≠ 0 →
        0 < Ω d z a (Complex.I • a) + ddc F d z a (Complex.I • a)) ∧
      (∀ z ∈ ball x S, F (c.param z) = q z) ∧ (∀ y ∉ c.param '' ball x S, F y = w y) := by
  classical
  let D := c.param '' ball x S
  let K := c.param '' closedBall x R
  let F := fun y => if y ∈ D then q (recover c y) else w y
  have hk : closedBall x R ⊆ ball x S := closedBall_subset_ball hRS
  have hK : IsClosed K := ((isCompact_closedBall x R).image_of_continuousOn
    (show ContinuousOn c.param (closedBall x R) from
      fun z hz => (c.hol z (hdom (hk hz))).continuousAt.continuousWithinAt)).isClosed
  have eq (z : Coord n) (hz : z ∈ ball x S) : F (c.param z) = q z := by
    have hm : c.param z ∈ D := ⟨z,hz,rfl⟩
    exact (ite_eq_left hm).trans (congrArg q (recover_spec c z (hdom hz)).1)
  have outside (y : Y) (hy : y ∉ D) : F =ᶠ[𝓝 y] w := by
    have hn : y ∉ K := fun h => hy (image_mono hk h)
    filter_upwards [hK.isOpen_compl.mem_nhds hn] with t ht
    by_cases h : t ∈ D
    · obtain ⟨z,hz,rfl⟩ := h
      have hn' : z ∉ closedBall x R := fun hh => ht ⟨z,hh,rfl⟩
      exact (eq z hz).trans (he z hz (le_of_not_ge (mt mem_closedBall.mpr hn')))
    · exact ite_eq_right h
  have heq (z : Coord n) (hz : z ∈ ball x S) : F ∘ c.param =ᶠ[𝓝 z] q :=
    (isOpen_ball.eventually_mem hz).mono eq
  have hs (z : Coord n) (hz : z ∈ ball x S) : ContDiffAt ℝ ∞ (F ∘ c.param) z :=
    (hq.contDiffAt (isOpen_ball.mem_nhds hz)).congr_of_eventuallyEq (heq z hz)
  refine ⟨F,⟨continuous_iff_continuousAt.mpr ?_,?_⟩,?_,eq,fun _ h => ite_eq_right h⟩
  · intro y
    by_cases h : y ∈ D
    · obtain ⟨z,hz,rfl⟩ := h
      have hy : c.param z ∈ c.param '' c.dom := ⟨z,hdom hz,rfl⟩
      have ht := (recover_spec c z (hdom hz)).2.continuousAt
      have hh : recover c (c.param z) ∈ ball x S := by rwa [(recover_spec c z (hdom hz)).1]
      apply ((hq.continuousOn.continuousAt (isOpen_ball.mem_nhds hh)).comp ht).congr
      filter_upwards [c.openImage.mem_nhds hy,ht.tendsto (isOpen_ball.mem_nhds hh)] with y hy' hy''
      change q (recover c y) = F y
      rw [← eq _ hy'',(recover_image c hy').2.1]
    · exact hw.smooth.1.continuousAt.congr (outside y h).symm
  · intro d z hz
    apply ContDiffAt.contDiffWithinAt
    by_cases h : d.param z ∈ D
    · obtain ⟨t,ht,hd⟩ := h
      exact smooth_from_patch d c hz (hdom ht) hd.symm (hs t ht)
    · exact ((hw.smooth.2 d).contDiffAt (d.openDom.mem_nhds hz)).congr_of_eventuallyEq
        ((outside _ h).comp_tendsto (d.hol z hz).continuousAt.tendsto)
  · intro d z hz
    by_cases h : d.param z ∈ D
    · obtain ⟨t,ht,hd⟩ := h
      apply positive_on_germ hw.base d c hz (hdom ht) hd.symm (hs t ht)
      intro a ha
      rw [ddc_strict_iff,(heq t ht).fderiv.fderiv_eq]
      exact hp t ht a ha
    · have ho := (outside _ h).comp_tendsto (d.hol z hz).continuousAt.tendsto
      intro a ha
      rw [ddc_strict_iff,ho.fderiv.fderiv_eq]
      exact (ddc_strict_iff Ω w d z a).mp (hw.strict_at d z hz a ha)

/-- A smooth strict local potential can replace a global one in a patch
when the two agree on a collar of the boundary. -/
theorem endpoint_patch (hw : Endpoint Ω w) (c : Patch n Y) (x : Coord n)
    {R S : ℝ} (hRS : R < S) (hdom : ball x S ⊆ c.dom)
    (q : Coord n → ℝ) (hq : ContDiffOn ℝ ∞ q (ball x S))
    (hp : ∀ z ∈ ball x S, ∀ a : Coord n, a ≠ 0 →
      0 < 2 * Ω c z a (Complex.I • a) + fderiv ℝ (fderiv ℝ q) z a a +
        fderiv ℝ (fderiv ℝ q) z (Complex.I • a) (Complex.I • a))
    (he : ∀ z ∈ ball x S, R ≤ dist z x → q z = w (c.param z)) :
    ∃ F : Y → ℝ, Endpoint Ω F ∧
      (∀ z ∈ ball x S, F (c.param z) = q z) ∧ (∀ y ∉ c.param '' ball x S, F y = w y) := by
  obtain ⟨F,hF,hpos,hlocal,hout⟩ := patch_germs hw c x hRS hdom q hq hp he
  exact ⟨F,endpoint_of_positive hw.base hF hpos,hlocal,hout⟩

end ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic
end
