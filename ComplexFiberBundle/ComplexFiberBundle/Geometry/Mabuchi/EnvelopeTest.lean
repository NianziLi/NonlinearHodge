import ComplexFiberBundle.Geometry.Mabuchi.EnvelopeMeasure
import ComplexFiberBundle.Geometry.Mabuchi.MabuchiStripComparison
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Batteries.Tactic.OpenPrivate

noncomputable section
open Filter Set Topology
open scoped Manifold ContDiff
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
namespace ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000


open Metric
open ComplexFiberBundle.Geometry.Mabuchi.SegmentComparison
open private Jet jet_add jet_sub jet_min jet_mul line_deriv from
  ComplexFiberBundle.Geometry.Mabuchi.MabuchiStripComparison

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {p : E} {F H : E → ℝ}

private theorem line_two (hf : ContDiffAt ℝ 2 F p) (v : E) :
    Jet (fun t : ℝ => F (p + t • v)) (fderiv ℝ F p v)
      (fderiv ℝ (fderiv ℝ F) p v v) := by
  let L := fun t : ℝ => p + t • v
  have h0 : L 0 = p := by simp [L]
  have hl : HasDerivAt L v 0 := line_deriv p v 0
  have ht : Tendsto L (𝓝 0) (𝓝 p) := by
    rw [← h0]
    exact hl.continuousAt
  have hn : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt (fun s => F (L s)) (fderiv ℝ F (L t) v) t := by
    filter_upwards [ht.eventually (hf.eventually (by simp))] with t h
    exact (h.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t (line_deriv p v t)
  refine ⟨hn.mono fun _ h => h.differentiableAt,?_,?_⟩
  · have h := hn.self_of_nhds
    rw [h0] at h
    exact h
  · have hd : ContDiffAt ℝ 1 (fderiv ℝ F) p := hf.fderiv_right (by norm_num)
    have hbase : HasFDerivAt (fderiv ℝ F) (fderiv ℝ (fderiv ℝ F) p) (L 0) := by
      rw [h0]
      exact (hd.differentiableAt (by simp)).hasFDerivAt
    let ev : (E →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ v
    have h : HasDerivAt (fun t => fderiv ℝ F (L t) v)
        (fderiv ℝ (fderiv ℝ F) p v v) 0 :=
      ev.hasFDerivAt.comp_hasDerivAt 0 (hbase.comp_hasDerivAt 0 hl)
    exact h.congr_of_eventuallyEq (hn.mono fun _ h => h.deriv)

theorem hessian_upper (hf : ContDiffAt ℝ 2 F p) (hh : ContDiffAt ℝ 2 H p)
    (h : IsLocalMax (H - F) p) (v : E) :
    fderiv ℝ (fderiv ℝ H) p v v ≤ fderiv ℝ (fderiv ℝ F) p v v := by
  have ht : Tendsto (fun t : ℝ => p + t • v) (𝓝 0) (𝓝 p) := by
    simpa using (line_deriv p v 0).continuousAt.tendsto
  apply sub_nonneg.mp
  apply (jet_min (jet_sub (line_two hf v) (line_two hh v)) _).2
  have hu : ∀ᶠ q in 𝓝 p, H q - F q ≤ H p - F p := h
  change ∀ᶠ t in 𝓝 (0:ℝ), F (p + (0:ℝ) • v) - H (p + (0:ℝ) • v) ≤
    F (p + t • v) - H (p + t • v)
  filter_upwards [ht.eventually hu] with t h
  simp only [zero_smul,add_zero]
  linarith

variable [FiniteDimensional ℝ E]

/-- A smooth strict upper support whose value and second differential
at the contact point are unchanged. -/
theorem strict_support (hf : ContDiffAt ℝ 2 F p) :
    ∃ G : E → ℝ, ContDiffAt ℝ 2 G p ∧ G p = F p ∧ (∀ q, q ≠ p → F q < G q) ∧
      ∀ v, fderiv ℝ (fderiv ℝ G) p v v = fderiv ℝ (fderiv ℝ F) p v v := by
  let b := fun q : E => ‖toEuclidean (q-p)‖^2
  have hb : ContDiff ℝ 2 b :=
    ((toEuclidean (E := E)).toContinuousLinearMap.contDiff.comp (contDiff_id.sub contDiff_const)).norm_sq ℝ
  have hb₀ : b p = 0 := by simp [b]
  have hmin : IsLocalMin b p := Eventually.of_forall fun q => hb₀.le.trans (sq_nonneg _)
  let G := fun q => F q + b q * b q
  have hg : ContDiffAt ℝ 2 G p := hf.add (hb.mul hb).contDiffAt
  refine ⟨G,hg,by simp [G,hb₀],?_,?_⟩
  · intro q hq
    have hpos : 0 < b q :=
      pow_pos (norm_pos_iff.mpr (by
        intro e
        exact hq (sub_eq_zero.mp ((toEuclidean (E := E)).injective (e.trans (map_zero _).symm))))) _
    exact lt_add_of_pos_right _ (mul_pos hpos hpos)
  · intro v
    have hj := line_two (hb.contDiffAt (x := p)) v
    have hs := jet_add (line_two hf v) (jet_mul hj hj)
    have he := (line_two hg v).2.2.unique hs.2.2
    simpa only [hmin.fderiv_eq_zero,zero_apply,zero_smul,add_zero,hb₀,mul_zero,zero_mul] using he

variable [Nontrivial E]

/-- If upper support is strict on a neighborhood and we can approach
the contact value from below, one member touches the support after
a constant translation at a nearby interior point. -/
theorem near_contact {D : Set E} (hD : D ∈ 𝓝 p)
    (hf : ContinuousOn F D) {A : Set (E → ℝ)} {u : E → ℝ}
    (ha : ∀ a ∈ A, ContinuousOn a D ∧ ∀ q ∈ D, a q ≤ u q)
    {B : E → ℝ} (hb : ContinuousOn B D) (he : B p = F p)
    (hs : ∀ q ∈ D, q ≠ p → B q < F q)
    (hm : ∀ q ∈ D, u q - B q ≤ u p - B p)
    (ht : ∀ r < u p, ∃ a ∈ A, r < a p) :
    ∃ a ∈ A, ∃ q ∈ D, IsLocalMax (a - F) q := by
  let : ProperSpace E := FiniteDimensional.proper ℝ E
  obtain ⟨R,hR,hB⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hD
  have hne : (sphere p R).Nonempty := NormedSpace.sphere_nonempty.mpr hR.le
  have hsB : sphere p R ⊆ D := sphere_subset_closedBall.trans hB
  obtain ⟨w,hw,hmin⟩ := (isCompact_sphere p R).exists_isMinOn hne ((hf.sub hb).mono hsB)
  have hw' : w ≠ p := by
    intro e
    have hz : dist w p = R := hw
    rw [e,dist_self] at hz
    exact hR.ne hz
  obtain ⟨a,ha',hp⟩ := ht (u p - (F w - B w)) (sub_lt_self _ (sub_pos.mpr (hs w (hsB hw) hw')))
  obtain ⟨hc,hle⟩ := ha a ha'
  obtain ⟨q,hq,hmax⟩ := (isCompact_closedBall p R).exists_isMaxOn
    (nonempty_closedBall.mpr hR.le) ((hc.sub hf).mono hB)
  have hi : q ∈ ball p R := by
    apply lt_of_le_of_ne (show dist q p ≤ R from hq)
    intro e
    have h₁ : F w - B w ≤ F q - B q := hmin (show q ∈ sphere p R from e)
    have h₂ : a p - F p ≤ a q - F q := hmax (mem_closedBall_self hR.le)
    linarith [hle q (hB hq),hm q (hB hq)]
  exact ⟨a,ha',q,hB hq,hmax.isLocalMax (mem_of_superset (isOpen_ball.mem_nhds hi) ball_subset_closedBall)⟩

end ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic
end

noncomputable section
open Filter Set Topology
open scoped Manifold ContDiff
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
namespace ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y] {Ω : Forms n Y} {u v : Y → ℝ}


variable [CompactSpace Y]

private theorem continuous_second {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → ℝ} {p : E} (hf : ContDiffAt ℝ 2 F p) (v : E) :
    ContinuousAt (fun x => fderiv ℝ (fderiv ℝ F) x v v) p := by
  have h₁ : ContDiffAt ℝ 1 (fderiv ℝ F) p := hf.fderiv_right (by norm_num)
  have h₂ : ContDiffAt ℝ 0 (fderiv ℝ (fderiv ℝ F)) p := h₁.fderiv_right (by norm_num)
  exact (h₂.continuousAt.clm_apply continuousAt_const).clm_apply continuousAt_const

/-- A smooth upper touching function on the strip has nonnegative
mixed Levi form. The envelope is only a supremum and is not assumed
to be twice differentiable or to have a maximizing path. -/
theorem envelope_test (hu : Endpoint Ω u) (hv : Endpoint Ω v) (c : Patch n Y)
    {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) {z : Coord n} (hz : z ∈ c.dom)
    {F : ℝ × Coord n → ℝ} (hF : ContDiffAt ℝ ∞ F (t,z))
    (htest : IsLocalMax (localPath c (envelope Ω u v) - F) (t,z)) :
    Mixed Ω c F (t,z) := by
  intro r s w
  let p := (t,z)
  let U := localPath c (envelope Ω u v)
  let V := Ioo (0:ℝ) 1 ×ˢ c.dom
  let d := (r,w)
  let e := (s,Complex.I • w)
  have hp : p ∈ V := ⟨ht,hz⟩
  have op : IsOpen V := isOpen_Ioo.prod c.openDom
  have hf : ContDiffAt ℝ 2 F p := hF.of_le (by simp)
  obtain ⟨G,hg,he,hlt,hh⟩ := strict_support hf
  let Q := fun q : ℝ × Coord n =>
    2 * Ω c q.2 w (Complex.I • w) + fderiv ℝ (fderiv ℝ G) q d d + fderiv ℝ (fderiv ℝ G) q e e
  suffices 0 ≤ Q p by
    unfold Q at this
    rw [hh,hh] at this
    exact this
  by_contra! hneg
  have h₁ : ContinuousAt (fun q : ℝ × Coord n => Ω c q.2 w (Complex.I • w)) p := by
    have hb : ContinuousAt (Ω c) p.2 :=
      (hu.base.1 c).1.continuousOn.continuousAt (c.openDom.mem_nhds hz)
    exact ((hb.comp continuousAt_snd).clm_apply continuousAt_const).clm_apply continuousAt_const
  have hQ : ContinuousAt Q p :=
    ((continuousAt_const.mul h₁).add (continuous_second hg d)).add (continuous_second hg e)
  let D := {q | q ∈ V ∧ Q q < 0 ∧ U q - F q ≤ U p - F p ∧
    ContDiffAt ℝ 2 G q ∧ ContDiffAt ℝ 2 F q}
  have hD : D ∈ 𝓝 p := by
    have hupp : ∀ᶠ q in 𝓝 p, U q - F q ≤ U p - F p := htest
    filter_upwards [op.mem_nhds hp,hQ.eventually (Iio_mem_nhds hneg),hupp,
      hg.eventually (by simp),hf.eventually (by simp)] with q ha hb hc hd hi
    exact ⟨ha,hb,hc,hd,hi⟩
  let A := {f | ∃ a, Subgeodesic Ω u v a ∧ localPath c a = f}
  have ha : ∀ f ∈ A, ContinuousOn f D ∧ ∀ q ∈ D, f q ≤ U q := by
    rintro _ ⟨a,ha,rfl⟩
    exact ⟨(ha.smooth c).continuousOn.mono (fun _ h => h.1),
      fun q hq => ha.le_envelope (Ioo_subset_Icc_self hq.1.1) _⟩
  have hs : ∀ b < U p, ∃ f ∈ A, b < f p := by
    intro b hb
    obtain ⟨_,⟨a,ha,rfl⟩,h⟩ :=
      exists_lt_of_lt_csSup (values_nonempty hu hv t (c.param z)) hb
    exact ⟨_,⟨_,ha,rfl⟩,h⟩
  have hgc : ContinuousOn G D := fun _ h => h.2.2.2.1.continuousAt.continuousWithinAt
  have hfc : ContinuousOn F D := fun _ h => h.2.2.2.2.continuousAt.continuousWithinAt
  obtain ⟨_,⟨a,ha,rfl⟩,q,hq,hm⟩ := near_contact hD hgc ha hfc he.symm
    (fun q _ h => hlt q h) (fun _ h => h.2.2.1) hs
  have hd : ContDiffAt ℝ 2 (localPath c a) q :=
    ((ha.smooth c).contDiffAt (op.mem_nhds hq.1)).of_le (by simp)
  have hineq := hessian_upper hq.2.2.2.1 hd hm
  have hlo := ha.mixed c q hq.1 r s w
  exact (not_le.mpr hq.2.1) (hlo.trans
    (add_le_add (add_le_add le_rfl (hineq d)) (hineq e)))

end ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic
end
