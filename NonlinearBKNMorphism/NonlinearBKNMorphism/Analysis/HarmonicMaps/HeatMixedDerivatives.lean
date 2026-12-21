import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

noncomputable section
open MeasureTheory Filter Set
open scoped ContDiff Topology Interval
namespace ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parametrix

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {I : Set ℝ} {U : Set E} {w g : ℝ × E → F} {n : ℕ}

/-- The spatial derivative of a time-dependent map in product coordinates. -/
def spaceD (w : ℝ × E → F) (p : ℝ × E) : E →L[ℝ] F :=
  fderiv ℝ (fun y => w (p.1,y)) p.2

/-- The time equation can be differentiated in space if the differentiated
right hand side is jointly continuous. No time derivative of the spatial
gradient is assumed. -/
theorem mixedDerivative [CompleteSpace F]
    (hI : IsOpen I) (hU : IsOpen U)
    (he : ∀ t ∈ I, ∀ x ∈ U, HasDerivAt (fun s => w (s,x)) (g (t,x)) t)
    (hw : ∀ t ∈ I, ∀ x ∈ U, DifferentiableAt ℝ (fun y => w (t,y)) x)
    (hg : ∀ t ∈ I, ∀ x ∈ U, DifferentiableAt ℝ (fun y => g (t,y)) x)
    (hc : ContinuousOn g (I ×ˢ U)) (hd : ContinuousOn (spaceD g) (I ×ˢ U))
    (t : ℝ) (ht : t ∈ I) (x : E) (hx : x ∈ U) :
    HasDerivAt (fun s => spaceD w (s,x)) (spaceD g (t,x)) t := by
  have hd' : ContinuousOn (fun r => spaceD g (r,x)) I :=
    hd.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ hr => ⟨hr,hx⟩)
  have h₀ := intervalIntegral.integral_hasDerivAt_right
    (f:=fun r => spaceD g (r,x)) (a:=t) (b:=t)
    (by simp) (hd'.stronglyMeasurableAtFilter hI t ht)
    (hd'.continuousAt (hI.mem_nhds ht))
  have h₁ := h₀.add_const (spaceD w (t,x))
  apply h₁.congr_of_eventuallyEq
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp (hI.mem_nhds ht)
  filter_upwards [Metric.ball_mem_nhds t hε] with s hs
  have hu : [[t,s]] ⊆ I :=
    ((convex_ball t ε).ordConnected.uIcc_subset (Metric.mem_ball_self hε) hs).trans hball
  have H₁ : ContinuousOn (Function.uncurry (fun y r => g (r,y))) (U ×ˢ [[t,s]]) :=
    hc.comp continuous_swap.continuousOn (fun _ hp => ⟨hu hp.2,hp.1⟩)
  have H₂ : ContinuousOn (fun p : E × ℝ => spaceD g (p.2,p.1)) (U ×ˢ [[t,s]]) :=
    hd.comp continuous_swap.continuousOn (fun _ hp => ⟨hu hp.2,hp.1⟩)
  have hF := intervalIntegral.hasFDerivAt_integral_of_continuousOn_fderiv
    (𝕜:=ℝ) (μ:=volume) (f:=fun y r => g (r,y)) (a:=t) (b:=s) (hU.mem_nhds hx)
    H₁ (fun r hr y hy => (hg r (hu hr) y hy).differentiableWithinAt) H₂
  have hF' := hF.add (hw t ht x hx).hasFDerivAt
  refine (hF'.congr_of_eventuallyEq (f₁:=fun y => w (s,y)) ?_).fderiv
  filter_upwards [hU.mem_nhds hx] with y hy
  have hcg : ContinuousOn (fun r => g (r,y)) [[t,s]] :=
    hc.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ hr => ⟨hu hr,hy⟩)
  change w (s,y) = (∫ r in t..s, g (r,y)) + w (t,y)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f:=fun r => w (r,y)) (fun r hr => he r (hu hr) y hy) hcg.intervalIntegrable]
  exact (sub_add_cancel _ _).symm

private def jointD (w g : ℝ × E → F) (p : ℝ × E) : (ℝ × E) →L[ℝ] F :=
  (ContinuousLinearMap.fst ℝ ℝ E).smulRight (g p) +
    (spaceD w p).comp (ContinuousLinearMap.snd ℝ ℝ E)

/-- At a point, continuity of the time derivative on the cylinder and
differentiability of that spatial slice suffice for a total differential. -/
private theorem jointDerivative (hI : IsOpen I) (hU : IsOpen U)
    (he : ∀ t ∈ I, ∀ x ∈ U, HasDerivAt (fun s => w (s,x)) (g (t,x)) t)
    (hc : ContinuousOn g (I ×ˢ U)) {p : ℝ × E} (hp : p ∈ I ×ˢ U)
    (hw : DifferentiableAt ℝ (fun y => w (p.1,y)) p.2) :
    HasFDerivAt w (jointD w g p) p := by
  rw [hasFDerivAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro c hc'
  have hc₂ := half_pos hc'
  have hd := (Asymptotics.isLittleO_iff.mp hw.hasFDerivAt.isLittleO hc₂)
  have hnear : ∀ᶠ q in 𝓝 p, q ∈ I ×ˢ U ∧ ‖g q - g p‖ < c/2 := by
    have hn := (hI.prod hU).mem_nhds hp
    filter_upwards [hn, (hc.continuousAt hn).eventually
      (Metric.ball_mem_nhds (g p) hc₂)] with q hq hq'
    exact ⟨hq,by simpa [Metric.mem_ball,dist_eq_norm] using hq'⟩
  obtain ⟨δ,hδ,hb⟩ := Metric.eventually_nhds_iff_ball.mp hnear
  filter_upwards [Metric.ball_mem_nhds p hδ,continuous_snd.continuousAt.eventually hd]
    with q hq hq'
  have hdist : ‖q.1-p.1‖ < δ ∧ ‖q.2-p.2‖ < δ := by
    simpa [Metric.mem_ball,dist_eq_norm,Prod.norm_def] using hq
  have hclose (s) (hs : s ∈ Metric.ball p.1 δ) :
      (s,q.2) ∈ I ×ˢ U ∧ ‖g (s,q.2) - g p‖ < c/2 := by
    apply hb
    simpa [Metric.mem_ball,dist_eq_norm,Prod.norm_def] using
      And.intro (show ‖s-p.1‖ < δ by simpa [Metric.mem_ball,dist_eq_norm] using hs) hdist.2
  let f (s : ℝ) := w (s,q.2) - s • g p
  have hdf (s) (hs : s ∈ Metric.ball p.1 δ) :
      HasDerivWithinAt f (g (s,q.2) - g p) (Metric.ball p.1 δ) s := by
    have hsp := (hclose s hs).1
    have HH := (he s hsp.1 q.2 hsp.2).sub ((hasDerivAt_id' s).smul_const (g p))
    rw [one_smul] at HH
    exact HH.hasDerivWithinAt
  have hfn := (convex_ball p.1 δ).norm_image_sub_le_of_norm_hasDerivWithin_le hdf
    (fun s hs => (hclose s hs).2.le) (Metric.mem_ball_self hδ)
    (show q.1 ∈ Metric.ball p.1 δ from by simpa [Metric.mem_ball,dist_eq_norm] using hdist.1)
  have ha : ‖q.1-p.1‖ ≤ ‖q-p‖ := le_max_left _ _
  have hb' : ‖q.2-p.2‖ ≤ ‖q-p‖ := le_max_right _ _
  change ‖w q - w p - ((q.1 - p.1) • g p + spaceD w p (q.2-p.2))‖ ≤ c * ‖q-p‖
  rw [show w q - w p - ((q.1 - p.1) • g p + spaceD w p (q.2-p.2)) =
      (f q.1 - f p.1) + (w (p.1,q.2) - w p - spaceD w p (q.2-p.2)) by
        simp only [f,sub_smul,Prod.mk.eta]; abel]
  refine (norm_add_le _ _).trans ((add_le_add
    (hfn.trans (mul_le_mul_of_nonneg_left ha hc₂.le))
    (hq'.trans (mul_le_mul_of_nonneg_left hb' hc₂.le))).trans ?_)
  rw [← add_mul,add_halves]

/-- Gain one order of joint differentiability from the derivatives in each variable. -/
theorem jointStep (hI : IsOpen I) (hU : IsOpen U)
    (he : ∀ t ∈ I, ∀ x ∈ U, HasDerivAt (fun s => w (s,x)) (g (t,x)) t)
    (hw : ∀ t ∈ I, ∀ x ∈ U, DifferentiableAt ℝ (fun y => w (t,y)) x)
    (hg : ContDiffOn ℝ n g (I ×ˢ U)) (hd : ContDiffOn ℝ n (spaceD w) (I ×ˢ U)) :
    ContDiffOn ℝ (n+1 : ℕ) w (I ×ˢ U) := by
  have h (p) (hp : p ∈ I ×ˢ U) := jointDerivative hI hU he hg.continuousOn hp
    (hw p.1 hp.1 p.2 hp.2)
  have hJ : ContDiffOn ℝ n (jointD w g) (I ×ˢ U) :=
    (contDiffOn_const.smulRight hg).add (hd.clm_comp contDiffOn_const)
  rw [Nat.cast_add,Nat.cast_one,contDiffOn_succ_iff_fderiv_of_isOpen (hI.prod hU)]
  exact ⟨fun p hp => (h p hp).differentiableAt.differentiableWithinAt,
    fun hw' => by simp at hw',hJ.congr fun p hp => (h p hp).fderiv⟩

end ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parametrix
end
