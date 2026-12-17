import ComplexFiberBundle.Geometry.Mabuchi.BergmanKernelPsh
import ComplexFiberBundle.Geometry.Mabuchi.BergmanAffineLine
import ComplexFiberBundle.Geometry.Mabuchi.BergmanWeightBounds
import ComplexFiberBundle.Geometry.Mabuchi.BergmanTail

noncomputable section
open Set Filter MeasureTheory Topology Metric
open scoped ContDiff ComplexConjugate ENNReal InnerProductSpace
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
namespace ComplexFiberBundle.Geometry.Mabuchi.Bergman
set_option maxHeartbeats 2400000
variable {n : ℕ}

open ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic

variable {R M : ℝ} {N : ℕ} {p : StripPoint n} {f : StripPoint n → ℝ}

theorem good_familyWeight (hR : 1 ≤ R) (hN : 1 ≤ N) (hM : M+1 ≤ (N:ℝ)^2)
    (hb : ∀ᶠ q in 𝓝 p, ∀ w ∈ closedBall (0 : Coord n) (R+2),
      |f (q.1,q.2+(N:ℝ)⁻¹ • w)| ≤ M)
    (hs : ∀ w ∈ closedBall (0 : Coord n) (R+2),
      ContDiffAt ℝ ∞ f (p.1,p.2+(N:ℝ)⁻¹ • w) ∧
      ∀ a b v, 0 ≤ mixedValue 0 f (p.1,p.2+(N:ℝ)⁻¹ • w) a b v) :
    GoodWeight (familyWeight R N f) p := by
  let χ := familyWeight R N f
  let Y := fun w : Coord n => (N:ℝ)^4 * (radiusSq w-R^2)
  have hy : ContDiff ℝ ∞ Y :=
    contDiff_const.mul ((smooth_radiusSq n).sub contDiff_const)
  have hout : ∀ᶠ q in 𝓝 p, ∀ w : Coord n, R+1 ≤ ‖w‖ → χ q w = Y w := by
    filter_upwards [hb] with q hq w hw
    exact cutoff_outside hR hN hM (F := fun u => f (q.1,q.2+(N:ℝ)⁻¹ • u)) hq hw
  have hfar (w : Coord n) (hw : R+1 < ‖w‖) :
      χ.uncurry =ᶠ[𝓝 (p,w)] (fun x => Y x.2) := by
    have hc : Continuous (fun x : StripPoint n × Coord n => ‖x.2‖) := continuous_snd.norm
    filter_upwards [continuousAt_fst.eventually hout,
      hc.continuousAt.eventually (lt_mem_nhds hw)] with x hx hx'
    exact hx x.2 (le_of_lt hx')
  have hinner (x : StripPoint n × Coord n) (hx : x.2 ∈ closedBall 0 (R+2)) :
      χ.uncurry x =
        regularMax ((N:ℝ)^2 * f (x.1.1,x.1.2+(N:ℝ)⁻¹ • x.2),Y x.2) :=
    cutoff_local N (fun z => f (x.1.1,x.1.2+(N:ℝ)⁻¹ • z)) hx
  have hsm (w : Coord n) : ContDiffAt ℝ ∞ χ.uncurry (p,w) := by
    by_cases hw : R+1 < ‖w‖
    · exact (hy.contDiffAt.comp _ contDiffAt_snd).congr_of_eventuallyEq (hfar w hw)
    have hw' : w ∈ ball (0:Coord n) (R+2) := by rw [mem_ball,dist_zero_right]; linarith
    let A := fun x : StripPoint n × Coord n => (x.1.1,x.1.2+(N:ℝ)⁻¹ • x.2)
    have ha : ContDiff ℝ ∞ A := by unfold A; fun_prop
    have hfg : ContDiffAt ℝ ∞ f (A (p,w)) := (hs w (ball_subset_closedBall hw')).1
    have hya : ContDiffAt ℝ ∞ (fun x : StripPoint n × Coord n => Y x.2) (p,w) :=
      (hy.comp contDiff_snd).contDiffAt
    have hk : ContDiffAt ℝ ∞ (fun x : StripPoint n × Coord n =>
        regularMax ((N:ℝ)^2 * f (A x),Y x.2)) (p,w) :=
      regularMax_smooth.contDiffAt.comp (p,w)
        ((contDiffAt_const.mul (hfg.comp (p,w) ha.contDiffAt)).prodMk
          hya)
    refine hk.congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_snd.eventually (isOpen_ball.mem_nhds hw')] with x hx
    exact hinner x (ball_subset_closedBall hx)
  refine ⟨hsm,⟨closedBall 0 (R+1),isCompact_closedBall _ _,?_⟩,?_,?_⟩
  · filter_upwards [hout] with q hq w hw
    rw [mem_closedBall,dist_zero_right] at hw
    exact (hq w ((not_le.mp hw).le)).trans (hout.self_of_nhds w ((not_le.mp hw).le)).symm
  · apply integrable_exp_neg_cutoff (R := R) hN
    · refine continuous_iff_continuousAt.mpr fun w => ?_
      exact (hsm w).continuousAt.comp (f := fun z => (p,z))
        (continuousAt_const.prodMk continuousAt_id)
    · exact cutoff_ge R N _
  · intro a b v w d y
    let L := fun t : ℂ =>
      ((p.1+(t*d).re*a+(t*d).im*b,p.2+(t*d) • v),w+t • y)
    have ho : L 0 = (p,w) := by simp [L]
    have hc : Continuous L := by unfold L; fun_prop
    have ht : Tendsto L (𝓝 0) (𝓝 (p,w)) := ho ▸ hc.tendsto 0
    change 0 ≤ leviT (χ.uncurry ∘ L) 0
    by_cases hw : R+1 < ‖w‖
    · have he := (hfar w hw).comp_tendsto ht
      rw [leviT,he.fderiv.fderiv_eq]
      exact (scaled_radius_levi N R w y).2
    have hw' : w ∈ ball (0:Coord n) (R+2) := by rw [mem_ball,dist_zero_right]; linarith
    have he : χ.uncurry ∘ L =ᶠ[𝓝 (0:ℂ)] fun t =>
        regularMax ((N:ℝ)^2 * f ((L t).1.1,(L t).1.2+(N:ℝ)⁻¹ • (L t).2),Y (L t).2) := by
      filter_upwards [ht.eventually (continuousAt_snd.eventually (isOpen_ball.mem_nhds hw'))] with t hx
      exact hinner (L t) (ball_subset_closedBall hx)
    obtain ⟨h₁,h₂⟩ := hs w (ball_subset_closedBall hw')
    rw [leviT,he.fderiv.fderiv_eq]
    exact (scaled_regularMax_levi p a b v N R w y d h₁ h₂).2

end ComplexFiberBundle.Geometry.Mabuchi.Bergman
end