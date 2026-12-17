import ComplexFiberBundle.Geometry.Mabuchi.BergmanWeightBounds
import ComplexFiberBundle.Geometry.Mabuchi.BergmanKernelContinuity

noncomputable section
open Filter Set Metric
open scoped Topology ContDiff
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
namespace ComplexFiberBundle.Geometry.Mabuchi.Bergman

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {T : Set ℝ} {n N : ℕ} {r R M ε : ℝ} {z w : Coord n} {p : ℝ × Coord n}
    {φ ψ : ℝ × Coord n → ℝ}

/-- A scale chosen independently of the space-time center. -/
theorem domain_scale (R : ℝ) (hr : 0 < r) :
    ∀ᶠ N : ℕ in atTop, (N:ℝ)⁻¹ * (R+2) < r/2 := by
  have ht : Tendsto (fun N : ℕ => (N:ℝ)⁻¹ * (R+2)) atTop (𝓝 0) := by
    have hi : Tendsto (fun N : ℕ => (N:ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    simpa only [zero_mul] using hi.mul_const (R+2)
  exact ht.eventually (gt_mem_nhds (half_pos hr))

/-- The same enlarged chart works for all nearby spatial centers.
The time coordinate may vary throughout the prescribed set. -/
theorem domain_near (hN : (N:ℝ)⁻¹ * (R+2) < r/2)
    (hp : p ∈ T ×ˢ closedBall z r)
    {t : ℝ} (ht : t ∈ T) {x : Coord n} (hx : x ∈ ball p.2 (r/2))
    (hw : w ∈ closedBall 0 (R+2)) :
    (t,x+(N:ℝ)⁻¹ • w) ∈ T ×ˢ ball z (2*r) := by
  have hd : dist (x+(N:ℝ)⁻¹ • w) x < r/2 := by
    rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    rw [mem_closedBall,dist_zero_right] at hw
    exact (mul_le_mul_of_nonneg_left hw (by positivity)).trans_lt hN
  refine ⟨ht,mem_ball.mpr ?_⟩
  change dist (x+(N:ℝ)⁻¹ • w) z < _
  linarith only [hd,mem_ball.mp hx,mem_closedBall.mp hp.2,
    dist_triangle (x+(N:ℝ)⁻¹ • w) x z,dist_triangle x p.2 z]

theorem domain_point (hr : 0 < r) (hN : (N:ℝ)⁻¹ * (R+2) < r/2)
    (hp : p ∈ T ×ˢ closedBall z r)
    (hw : w ∈ closedBall 0 (R+2)) :
    (p.1,p.2+(N:ℝ)⁻¹ • w) ∈ T ×ˢ closedBall z (2*r) :=
  ⟨hp.1,ball_subset_closedBall
    (domain_near hN hp hp.1 (mem_ball_self (half_pos hr)) hw).2⟩

theorem shifted_domain (T : Set ℝ) (z : Coord n) (hr : 0 < r) (R : ℝ) :
    ∀ᶠ N : ℕ in atTop, ∀ p ∈ T ×ˢ closedBall z r,
      (∀ w ∈ closedBall (0 : Coord n) (R+2),
        (p.1,p.2+(N:ℝ)⁻¹ • w) ∈ T ×ˢ closedBall z (2*r)) ∧
      ∀ t ∈ T, ∀ x ∈ ball p.2 (r/2), ∀ w ∈ closedBall (0 : Coord n) (R+2),
        (t,x+(N:ℝ)⁻¹ • w) ∈ T ×ˢ ball z (2*r) := by
  filter_upwards [domain_scale R hr] with N hN
  exact fun _ hp => ⟨fun _ hw => domain_point hr hN hp hw,
    fun _ ht _ hx _ hw => domain_near hN hp ht hx hw⟩


/-- Joint continuity holds even for centers at the endpoints, using
the restricted topology of the smaller closed strip. -/
theorem familyWeight_joint (hr : 0 < r) (hR : 1 ≤ R)
    (hc : ContinuousOn φ (T ×ˢ closedBall z (2*r)))
    (hb : ∀ p ∈ T ×ˢ closedBall z (2*r), |φ p| ≤ M)
    (hN : (N:ℝ)⁻¹ * (R+2) < r/2) (hN' : 1 ≤ N) (hM : M+1 ≤ (N:ℝ)^2) :
    Continuous (fun q : ↥(T ×ˢ closedBall z r) × Coord n =>
      familyWeight R N φ q.1.val q.2) := by
  let Z := ↥(T ×ˢ closedBall z r)
  let f := fun q : Z × Coord n => (q.1.val.1,q.1.val.2 + (N:ℝ)⁻¹ • q.2)
  let b := fun q : Z × Coord n => (N:ℝ)^4 * (radiusSq q.2 - R^2)
  have hf : Continuous f := by
    have hy : Continuous (fun y : Z × Coord n => y.1.val) :=
      continuous_subtype_val.comp continuous_fst
    have hv : Continuous (fun y : Z × Coord n => (N:ℝ)⁻¹ • y.2) :=
      (show Continuous (fun y : Z × Coord n => y.2) from continuous_snd).const_smul (N:ℝ)⁻¹
    exact hy.fst.prodMk (hy.snd.add hv)
  have hb' : Continuous b :=
    continuous_const.mul (((continuous_radiusSq n).comp continuous_snd).sub continuous_const)
  have hnorm : Continuous (fun q : Z × Coord n => ‖q.2‖) := continuous_snd.norm
  apply continuous_iff_continuousAt.mpr
  intro q
  by_cases hq : ‖q.2‖ < R+2
  · have hw : ∀ᶠ y in 𝓝 q, y.2 ∈ closedBall (0:Coord n) (R+2) := by
      filter_upwards [(hnorm.continuousAt (x:=q)).tendsto.eventually (gt_mem_nhds hq)] with y hy
      exact mem_closedBall.mpr ((dist_zero_right y.2).trans_le hy.le)
    have hm : ∀ᶠ y in 𝓝 q, f y ∈ T ×ˢ closedBall z (2*r) :=
      hw.mono fun y hy => domain_point hr hN y.1.property hy
    have hφ : ContinuousAt (φ ∘ f) q :=
      (hc (f q) hm.self_of_nhds).tendsto.comp
        (tendsto_nhdsWithin_iff.mpr ⟨hf.continuousAt.tendsto,hm⟩)
    have h : ContinuousAt (fun y => regularMax ((N:ℝ)^2 * φ (f y),b y)) q :=
      regularMax_smooth.continuous.continuousAt.comp
        ((continuousAt_const.mul hφ).prodMk_nhds hb'.continuousAt)
    apply h.congr_of_eventuallyEq
    filter_upwards [hw] with y hy
    exact cutoff_local N (fun w => φ (y.1.val.1,y.1.val.2 + (N:ℝ)⁻¹ • w)) hy
  · apply (hb'.continuousAt (x:=q)).congr_of_eventuallyEq
    have hlarge : R+1 < ‖q.2‖ := by linarith
    filter_upwards [(hnorm.continuousAt (x:=q)).tendsto.eventually (lt_mem_nhds hlarge)] with y hy
    exact cutoff_outside (F:=fun w => φ (y.1.val.1,y.1.val.2 + (N:ℝ)⁻¹ • w))
      hR hN' hM (fun _ hw => hb _ (domain_point hr hN y.1.property hw)) hy.le

theorem familyWeight_continuous_on (T : Set ℝ) (hr : 0 < r) (hR : 1 ≤ R)
    (hc : ContinuousOn φ (T ×ˢ closedBall z (2*r)))
    (hb : ∀ p ∈ T ×ˢ closedBall z (2*r), |φ p| ≤ M) :
    ∀ᶠ N : ℕ in atTop, ∀ p ∈ T ×ˢ closedBall z r,
      Continuous (familyWeight R N φ p) := by
  filter_upwards [domain_scale R hr,cutoff_threshold M] with N hN hM
  intro p hp
  let C : Coord n → ↥(T ×ˢ closedBall z r) := fun _ => ⟨p,hp⟩
  exact (familyWeight_joint hr hR hc hb hN hM.1 hM.2).comp
    ((show Continuous C from continuous_const).prodMk continuous_id)

theorem familyWeight_continuous (hr : 0 < r) (hR : 1 ≤ R)
    (hc : ContinuousOn φ (Icc (0:ℝ) 1 ×ˢ closedBall z (2*r)))
    (hb : ∀ p ∈ Icc (0:ℝ) 1 ×ˢ closedBall z (2*r), |φ p| ≤ M) :
    ∀ᶠ N : ℕ in atTop, ∀ p ∈ Icc (0:ℝ) 1 ×ˢ closedBall z r,
      Continuous (familyWeight R N φ p) :=
  familyWeight_continuous_on _ hr hR hc hb

theorem logKernel_familyWeight_continuousOn (hr : 0 < r) (hR : 1 ≤ R)
    (hc : ContinuousOn φ (T ×ˢ closedBall z (2*r)))
    (hb : ∀ p ∈ T ×ˢ closedBall z (2*r), |φ p| ≤ M) :
    ∀ᶠ N : ℕ in atTop, ContinuousOn (fun p => logKernel (familyWeight R N φ p))
      (T ×ˢ closedBall z r) := by
  filter_upwards [domain_scale R hr,cutoff_threshold M] with N hN hM
  let Z := ↥(T ×ˢ closedBall z r)
  let u := fun x : Z => familyWeight R N φ x.val
  have h := continuous_of_compact_perturbation (u:=u)
    (familyWeight_joint hr hR hc hb hN hM.1 hM.2)
    (isCompact_closedBall (0:Coord n) (R+2)) (by
      intro s t w hw
      simp only [mem_closedBall,dist_zero_right] at hw
      unfold u familyWeight cutoff
      split
      · contradiction
      · rfl)
  exact continuousOn_iff_continuous_domRestrict.mpr h.1

/-- The extension of the local weights has a common tail. A uniform
error in the input gives exactly the expected N² factor, independently
of the spatial center. -/
theorem logKernel_familyWeight_bound (hr : 0 < r)
    (hN : (N:ℝ)⁻¹ * (R+2) < r/2) (hp : p ∈ T ×ˢ closedBall z r)
    (hε : 0 ≤ ε) (he : ∀ q ∈ T ×ˢ closedBall z (2*r), |φ q-ψ q| ≤ ε) :
    |logKernel (familyWeight R N φ p) - logKernel (familyWeight R N ψ p)| ≤ (N:ℝ)^2 * ε := by
  apply abs_logKernel_sub_le
  unfold familyWeight
  exact cutoff_lipschitz N hε (fun _ hw => he _ (domain_point hr hN hp hw))

theorem logKernel_familyWeight_lipschitz (T : Set ℝ) (hr : 0 < r) (R : ℝ) (z : Coord n) :
    ∀ᶠ N : ℕ in atTop, ∀ φ ψ : ℝ × Coord n → ℝ, ∀ ε : ℝ, 0 ≤ ε →
      (∀ q ∈ T ×ˢ closedBall z (2*r), |φ q-ψ q| ≤ ε) →
      ∀ p ∈ T ×ˢ closedBall z r,
        |logKernel (familyWeight R N φ p) - logKernel (familyWeight R N ψ p)| ≤ (N:ℝ)^2 * ε := by
  filter_upwards [domain_scale R hr] with N hN
  exact fun _ _ _ hε he _ hp => logKernel_familyWeight_bound hr hN hp hε he

end ComplexFiberBundle.Geometry.Mabuchi.Bergman
end
