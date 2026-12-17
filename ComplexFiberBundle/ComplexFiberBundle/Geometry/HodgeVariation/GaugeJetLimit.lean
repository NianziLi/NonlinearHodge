import Mathlib
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace ComplexFiberBundle.Geometry.HodgeVariation.GaugeIso

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {E : Type*} [NormedAddCommGroup E]
    {F : ℕ → ℂ → E} {f : ℂ → E} {U : Set ℂ}

theorem joint_at_point {z : ℂ}
    (h : Tendsto (fun p : ℕ × ℂ => F p.1 p.2) (atTop ×ˢ 𝓝 z) (𝓝 (f z))) :
    Tendsto (fun n => F n z) atTop (𝓝 (f z)) :=
  h.comp ((tendsto_id : Tendsto id (atTop : Filter ℕ) atTop).prodMk
    (tendsto_const_nhds (x := z)))

theorem joint_locally_uniform (ho : IsOpen U)
    (h : ∀ z ∈ U, Tendsto (fun p : ℕ × ℂ => F p.1 p.2)
      (atTop ×ˢ 𝓝 z) (𝓝 (f z))) : TendstoLocallyUniformlyOn F f atTop U := by
  rw [Metric.tendstoLocallyUniformlyOn_iff]
  intro ε hε z hz
  have he := (h z hz).eventually (ball_mem_nhds (f z) (half_pos hε))
  obtain ⟨a,ha,b,hb,hs⟩ := eventually_prod_iff.mp he
  let V := {w | b w} ∩ U
  have hv : V ∈ 𝓝 z := inter_mem hb (ho.mem_nhds hz)
  refine ⟨V,mem_nhdsWithin_of_mem_nhds hv,?_⟩
  filter_upwards [ha] with n hn
  intro w hw
  have e : dist (f w) (f z) ≤ ε/2 := by
    apply le_of_tendsto ((joint_at_point (F := F) (f := f) (h w hw.2)).dist
      (tendsto_const_nhds (x := f z)))
    filter_upwards [ha] with m hm
    exact (mem_ball.mp (hs hm hw.1)).le
  have e' : dist (f z) (F n w) < ε/2 := by
    rw [dist_comm]
    exact mem_ball.mp (hs hn hw.1)
  exact (dist_triangle _ _ _).trans_lt ((add_lt_add_of_le_of_lt e e').trans_eq (add_halves ε))

/-- Joint convergence at a moving point of an interior chart from a
uniform limit on a compact neighborhood. -/
theorem uniform_joint_limit (h : TendstoUniformlyOn F f atTop U)
    (hc : ContinuousOn f U) {z : ℂ} (hz : U ∈ 𝓝 z) :
    Tendsto (fun p : ℕ × ℂ => F p.1 p.2) (atTop ×ˢ 𝓝 z) (𝓝 (f z)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hv := (hc.continuousAt hz).eventually (ball_mem_nhds (f z) (half_pos hε))
  filter_upwards [tendsto_fst.eventually (Metric.tendstoUniformlyOn_iff.mp h _ (half_pos hε)),
    tendsto_snd.eventually hv, tendsto_snd.eventually (show ∀ᶠ w in 𝓝 z, w ∈ U from hz)]
    with p hp hq hr
  have h₁ := hp p.2 hr
  rw [dist_comm] at h₁
  exact (dist_triangle _ _ _).trans_lt
    ((add_lt_add h₁ (mem_ball.mp hq)).trans_eq (add_halves ε))

variable [NormedSpace ℂ E]

theorem eventual_holomorphic_near
    (hh : ∀ z ∈ U, ∀ᶠ p : ℕ × ℂ in atTop ×ˢ 𝓝 z, DifferentiableAt ℂ (F p.1) p.2)
    (ho : IsOpen U) {z : ℂ} (hz : z ∈ U) :
    ∃ V : Set ℂ, IsOpen V ∧ z ∈ V ∧ V ⊆ U ∧
      ∀ᶠ n in atTop, DifferentiableOn ℂ (F n) V := by
  obtain ⟨a,ha,b,hb,hs⟩ := eventually_prod_iff.mp (hh z hz)
  obtain ⟨V,hV,hopen,hz'⟩ := _root_.eventually_nhds_iff.mp
    (hb.and (show ∀ᶠ w in 𝓝 z, w ∈ U from ho.mem_nhds hz))
  exact ⟨V,hopen,hz',fun y hy => (hV y hy).2, ha.mono fun _ hn y hy =>
    (hs hn (hV y hy).1).differentiableWithinAt⟩

variable [CompleteSpace E]

theorem holomorphic_limit (ho : IsOpen U) (hc : TendstoLocallyUniformlyOn F f atTop U)
    (hh : ∀ z ∈ U, ∀ᶠ p : ℕ × ℂ in atTop ×ˢ 𝓝 z, DifferentiableAt ℂ (F p.1) p.2)
    {z : ℂ} (hz : z ∈ U) : DifferentiableAt ℂ f z := by
  obtain ⟨V,hV,hz',hs,hd⟩ := eventual_holomorphic_near hh ho hz
  exact ((hc.mono hs).differentiableOn hd hV).differentiableAt (hV.mem_nhds hz')

/-- Moving domains are allowed. One fixed neighborhood of each point is
enough for convergence of all complex derivatives. -/
theorem holomorphic_jet_limit (ho : IsOpen U) (hc : TendstoLocallyUniformlyOn F f atTop U)
    (hh : ∀ z ∈ U, ∀ᶠ p : ℕ × ℂ in atTop ×ˢ 𝓝 z, DifferentiableAt ℂ (F p.1) p.2)
    (k : ℕ) : TendstoLocallyUniformlyOn (fun n => iteratedDeriv k (F n))
      (iteratedDeriv k f) atTop U := by
  rw [ho.tendstoLocallyUniformlyOn_iff_forall_tendsto]
  intro z hz
  obtain ⟨V,hV,hz',hs,hd⟩ := eventual_holomorphic_near hh ho hz
  have aux (l : ℕ) : TendstoLocallyUniformlyOn (fun n => iteratedDeriv l (F n))
      (iteratedDeriv l f) atTop V ∧
      ∀ᶠ n in atTop, DifferentiableOn ℂ (iteratedDeriv l (F n)) V := by
    induction l with
    | zero => simpa only [iteratedDeriv_zero] using And.intro (hc.mono hs) hd
    | succ l ih =>
      simp only [iteratedDeriv_succ]
      exact ⟨ih.1.deriv ih.2 hV,ih.2.mono fun _ h => (h.analyticOnNhd hV).deriv.differentiableOn⟩
  exact hV.tendstoLocallyUniformlyOn_iff_forall_tendsto.mp (aux k).1 z hz'

end ComplexFiberBundle.Geometry.HodgeVariation.GaugeIso
end
