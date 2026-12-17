import ComplexFiberBundle.Geometry.Mabuchi.MovingKernelCenter
import ComplexFiberBundle.Geometry.Mabuchi.StripKernel

noncomputable section
open MeasureTheory Metric Set Filter ContinuousLinearMap
open scoped ContDiff Topology Convolution NNReal
open NzLean.HolomorphicConnections.FiberSmoothing
open ComplexFiberBundle.Geometry.Mabuchi.LocalRoof
namespace ComplexFiberBundle.Geometry.Mabuchi.BBMoll

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {h D B : ℝ} {κ : E → ℝ} {G : E → V}

/-- Translation estimate for a normalized nonnegative kernel. -/
theorem kernel_shift_bound (hk : Kernel μ h D κ) (hG : Continuous G) (p q : E)
    (hB : 0 ≤ B) (hb : ∀ t ∈ closedBall (0:E) h, ‖G (q-t) - G (p-t)‖ ≤ B) :
    ‖S μ κ G q - S μ κ G p‖ ≤ B := by
  let T := fun y => G (y + (q-p))
  have ht : Continuous T := hG.comp (continuous_id.add continuous_const)
  have he : S μ κ T p = S μ κ G q := by
    unfold S
    rw [convolution_def,convolution_def]
    apply integral_congr_ae
    filter_upwards with t
    unfold T
    rw [show p - t + (q - p) = q - t by abel]
  have h₁ := hk.S_add (ht.sub hG) hG
  rw [sub_add_cancel] at h₁
  rw [← he,h₁,Pi.add_apply,add_sub_cancel_right]
  apply hk.norm_S (ht.sub hG) hB
  intro y hy
  have hm : p-y ∈ closedBall (0:E) h := by
    rw [mem_closedBall,dist_zero_right,norm_sub_rev,← dist_eq_norm]
    exact hy
  have h₀ := hb (p-y) hm
  rw [sub_sub_cancel,show q - (p - y) = y + (q-p) by abel] at h₀
  exact h₀

omit [MeasurableSpace E] [BorelSpace E] in
theorem uniform_shift {f g : E → ℝ} {V : Set E} (hV : IsOpen V)
    {L : E →L[ℝ] E} {c : E → E} (hc : Continuous c) (p : E)
    (he : ∀ y ∈ closedBall (c p) h, L y ∈ V ∧ g =ᶠ[𝓝 (L y)] f) :
    ∀ᶠ q in 𝓝 p, ∀ t ∈ closedBall (0:E) h,
      L (c q - t) ∈ V ∧ g =ᶠ[𝓝 (L (c q - t))] f := by
  let P : Set E := {z | g =ᶠ[𝓝 z] f}
  have hP : IsOpen P := isOpen_iff_mem_nhds.mpr fun _ hz => eventually_eventually_nhds.mpr hz
  let M := fun x : E × E => L (c x.1 - x.2)
  have hM : Continuous M := L.continuous.comp ((hc.comp continuous_fst).sub continuous_snd)
  have hs : ({p} : Set E) ×ˢ closedBall (0:E) h ⊆ M ⁻¹' (V ∩ P) := by
    rintro ⟨q,t⟩ ⟨hq,ht⟩
    change q = p at hq
    subst q
    apply he (c p - t)
    rw [mem_closedBall,dist_eq_norm,sub_right_comm,sub_self,zero_sub,norm_neg]
    rwa [mem_closedBall,dist_zero_right] at ht
  obtain ⟨U,W,hu,_,hu₀,hw,hn⟩ := generalized_tube_lemma isCompact_singleton
    (isCompact_closedBall (0:E) h) ((hV.inter hP).preimage hM) hs
  filter_upwards [hu.mem_nhds (hu₀ (mem_singleton p))] with q hq
  exact fun t ht => hn (show (q,t) ∈ U ×ˢ W from ⟨hq,hw ht⟩)

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem slice_second_of {f : (ℝ × E) → ℝ} {s t : ℝ} {x : E}
    {H : (ℝ × E) → (ℝ × E) →L[ℝ] ℝ}
    (hf : ∀ᶠ z in 𝓝 x, DifferentiableAt ℝ f (s,z))
    (hH : DifferentiableAt ℝ H (t,x))
    (he : ∀ᶠ z in 𝓝 x, ∀ b : E, fderiv ℝ f (s,z) (0,b) = H (t,z) (0,b))
    (a b : E) : fderiv ℝ (fderiv ℝ (fun z => f (s,z))) x a b =
      fderiv ℝ H (t,x) (0,a) (0,b) := by
  let P := (compL ℝ E (ℝ × E) ℝ).flip (inr ℝ ℝ E)
  have heq : fderiv ℝ (fun z => f (s,z)) =ᶠ[𝓝 x] P ∘ (H ∘ fun z => (t,z)) := by
    filter_upwards [hf,he] with z hz h
    refine (hz.hasFDerivAt.comp z (hasFDerivAt_prodMk_right s z)).fderiv.trans ?_
    apply ContinuousLinearMap.ext
    exact h
  rw [heq.fderiv_eq,
    (P.hasFDerivAt.comp x (hH.hasFDerivAt.comp x (hasFDerivAt_prodMk_right t x))).fderiv]
  rfl


end ComplexFiberBundle.Geometry.Mabuchi.BBMoll
end


noncomputable section
open MeasureTheory Metric Set Filter ContinuousLinearMap
open scoped ContDiff Topology Convolution NNReal
open NzLean.HolomorphicConnections.FiberSmoothing
open ComplexFiberBundle.Geometry.Mabuchi.LocalRoof
namespace ComplexFiberBundle.Geometry.Mabuchi.BBMoll

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000


variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure (ℝ × E)} [μ.IsAddHaarMeasure]
    {h D : ℝ} {κ : (ℝ × E) → ℝ} {f g : (ℝ × E) → ℝ}

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem dil_norm_le {s : ℝ} (hs : |s| ≤ 1) (p : ℝ × E) : ‖dil s p‖ ≤ ‖p‖ := by
  rw [dil_apply,Prod.norm_def,Prod.norm_def]
  apply max_le_max _ le_rfl
  rw [norm_mul,Real.norm_eq_abs s]
  exact mul_le_of_le_one_left (norm_nonneg _) hs

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem dil_ball_estimate (hp : 0 < h) (hh : h ≤ 1) (p y : ℝ × E)
    (hy : y ∈ closedBall (center h p) h) :
    dist (dil h y) p ≤ (1 + |2-4*p.1|) * h := by
  apply (dist_triangle _ (dil h (center h p)) _).trans
  rw [add_mul,one_mul]
  apply add_le_add
  · rw [dist_eq_norm,← map_sub]
    exact (dil_norm_le ((abs_of_pos hp).trans_le hh) _).trans (by rwa [← dist_eq_norm])
  · have he : dil h (center h p) - p = ((2-4*p.1)*h^2,(0:E)) := by
      ext
      · simp only [Prod.fst_sub,dil_apply,center]
        field_simp
        ring
      · simp [dil_apply,center]
    rw [dist_eq_norm,he,Prod.norm_def,norm_zero,max_eq_left (norm_nonneg _),
      norm_mul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg h)]
    exact mul_le_mul_of_nonneg_left (by nlinarith) (abs_nonneg _)

/-- On each strip where the original gradient has Lipschitz constant L,
compression and convolution preserve the bound L on the full Hessian. -/
theorem full_hessian_bound (hk : Kernel μ h D κ) (hg : ContDiff ℝ 1 g)
    (hc : HasCompactSupport g) (hh : h ≤ 1/2) (p : ℝ × E)
    {V : Set (ℝ × E)} (hV : IsOpen V) {f : ℝ × E → ℝ} {L : ℝ≥0}
    (hl : LipschitzOnWith L (fderiv ℝ f) V)
    (he : ∀ y ∈ closedBall (center h p) h, dil h y ∈ V ∧ g =ᶠ[𝓝 (dil h y)] f) :
    ‖fderiv ℝ (fderiv ℝ (F μ κ h g)) p‖ ≤ L := by
  have hp := hk.pos
  have hs : |1-4*h^2| ≤ 1 := by
    rw [abs_of_nonneg (by nlinarith : 0 ≤ 1-4*h^2)]
    nlinarith
  have hct : Continuous (center h : ℝ × E → ℝ × E) :=
    continuous_iff_continuousAt.mpr fun q => (center_deriv h q).continuousAt
  have hm := uniform_shift hV hct p he
  apply norm_fderiv_le_of_lip' ℝ L.coe_nonneg
  filter_upwards [hm] with q hq
  let G := fderiv ℝ g ∘ dil h
  have hG : Continuous G := (hg.continuous_fderiv (by simp)).comp (dil (E:=E) h).continuous
  have hb : ‖S μ κ G (center h q) - S μ κ G (center h p)‖ ≤ L * ‖q-p‖ := by
    apply kernel_shift_bound hk hG _ _ (by positivity)
    intro t ht
    obtain ⟨hqv,hqe⟩ := hq t ht
    obtain ⟨hpv,hpe⟩ := hm.self_of_nhds t ht
    simp only [G,Function.comp_apply,hqe.fderiv_eq,hpe.fderiv_eq]
    rw [← dist_eq_norm]
    apply (hl.dist_le_mul _ hqv _ hpv).trans
    apply mul_le_mul_of_nonneg_left _ L.coe_nonneg
    have hd : dil h (center h q - t) - dil h (center h p - t) = dil (1-4*h^2) (q-p) := by
      rw [← map_sub,sub_sub_sub_cancel_right]
      ext
      · simp only [dil_apply,center,Prod.fst_sub]
        field_simp
        ring
      · simp [center,dil_apply]
    rw [dist_eq_norm,hd]
    exact dil_norm_le hs _
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro w
  rw [sub_apply,fderiv_F hk hg hc hp,fderiv_F hk hg hc hp]
  change ‖(S μ κ G (center h q) - S μ κ G (center h p)) (dil (1-4*h^2) w)‖ ≤ _
  exact ((S μ κ G (center h q) - S μ κ G (center h p)).le_opNorm _).trans
    (mul_le_mul hb (dil_norm_le hs _) (norm_nonneg _) (by positivity))

/-- Convergence of the spatial Hessian at every point of differentiability
of the gradient, with no regularity of the varying extensions away from
their required neighborhoods beyond compactly supported C¹. -/
theorem space_hessian_limit {ρ : ℕ → ℝ} {k : ℕ → (ℝ × E) → ℝ}
    {u : ℕ → (ℝ × E) → ℝ} (hk : ∀ j, Kernel μ (ρ j) D (k j))
    (hρ : Tendsto ρ atTop (𝓝 0)) (hu : ∀ j, ContDiff ℝ 1 (u j))
    (hc : ∀ j, HasCompactSupport (u j)) (p : ℝ × E) {f : ℝ × E → ℝ}
    (hf : ∀ᶠ q in 𝓝 p, DifferentiableAt ℝ f q)
    (hd : DifferentiableAt ℝ (fderiv ℝ f) p)
    (he : ∀ᶠ j in atTop, ∀ y ∈ closedBall (center (ρ j) p) (ρ j), u j =ᶠ[𝓝 (dil (ρ j) y)] f)
    (a b : E) :
    Tendsto (fun j => fderiv ℝ (fderiv ℝ (fun z => F μ (k j) (ρ j) (u j) (p.1,z))) p.2 a b)
      atTop (𝓝 (fderiv ℝ (fderiv ℝ (fun z => f (p.1,z))) p.2 a b)) := by
  let G := fun j => fderiv ℝ (u j) ∘ dil (ρ j)
  have hG : ∀ j, Continuous (G j) := fun j =>
    ((hu j).continuous_fderiv (by simp)).comp (dil (E:=E) (ρ j)).continuous
  have hm := moving_center_limit hk hρ hG hd (fun j => dil (ρ j))
    (fun j => center (ρ j) p) (show 0 < 1 + |2-4*p.1| by positivity) (by
      filter_upwards [he,hρ.eventually (gt_mem_nhds zero_lt_one)] with j hj hsmall
      intro y hy
      exact ⟨dil_ball_estimate (hk j).pos hsmall.le p y hy,(hj y hy).fderiv_eq⟩)
  let eval := fun H : (ℝ × E) →L[ℝ] (ℝ × E) →L[ℝ] ℝ => H (0,a) (0,b)
  have hev : Continuous eval :=
    (continuous_id.clm_apply continuous_const).clm_apply continuous_const
  have hv := (hev.tendsto _).comp hm
  have h₀ : ∀ᶠ z in 𝓝 p.2, DifferentiableAt ℝ f (p.1,z) :=
    ((hasFDerivAt_prodMk_right (𝕜:=ℝ) p.1 p.2).continuousAt.tendsto).eventually hf
  rw [slice_second_of (t := p.1) h₀ hd (Eventually.of_forall fun _ _ => rfl)]
  have h₁ (j : ℕ) :
      fderiv ℝ (fderiv ℝ (fun z => F μ (k j) (ρ j) (u j) (p.1,z))) p.2 a b =
      fderiv ℝ (S μ (k j) (G j)) (center (ρ j) p) (0,a) (0,b) := by
    apply slice_second_of (t := (center (ρ j) p).1)
    · exact Eventually.of_forall fun _ =>
        (smooth_F (hk j) (hu j).continuous).differentiable (by simp) _
    · exact ((hk j).smooth_S (hG j)).differentiable (by simp) _
    · filter_upwards with z w
      rw [fderiv_F (hk j) (hu j) (hc j) (hk j).pos]
      simp only [G,center,mul_zero]
  simp only [h₁]
  rw [← tendsto_sub_nhds_zero_iff]
  simpa only [eval,Function.comp_def,sub_apply,comp_apply,
    zero_apply,dil_apply,mul_zero] using hv


end ComplexFiberBundle.Geometry.Mabuchi.BBMoll
end
