import ComplexFiberBundle.Geometry.Mabuchi.WeakSlopeBound

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace ComplexFiberBundle.Geometry.Mabuchi.BB

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

private theorem uniform_window {P : ℕ → ℝ → Prop} {t : ℝ}
    (h : ∀ᶠ z in (atTop : Filter ℕ) ×ˢ 𝓝[Icc (0:ℝ) 1] t, P z.1 z.2) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ j in atTop, ∀ s ∈ Icc (0:ℝ) 1, |s-t| < δ → P j s := by
  obtain ⟨u,hu,v,hv,hsub⟩ := Filter.mem_prod_iff.mp h
  obtain ⟨δ,hδ,hinc⟩ := Metric.mem_nhdsWithin_iff.mp hv
  refine ⟨δ,hδ,?_⟩
  filter_upwards [hu] with j hj
  intro s hs hdist
  exact hsub (show (j,s) ∈ u ×ˢ v from
    ⟨hj,hinc ⟨by simpa only [Metric.mem_ball,Real.dist_eq] using hdist,hs⟩⟩)

/-- The two supporting functions may vary with the sequence and need only
touch the limiting endpoint values. The boundary terms are retained in the
test inequality even when the slopes of the test are nonzero at the ends. -/
theorem slope_endpoint_of_deriv
    {f b l r : ℕ → ℝ → ℝ} {a₀ a₁ A₀ A₁ : ℝ}
    (hf : ∀ j, ContinuousOn (f j) (Icc 0 1)) (hb : ∀ j, ContinuousOn (b j) (Icc 0 1))
    (hl : ∀ j t, t ∈ Icc (0:ℝ) 1 → DifferentiableAt ℝ (l j) t)
    (hr : ∀ j t, t ∈ Icc (0:ℝ) 1 → DifferentiableAt ℝ (r j) t)
    (hdl : ∀ j, ContinuousOn (deriv (l j)) (Icc 0 1))
    (hdr : ∀ j, ContinuousOn (deriv (r j)) (Icc 0 1))
    (hleft : ∀ j t, t ∈ Icc (0:ℝ) 1 → l j t ≤ f j t)
    (hright : ∀ j t, t ∈ Icc (0:ℝ) 1 → r j t ≤ f j t)
    (hf₀ : Tendsto (fun j => f j 0) atTop (𝓝 a₀))
    (hf₁ : Tendsto (fun j => f j 1) atTop (𝓝 a₁))
    (hl₀ : Tendsto (fun j => l j 0) atTop (𝓝 a₀))
    (hr₁ : Tendsto (fun j => r j 1) atTop (𝓝 a₁))
    (h₀ : Tendsto (fun z : ℕ × ℝ => deriv (l z.1) z.2 + b z.1 z.2)
      (atTop ×ˢ 𝓝[Icc (0:ℝ) 1] 0) (𝓝 A₀))
    (h₁ : Tendsto (fun z : ℕ × ℝ => deriv (r z.1) z.2 + b z.1 z.2)
      (atTop ×ˢ 𝓝[Icc (0:ℝ) 1] 1) (𝓝 A₁))
    (test : ∀ χ : ℝ → ℝ, ContDiff ℝ ∞ χ → (∀ t ∈ Icc (0:ℝ) 1, 0 ≤ χ t) →
      χ 0 = 0 → χ 1 = 0 → ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop,
        -ε ≤ (∫ t in (0:ℝ)..1, deriv (deriv χ) t * f j t) +
          deriv χ 0 * f j 0 - deriv χ 1 * f j 1 - (∫ t in (0:ℝ)..1, deriv χ t * b j t)) :
    A₀ ≤ A₁ := by
  by_contra! h
  obtain ⟨R,hR,hR₀⟩ := exists_between h
  obtain ⟨L,hRL,hL⟩ := exists_between hR₀
  obtain ⟨δ₀,hδ₀,H₀⟩ := uniform_window (P := fun j t => L < deriv (l j) t + b j t)
    (h₀.eventually (lt_mem_nhds hL))
  obtain ⟨δ₁,hδ₁,H₁⟩ := uniform_window (P := fun j t => deriv (r j) t + b j t < R)
    (h₁.eventually (gt_mem_nhds hR))
  let δ := min 1 (min δ₀ δ₁)
  have hδ : 0 < δ := lt_min zero_lt_one (lt_min hδ₀ hδ₁)
  obtain ⟨c⟩ := endCut_exists hδ (min_le_left _ _)
  let ε := (L-R) * (∫ t in (0:ℝ)..1, c.u t) / 3
  have hε : 0 < ε := div_pos (mul_pos (sub_pos.mpr hRL) c.positive) (by norm_num)
  have he : ∀ᶠ j in atTop, (f j 0 - l j 0) + (f j 1 - r j 1) < ε :=
    ((hf₀.sub hl₀).add (hf₁.sub hr₁)).eventually
      (gt_mem_nhds (by simpa only [sub_self,add_zero] using hε))
  have ht := test c.χ c.smooth c.nonneg c.left c.right ε hε
  obtain ⟨j,hj,hj',hu,hv⟩ := (ht.and (he.and (H₀.and H₁))).exists
  have hleft' (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (h : t < δ) :
      L ≤ deriv (l j) t + b j t := by
    refine (hu t ht ?_).le
    rw [sub_zero,abs_of_nonneg ht.1]
    exact (lt_min_iff.mp (lt_min_iff.mp h).2).1
  have hright' (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (h : 1 - t < δ) :
      deriv (r j) t + b j t ≤ R := by
    refine (hv t ht ?_).le
    rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr ht.2)]
    exact (lt_min_iff.mp (lt_min_iff.mp h).2).2
  have hbound := c.bound (hf j) (hb j) (hl j) (hr j) (hdl j) (hdr j)
    (hleft j) (hright j) hleft' hright'
  unfold ε at hε hj hj'
  linarith only [hε,hj,hj',hbound]

theorem slope_endpoint
    {f b l r : ℕ → ℝ → ℝ} {a₀ a₁ A₀ A₁ : ℝ}
    (hf : ∀ j, ContinuousOn (f j) (Icc 0 1)) (hb : ∀ j, ContinuousOn (b j) (Icc 0 1))
    (hl : ∀ j, ContDiff ℝ 1 (l j)) (hr : ∀ j, ContDiff ℝ 1 (r j))
    (hleft : ∀ j t, t ∈ Icc (0:ℝ) 1 → l j t ≤ f j t)
    (hright : ∀ j t, t ∈ Icc (0:ℝ) 1 → r j t ≤ f j t)
    (hf₀ : Tendsto (fun j => f j 0) atTop (𝓝 a₀))
    (hf₁ : Tendsto (fun j => f j 1) atTop (𝓝 a₁))
    (hl₀ : Tendsto (fun j => l j 0) atTop (𝓝 a₀))
    (hr₁ : Tendsto (fun j => r j 1) atTop (𝓝 a₁))
    (h₀ : Tendsto (fun z : ℕ × ℝ => deriv (l z.1) z.2 + b z.1 z.2)
      (atTop ×ˢ 𝓝[Icc (0:ℝ) 1] 0) (𝓝 A₀))
    (h₁ : Tendsto (fun z : ℕ × ℝ => deriv (r z.1) z.2 + b z.1 z.2)
      (atTop ×ˢ 𝓝[Icc (0:ℝ) 1] 1) (𝓝 A₁))
    (test : ∀ χ : ℝ → ℝ, ContDiff ℝ ∞ χ → (∀ t ∈ Icc (0:ℝ) 1, 0 ≤ χ t) →
      χ 0 = 0 → χ 1 = 0 → ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop,
        -ε ≤ (∫ t in (0:ℝ)..1, deriv (deriv χ) t * f j t) +
          deriv χ 0 * f j 0 - deriv χ 1 * f j 1 - (∫ t in (0:ℝ)..1, deriv χ t * b j t)) :
    A₀ ≤ A₁ :=
  slope_endpoint_of_deriv hf hb
    (fun j t _ => (hl j).differentiable (by simp) t)
    (fun j t _ => (hr j).differentiable (by simp) t)
    (fun j => (hl j).continuous_deriv_one.continuousOn)
    (fun j => (hr j).continuous_deriv_one.continuousOn)
    hleft hright hf₀ hf₁ hl₀ hr₁ h₀ h₁ test


end ComplexFiberBundle.Geometry.Mabuchi.BB
end
