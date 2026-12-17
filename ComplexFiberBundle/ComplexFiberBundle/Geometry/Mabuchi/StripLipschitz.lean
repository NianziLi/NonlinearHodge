import ComplexFiberBundle.Geometry.Mabuchi.StripTransfer

noncomputable section
open Set Metric Filter
open scoped Topology ContDiff Manifold
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback

namespace ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
    [MeasurableSpace Y] [CompactSpace Y] {Ω : Forms n Y} {u v : Y → ℝ}

private theorem strip_time_pair (hu : Endpoint Ω u) (hv : Endpoint Ω v)
    {M : ℝ} (h : ∀ y, |u y - v y| ≤ M) (y : Y) {s t : ℝ}
    (hs : s ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) (hlt : s < t) :
    |envelope Ω u v t y - envelope Ω u v s y| ≤ M * |t - s| := by
  have hc := envelope_convex hu hv y
  have hp := sub_pos.mpr hlt
  rw [abs_of_pos hp,abs_le]
  constructor
  · rcases hs.1.eq_or_lt with he|he
    · subst s
      rw [envelope_start hu hv]
      linarith only [(left_barrier hu h).le_envelope ht y]
    · have h₀ := (start_slope hu hv h y (t := s) ⟨he,hlt.trans_le ht.2⟩).1
      rw [slope_def_field] at h₀
      have h₁ := hc.slope_mono_adjacent (left_mem_Icc.mpr zero_le_one) ht he hlt
      rw [← neg_mul]
      exact (le_div_iff₀ hp).mp (h₀.trans h₁)
  · rcases ht.2.eq_or_lt with he|he
    · subst t
      rw [envelope_finish hu hv]
      linarith only [(right_barrier hv h).le_envelope hs y]
    · have h₀ := (finish_slope hu hv h y (t := t) ⟨hs.1.trans_lt hlt,he⟩).2
      rw [slope_comm,slope_def_field] at h₀
      have h₁ := hc.slope_mono_adjacent hs (right_mem_Icc.mpr zero_le_one) hlt he
      exact (div_le_iff₀ hp).mp (h₁.trans h₀)

/-- Convexity propagates the slope bounds from the endpoints to the closed strip. -/
theorem strip_time_lipschitz (hu : Endpoint Ω u) (hv : Endpoint Ω v) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Icc (0:ℝ) 1, ∀ s ∈ Icc (0:ℝ) 1, ∀ y,
      |envelope Ω u v t y - envelope Ω u v s y| ≤ M * |t-s| := by
  obtain ⟨M,hM,h⟩ := endpoint_bound hu hv
  refine ⟨M,hM,?_⟩
  intro t ht s hs y
  rcases lt_trichotomy s t with hst|he|hts
  · exact strip_time_pair hu hv h y hs ht hst
  · rw [he]; simp
  · rw [abs_sub_comm,abs_sub_comm t s]
    exact strip_time_pair hu hv h y ht hs hts

theorem strip_uniform_bound (hu : Endpoint Ω u) (hv : Endpoint Ω v) :
    ∃ S : ℝ, 0 < S ∧ ∀ t ∈ Icc (0:ℝ) 1, ∀ y, |envelope Ω u v t y| ≤ S := by
  obtain ⟨M,hM,htime⟩ := strip_time_lipschitz hu hv
  obtain ⟨b,hb⟩ := isCompact_univ.bddAbove_image hu.smooth.1.abs.continuousOn
  refine ⟨M+|b|+1,by positivity,?_⟩
  intro t ht y
  have h₁ := htime t ht 0 (left_mem_Icc.mpr zero_le_one) y
  rw [envelope_start hu hv,sub_zero,abs_of_nonneg ht.1] at h₁
  have h₂ : |u y| ≤ b := hb (mem_image_of_mem _ (mem_univ y))
  rw [abs_le] at h₁ h₂ ⊢
  constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2,le_abs_self b,
    mul_le_mul_of_nonneg_left ht.2 hM]

theorem strip_bounded (hu : Endpoint Ω u) (hv : Endpoint Ω v) :
    ∃ S : ℝ, ∀ t ∈ Icc (0:ℝ) 1, ∀ y, |envelope Ω u v t y| ≤ S := by
  obtain ⟨S,_,hS⟩ := strip_uniform_bound hu hv
  exact ⟨S,hS⟩

variable [IsManifold 𝓘(ℂ, Coord n) ∞ Y] [T2Space Y] {m : ℕ}

/-- A common Lipschitz constant on enlarged patches, also controlling the
first-order change of the envelope at every interior time. -/
theorem strip_lipschitz_data (hu : Endpoint Ω u) (hv : Endpoint Ω v)
    (c : Fin m → Patch n Y) (z : Fin m → Coord n) (r : Fin m → ℝ)
    (hr : ∀ i, 0 < r i) (hd : ∀ i, closedBall (z i) (8*r i) ⊆ (c i).dom)
    (hcover : ∀ y, ∃ i, y ∈ (c i).param '' ball (z i) (r i))
    (hl : ∀ i, ∃ L : ℝ, 0 ≤ L ∧ ∀ y ∈ ball (z i) (2*r i), ∀ w ∈ ball (z i) (2*r i),
      ‖y-w‖ ≤ r i → ∀ t ∈ Icc (0:ℝ) 1,
      |envelope Ω u v t ((c i).param y) - envelope Ω u v t ((c i).param w)| ≤ L * ‖y-w‖) :
    ∃ M : ℝ, 0 < M ∧ ∀ i,
      (∀ t ∈ Icc (0:ℝ) 1, ∀ y ∈ closedBall (z i) (8*r i), ∀ w ∈ closedBall (z i) (8*r i),
        |envelope Ω u v t ((c i).param y) - envelope Ω u v t ((c i).param w)| ≤ M * ‖y-w‖) ∧
      (∀ x ∈ Ioo (0:ℝ) 1 ×ˢ closedBall (z i) (2*r i), ∀ᶠ q in 𝓝 x,
        localPath (c i) (envelope Ω u v) q - localPath (c i) (envelope Ω u v) x ≤ M * ‖q-x‖) := by
  obtain ⟨T,hT,htime⟩ := strip_time_lipschitz hu hv
  choose L hL hspace using fun i =>
    transfer_spatial_lipschitz (envelope Ω u v) c z r hr hd hcover (strip_bounded hu hv) hl
      (c i) (closedBall (z i) (8*r i)) (isCompact_closedBall _ _) (hd i)
  have hsum : 0 ≤ ∑ i, L i := Finset.sum_nonneg fun i _ => hL i
  let M := (∑ i, L i) + T + 1
  refine ⟨M,by unfold M; positivity,fun i => ?_⟩
  have hi := Finset.single_le_sum (f := L) (fun i _ => hL i) (Finset.mem_univ i)
  constructor
  · intro t ht y hy w hw
    exact (hspace i y hy w hw t ht).trans (mul_le_mul_of_nonneg_right
      (by unfold M; linarith only [hi,hT]) (norm_nonneg _))
  · intro x hx
    have hy : x.2 ∈ ball (z i) (8*r i) :=
      closedBall_subset_ball (by linarith [hr i] : 2*r i < 8*r i) hx.2
    filter_upwards [(isOpen_Ioo.prod isOpen_ball).mem_nhds
      (show x ∈ Ioo (0:ℝ) 1 ×ˢ ball (z i) (8*r i) from ⟨hx.1,hy⟩)] with q hq
    have hs := (le_abs_self _).trans (hspace i q.2 (ball_subset_closedBall hq.2)
      x.2 (ball_subset_closedBall hy) q.1 (Ioo_subset_Icc_self hq.1))
    have ht := (le_abs_self _).trans (htime q.1 (Ioo_subset_Icc_self hq.1)
      x.1 (Ioo_subset_Icc_self hx.1) ((c i).param x.2))
    have hn₁ : |q.1-x.1| ≤ ‖q-x‖ := by
      rw [← Real.norm_eq_abs]
      exact norm_fst_le (q-x)
    have hn₂ : ‖q.2-x.2‖ ≤ ‖q-x‖ := norm_snd_le (q-x)
    have hM : L i + T ≤ M := by unfold M; linarith only [hi]
    unfold localPath
    linarith only [hs,ht,mul_le_mul_of_nonneg_left hn₁ hT,mul_le_mul_of_nonneg_left hn₂ (hL i),
      mul_le_mul_of_nonneg_right hM (norm_nonneg (q-x))]

end ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic
