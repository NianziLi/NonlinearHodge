import NonlinearBKNMorphism.Analysis.HarmonicMaps.LocalMapCompactness
import Mathlib.Analysis.Normed.Module.HahnBanach

/-! Uniform interior estimates for the coordinate trace operator. The constants
are independent of the particular frame. This uniformity is useful when taking
difference quotients in the harmonic-limit argument of Li–Sheng, Theorem 5.16. -/

set_option maxHeartbeats 2700000

noncomputable section
open Filter Set Metric NormedSpace
open scoped Topology ContDiff

namespace ComplexFiberBundle.Analysis.HarmonicMaps.EllipticLimit
open LocalCompactness

section Calculus
variable {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem smoothD {f : F → G} {x : F} (h : ContDiffAt ℝ ∞ f x) :
    ContDiffAt ℝ ∞ (fderiv ℝ f) x := by
  exact h.fderiv_right (by simp)

theorem diffD {f : F → G} {x : F} (h : ContDiffAt ℝ 2 f x) :
    DifferentiableAt ℝ (fderiv ℝ f) x := by
  have h' : ContDiffAt ℝ 1 (fderiv ℝ f) x := h.fderiv_right (by norm_num)
  exact h'.differentiableAt (by norm_num)

theorem nearDiff {f : F → G} {x : F} (h : ContDiffAt ℝ 2 f x) :
    ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y := by
  filter_upwards [h.eventually (by norm_num)] with y hy
  exact hy.differentiableAt (by norm_num)

theorem normWitness (v : F) : ∃ L : F →L[ℝ] ℝ, ‖L‖ ≤ 1 ∧ L v = ‖v‖ := by
  obtain ⟨L, hL, h⟩ := exists_dual_vector'' ℝ v
  exact ⟨L, hL, by simpa using h⟩

end Calculus

variable {E D F G H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  {ι : Type*} [Fintype ι]

theorem traceOut (A : ι → E) (L : F →L[ℝ] G) {f : E → F} {x : E}
    (hf : ContDiffAt ℝ 2 f x) :
    secondTrace A (fun y => L (f y)) x = L (secondTrace A f x) := by
  let B := ContinuousLinearMap.compL ℝ E F G L
  have he : fderiv ℝ (fun y => L (f y)) =ᶠ[𝓝 x] fun y => B (fderiv ℝ f y) := by
    filter_upwards [nearDiff hf] with y hy
    exact (L.hasFDerivAt.comp y hy.hasFDerivAt).fderiv
  have hd := (B.hasFDerivAt.comp x (diffD hf).hasFDerivAt).congr_of_eventuallyEq he
  unfold secondTrace
  rw [hd.fderiv, map_sum] <;> rfl

theorem traceIn (A : ι → D) {p : D → E} {P : D →L[ℝ] E}
    (hp : ∀ y, HasFDerivAt p P y) {f : E → F} {x : D}
    (hf : ContDiffAt ℝ 2 f (p x)) :
    secondTrace A (fun y => f (p y)) x = secondTrace (fun i => P (A i)) f (p x) := by
  let B := (ContinuousLinearMap.compL ℝ D E F).flip P
  have he : fderiv ℝ (fun y => f (p y)) =ᶠ[𝓝 x] fun y => B (fderiv ℝ f (p y)) := by
    filter_upwards [(hp x).continuousAt.eventually (nearDiff hf)] with y hy
    exact (hy.hasFDerivAt.comp y (hp y)).fderiv
  have hd := (B.hasFDerivAt.comp x ((diffD hf).hasFDerivAt.comp x (hp x))).congr_of_eventuallyEq he
  unfold secondTrace
  rw [hd.fderiv] <;> rfl

theorem tracePair (A : ι → E) (L : F × G →L[ℝ] H) {f : E → F} {g : E → G}
    {x : E} (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    secondTrace A (fun y => L (f y, g y)) x = L (secondTrace A f x, secondTrace A g x) := by
  let u := fun y => (f y, g y)
  have hu : ContDiffAt ℝ 2 u x := hf.prodMk hg
  have he : secondTrace A u x = (secondTrace A f x, secondTrace A g x) := by
    apply Prod.ext
    · exact (traceOut A (ContinuousLinearMap.fst ℝ F G) hu).symm
    · exact (traceOut A (ContinuousLinearMap.snd ℝ F G) hu).symm
  exact (traceOut A L hu).trans (congrArg L he)

theorem traceScale (A : ι → E) (c : ℝ) (f : E → F) (x : E) :
    secondTrace (fun i => c • A i) f x = c ^ 2 • secondTrace A f x := by
  simp only [secondTrace, map_smul, ContinuousLinearMap.smul_apply, smul_smul,
    ← Finset.smul_sum, pow_two]

private theorem reflectedSum (L : E →L[ℝ] E →L[ℝ] ℝ) (A : ι → E)
    (v : ι → ℝ) (d : E) (t : ℝ) (hv : (∑ i, v i • A i) = d)
    (ht : 2 * t + t ^ 2 * (∑ i, v i ^ 2) = 0) :
    (∑ i, L (A i + (t * v i) • d) (A i + (t * v i) • d)) =
      ∑ i, L (A i) (A i) := by
  let B := (ContinuousLinearMap.apply ℝ ℝ d).comp L
  have h₁ : (∑ i, v i * L (A i) d) = L d d := by
    have h := congrArg B hv
    rw [map_sum] at h
    simp only [map_smul, smul_eq_mul] at h
    exact h
  have h₂ : (∑ i, v i * L d (A i)) = L d d := by
    have h := congrArg (L d) hv
    rw [map_sum] at h
    simp only [map_smul, smul_eq_mul] at h
    exact h
  calc
    _ = ∑ i, (L (A i) (A i) + t * (v i * L (A i) d) +
        t * (v i * L d (A i)) + t ^ 2 * (v i ^ 2 * L d d)) := by
      apply Finset.sum_congr rfl
      intro i _
      simp only [map_add, map_smul, ContinuousLinearMap.add_apply,
        ContinuousLinearMap.smul_apply, smul_eq_mul]
      ring
    _ = (∑ i, L (A i) (A i)) + (2 * t + t ^ 2 * (∑ i, v i ^ 2)) * L d d := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, h₁, h₂, ← Finset.sum_mul]
      ring
    _ = _ := by rw [ht, zero_mul, add_zero]

private theorem columnEstimate (A B d : E) (K C k c : ℝ) (hd : 0 < ‖d‖)
    (hk : 0 ≤ k) (hk' : k ≤ 1) (hC : 0 ≤ C)
    (hr : (C + 1) * ‖d‖ ≤ k) (hA : ‖A - B‖ ≤ K * ‖d‖) (hB : ‖B‖ ≤ K) :
    2 * (k / ‖d‖ * ‖A - B‖ ^ 2 - C * ‖A + c • d - B‖ ^ 2 + ‖B‖ ^ 2) ≤
      6 * K ^ 2 - C * (c ^ 2 * ‖d‖ ^ 2) := by
  have hr' : ‖d‖ ≤ 1 := by nlinarith [mul_nonneg hC hd.le]
  have ha := pow_le_pow_left₀ (norm_nonneg _) hA 2
  have hb := pow_le_pow_left₀ (norm_nonneg _) hB 2
  have ht : c ^ 2 * ‖d‖ ^ 2 ≤ 2 * ‖A + c • d - B‖ ^ 2 + 2 * ‖A - B‖ ^ 2 := by
    have h₁ : ‖c • d‖ ≤ ‖A + c • d - B‖ + ‖A - B‖ := by
      calc
        _ = ‖(A + c • d - B) - (A - B)‖ := by congr 1; abel
        _ ≤ _ := norm_sub_le _ _
    have h₂ := pow_le_pow_left₀ (norm_nonneg _) h₁ 2
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at h₂
    nlinarith only [h₂, sq_nonneg (‖A + c • d - B‖ - ‖A - B‖)]
  have hs : (k + C * ‖d‖) * ‖d‖ ≤ 2 := by
    calc
      _ ≤ 2 * ‖d‖ := mul_le_mul_of_nonneg_right (by linarith) hd.le
      _ ≤ 2 := by linarith
  have hc : (k / ‖d‖ + C) * ‖A - B‖ ^ 2 ≤ 2 * K ^ 2 := by
    calc
      _ ≤ (k / ‖d‖ + C) * (K * ‖d‖) ^ 2 := mul_le_mul_of_nonneg_left ha (by positivity)
      _ = (k + C * ‖d‖) * ‖d‖ * K ^ 2 := by field_simp <;> ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hs (sq_nonneg _)
  linarith only [hc, hb, mul_le_mul_of_nonneg_left ht hC]

private theorem excludePeak {A : E → ι → E} {S : Set E} {u : E → ℝ}
    {x y z : E} {K B C k : ℝ} (hA : FrameBounds A S K)
    (hx : x ∈ S) (hy : y ∈ S) (h₁ : ContDiffAt ℝ 2 u x) (h₂ : ContDiffAt ℝ 2 u y)
    (hTx : |secondTrace (A x) u x| ≤ B) (hTy : |secondTrace (A y) u y| ≤ B)
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hk : 0 ≤ k) (hk' : k ≤ 1)
    (hd : 0 < ‖x - y‖) (hr : (C + 1) * ‖x - y‖ ≤ k)
    (hbig : (6 * ((Fintype.card ι : ℝ) * K ^ 2) + 2 * B) *
      ((Fintype.card ι : ℝ) * K ^ 2) < 4 * C)
    (hp : ∀ a b : E, ∀ᶠ t in 𝓝 (0 : ℝ),
      score u z k C (x + t • a, y + t • b) ≤ score u z k C (x, y)) : False := by
  obtain ⟨v, hv, hv'⟩ := hA.expand x hx (x - y)
  let s := ∑ i, v i ^ 2
  have hs : 0 < s := by
    apply lt_of_not_ge
    intro h
    have hz (i : ι) : v i = 0 := by
      have hi : v i ^ 2 ≤ s := Finset.single_le_sum (f := fun j => v j ^ 2)
        (fun j _ => sq_nonneg _) (Finset.mem_univ i)
      nlinarith only [hi, h]
    have he : x - y = 0 := by rw [← hv]; simp [hz]
    rw [he, norm_zero] at hd
    exact lt_irrefl _ hd
  let P := (Fintype.card ι : ℝ) * K ^ 2
  have hs' : s ≤ P * ‖x - y‖ ^ 2 := by
    calc
      _ ≤ ∑ _i : ι, (K * ‖x - y‖) ^ 2 := by
        apply Finset.sum_le_sum
        intro i _
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hv' i) 2
      _ = _ := by dsimp only [P]; rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  let t := -2 / s
  have ht : 2 * t + t ^ 2 * (∑ i, v i ^ 2) = 0 := by
    change 2 * (-2 / s) + (-2 / s) ^ 2 * s = 0
    field_simp <;> ring
  have ht' : (∑ i, (t * v i) ^ 2 * ‖x - y‖ ^ 2) = 4 / s * ‖x - y‖ ^ 2 := by
    simp only [mul_pow, ← Finset.sum_mul, ← Finset.mul_sum]
    change (-2 / s) ^ 2 * s * ‖x - y‖ ^ 2 = _
    field_simp <;> ring
  have hi (i : ι) :
      fderiv ℝ (fderiv ℝ u) x (A x i + (t * v i) • (x - y))
        (A x i + (t * v i) • (x - y)) - fderiv ℝ (fderiv ℝ u) y (A y i) (A y i) ≤
      6 * K ^ 2 - C * ((t * v i) ^ 2 * ‖x - y‖ ^ 2) := by
    have h := hessian_comparison h₁ h₂ hd hk (t * v i)
      (hp (A x i + (t * v i) • (x - y)) (A y i))
    rw [show A x i + (t * v i) • (x - y) - A y i - (t * v i) • (x - y) =
      A x i - A y i by abel] at h
    exact h.trans (columnEstimate _ _ _ _ _ _ _ hd hk hk' hC hr
      (hA.lip x hx y hy i) (hA.bound y hy i))
  have total := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hi i)
  rw [Finset.sum_sub_distrib, reflectedSum (fderiv ℝ (fderiv ℝ u) x) (A x) v (x - y) t hv ht,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Finset.mul_sum, ht'] at total
  have hdiv : 4 * C * ‖x - y‖ ^ 2 / s ≤ 6 * P + 2 * B := by
    have ha := (abs_le.mp hTx).1
    have hb := (abs_le.mp hTy).2
    unfold secondTrace at ha hb
    dsimp only [P]
    rw [show 4 * C * ‖x - y‖ ^ 2 / s = C * (4 / s * ‖x - y‖ ^ 2) by ring]
    linarith only [ha, hb, total]
  have hm := (div_le_iff₀ hs).mp hdiv
  have hP : 0 ≤ P := by dsimp only [P]; positivity
  have hu := mul_le_mul_of_nonneg_left hs' (show 0 ≤ 6 * P + 2 * B by positivity)
  have hn := mul_lt_mul_of_pos_right hbig (pow_pos hd 2)
  change (6 * P + 2 * B) * P * ‖x - y‖ ^ 2 < _ at hn
  linarith only [hm, hu, hn]

/-- The smallness threshold works simultaneously for all frames with the
specified bounds and for every center. -/
theorem uniformSmall [ProperSpace E] {R K B k : ℝ} (hR : 0 < R)
    (hB : 0 ≤ B) (hk : 0 < k) (hk' : k ≤ 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (z : E) (A : E → ι → E) (f : E → F),
      FrameBounds A (closedBall z R) K →
      (∀ x ∈ closedBall z R, ContDiffAt ℝ 2 f x) →
      (∀ x ∈ closedBall z R, ‖secondTrace (A x) f x‖ ≤ B) →
      (∀ x ∈ closedBall z R, ‖f x‖ ≤ δ) → ‖fderiv ℝ f z‖ ≤ k := by
  let P := (Fintype.card ι : ℝ) * K ^ 2
  let C := (6 * P + 2 * B) * P + 1
  have hP : 0 ≤ P := by dsimp only [P]; positivity
  have hC : 0 < C := by dsimp only [C]; positivity
  have hbig : (6 * P + 2 * B) * P < 4 * C := by
    dsimp only [C]
    linarith [show 0 ≤ (6 * P + 2 * B) * P by positivity]
  let ρ := min R (k / (2 * (C + 1)))
  have hρ : 0 < ρ := lt_min hR (by positivity)
  have hρ₂ : ρ * (2 * (C + 1)) ≤ k :=
    (le_div_iff₀ (by positivity : 0 < 2 * (C + 1))).mp (min_le_right _ _)
  refine ⟨ρ ^ 2 / 8, by positivity, ?_⟩
  intro z A f hA hf ht hb
  apply ContinuousLinearMap.opNorm_le_bound _ hk.le
  intro v
  obtain ⟨L, hL, hv⟩ := normWitness (fderiv ℝ f z v)
  have hL' (w : F) : ‖L w‖ ≤ ‖w‖ := (L.le_opNorm w).trans (by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hL (norm_nonneg w))
  let u := fun y => L (f y)
  let S := closedBall z ρ
  have sub : S ⊆ closedBall z R := closedBall_subset_closedBall (min_le_left _ _)
  have hz : z ∈ S := mem_closedBall_self hρ.le
  have hu (x : E) (hx : x ∈ S) : ContDiffAt ℝ 2 u x :=
    L.contDiff.contDiffAt.comp x (hf x (sub hx))
  have hT (x : E) (hx : x ∈ S) : |secondTrace (A x) u x| ≤ B := by
    rw [← Real.norm_eq_abs, show secondTrace (A x) u x = _ from traceOut (A x) L (hf x (sub hx))]
    exact (hL' _).trans (ht x (sub hx))
  have hsmall (x : E) (hx : x ∈ S) : |u x| ≤ ρ ^ 2 / 8 := by
    rw [← Real.norm_eq_abs]
    exact (hL' _).trans (hb x (sub hx))
  have hc : ContinuousOn (score u z k C) (S ×ˢ S) := by
    intro p hp
    have h₁ : ContinuousAt (fun q : E × E => u q.1) p :=
      (hu _ hp.1).continuousAt.comp continuous_fst.continuousAt
    have h₂ : ContinuousAt (fun q : E × E => u q.2) p :=
      (hu _ hp.2).continuousAt.comp continuous_snd.continuousAt
    have hn : ContinuousAt (fun q : E × E => ‖q.1 - q.2‖) p :=
      (continuous_fst.sub continuous_snd).norm.continuousAt
    have hn' : ContinuousAt (fun q : E × E => ‖q.2 - z‖) p :=
      (continuous_snd.sub continuous_const).norm.continuousAt
    have h₃ : ContinuousAt (fun _ : E × E => k) p := continuousAt_const
    have h₄ : ContinuousAt (fun _ : E × E => C) p := continuousAt_const
    exact ((((h₁.sub h₂).sub (h₃.mul hn)).add (h₄.mul (hn.pow 2))).sub
      (hn'.pow 2)).continuousWithinAt
  have hcompact : IsCompact S := isCompact_closedBall _ _
  obtain ⟨⟨x, y⟩, ⟨hx, hy⟩, hm⟩ := (hcompact.prod hcompact).exists_isMaxOn
    (show (S ×ˢ S).Nonempty from ⟨(z, z), hz, hz⟩) hc
  have htop : score u z k C (x, y) ≤ 0 := by
    apply le_of_not_gt
    intro bad
    dsimp only [score] at bad
    have hd₂ : ‖x - y‖ ≤ 2 * ρ := by
      have h := dist_triangle x z y
      rw [dist_comm z y] at h
      rw [← dist_eq_norm]
      linarith only [h, mem_closedBall.mp hx, mem_closedBall.mp hy]
    have hr : (C + 1) * ‖x - y‖ ≤ k := by
      have h := mul_le_mul_of_nonneg_left hd₂ (by positivity : 0 ≤ C + 1)
      linarith only [h, hρ₂]
    have hs : ‖x - y‖ ^ 2 + ‖y - z‖ ^ 2 < ρ ^ 2 / 4 := by
      linarith only [bad, (abs_le.mp (hsmall x hx)).2, (abs_le.mp (hsmall y hy)).1,
        mul_le_mul_of_nonneg_right hr (norm_nonneg (x - y))]
    have hn : ‖x - y‖ + ‖y - z‖ < ρ := by
      apply lt_of_not_ge
      intro h
      nlinarith only [pow_le_pow_left₀ hρ.le h 2, hs,
        sq_nonneg (‖x - y‖ - ‖y - z‖), sq_nonneg ρ]
    have hxi : x ∈ ball z ρ := by
      have h := dist_triangle x y z
      rw [dist_eq_norm, dist_eq_norm, dist_eq_norm] at h
      exact mem_ball.mpr (by rw [dist_eq_norm]; exact h.trans_lt hn)
    have hyi : y ∈ ball z ρ := by
      rw [mem_ball, dist_eq_norm]
      exact (le_add_of_nonneg_left (norm_nonneg (x - y))).trans_lt hn
    have hd : 0 < ‖x - y‖ := by
      apply lt_of_not_ge
      intro h
      have he := sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm h (norm_nonneg _)))
      rw [he] at bad
      simp only [sub_self, norm_zero] at bad
      linarith only [bad, sq_nonneg ‖y - z‖]
    have hp (a b : E) : ∀ᶠ t in 𝓝 (0 : ℝ),
        score u z k C (x + t • a, y + t • b) ≤ score u z k C (x, y) := by
      filter_upwards [(line_tendsto x a).eventually (isOpen_ball.mem_nhds hxi),
        (line_tendsto y b).eventually (isOpen_ball.mem_nhds hyi)] with t ht₁ ht₂
      exact hm (show (x + t • a, y + t • b) ∈ S ×ˢ S from
        ⟨ball_subset_closedBall ht₁, ball_subset_closedBall ht₂⟩)
    exact excludePeak (hA.mono sub) hx hy (hu x hx) (hu y hy) (hT x hx) (hT y hy)
      hB hC.le hk.le hk' hd hr hbig hp
  have hinc (w : E) (hw : w ∈ S) : u w - u z ≤ k * ‖w - z‖ := by
    have h := (hm (show (w,z) ∈ S ×ˢ S from ⟨hw,hz⟩)).trans htop
    simp only [score, sub_self, norm_zero] at h
    nlinarith only [h, mul_nonneg hC.le (sq_nonneg ‖w - z‖)]
  have hline : HasDerivAt (fun t : ℝ => z + t • v) v 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add z
  have hdu : DifferentiableAt ℝ u (z + (0 : ℝ) • v) := by
    simpa using (hu z hz).differentiableAt (by norm_num)
  have hder : HasDerivAt (fun t : ℝ => u (z + t • v)) (fderiv ℝ u z v) 0 := by
    simpa only [Function.comp_def, zero_smul, add_zero] using
      hdu.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hline
  have hl : fderiv ℝ u z v ≤ k * ‖v‖ := by
    have h := hasDerivAt_iff_tendsto_slope_zero.mp hder
    have hs := h.mono_left (show 𝓝[>] (0 : ℝ) ≤ 𝓝[≠] 0 from
      nhdsWithin_mono _ (fun _ ht => ne_of_gt ht))
    apply le_of_tendsto hs
    have ht : ∀ᶠ t in 𝓝[>] (0 : ℝ), z + t • v ∈ ball z ρ :=
      (line_tendsto z v).mono_left nhdsWithin_le_nhds |>.eventually (ball_mem_nhds _ hρ)
    filter_upwards [self_mem_nhdsWithin, ht] with t ht₀ ht'
    have htpos : 0 < t := ht₀
    have hi := hinc _ (ball_subset_closedBall ht')
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos htpos] at hi
    simp only [zero_add, zero_smul, add_zero, smul_eq_mul]
    exact (inv_mul_le_iff₀ htpos).mpr (by linarith only [hi])
  have he : fderiv ℝ u z = L.comp (fderiv ℝ f z) :=
    (L.hasFDerivAt.comp z ((hf z (sub hz)).differentiableAt (by norm_num)).hasFDerivAt).fderiv
  rw [he, ContinuousLinearMap.comp_apply, hv] at hl
  exact hl

/-- A bounded solution with trace of at most linear growth in its first
 derivative has a uniformly bounded derivative on the half ball. -/
theorem localGradientBound [ProperSpace E] {R K B : ℝ} (hR : 0 < R) (hR' : R ≤ 1)
    (hK : 0 ≤ K) (hB : 0 < B) :
    ∃ J : ℝ, 0 < J ∧ ∀ (a : E) (A : E → ι → E) (f : E → F),
      FrameBounds A (closedBall a R) K →
      (∀ x ∈ closedBall a R, ContDiffAt ℝ 2 f x) →
      (∀ x ∈ closedBall a R, ‖f x‖ ≤ B) →
      (∀ x ∈ closedBall a R, ‖secondTrace (A x) f x‖ ≤ B * (1 + ‖fderiv ℝ f x‖)) →
      ∀ x ∈ closedBall a (R / 2), ‖fderiv ℝ f x‖ ≤ J := by
  obtain ⟨δ,hδ,hs⟩ := uniformSmall (E := E) (F := F) (ι := ι) (K := K)
    (R := 1) (B := 2 * B) (k := 1 / 4) (by norm_num) (by positivity) (by norm_num) (by norm_num)
  refine ⟨2 * (1 + B / δ) / R, by positivity, ?_⟩
  intro a A f hA hf hb ht w hw
  apply le_of_not_gt
  intro hbad
  let m := fun x => (R - dist x a) * ‖fderiv ℝ f x‖
  have hm : ContinuousOn m (closedBall a R) := by
    intro x hx
    exact ((continuousAt_const.sub (continuousAt_id.dist continuousAt_const)).mul
      (diffD (hf x hx)).continuousAt.norm).continuousWithinAt
  obtain ⟨x,hx,hmax⟩ := (isCompact_closedBall a R).exists_isMaxOn
    ⟨a,mem_closedBall_self hR.le⟩ hm
  let M := m x
  let d := (R - dist x a) / 2
  have hM : 1 + B / δ < M := by
    apply lt_of_lt_of_le _ (hmax (closedBall_subset_closedBall (half_le_self hR.le) hw))
    have h := (div_lt_iff₀ hR).mp hbad
    dsimp only [m]
    nlinarith only [h, mul_le_mul_of_nonneg_right (mem_closedBall.mp hw)
      (norm_nonneg (fderiv ℝ f w))]
  have hM₁ : 1 < M := by linarith [show 0 < B / δ by positivity]
  have hM₀ : 0 < M := by linarith
  have he : M = 2 * d * ‖fderiv ℝ f x‖ := by dsimp only [M,m,d]; ring
  have hd : 0 < d := by
    apply lt_of_not_ge
    intro h
    nlinarith only [he,hM₀,mul_nonpos_of_nonpos_of_nonneg h (norm_nonneg (fderiv ℝ f x))]
  have hd' : d ≤ 1 := by dsimp only [d]; linarith [dist_nonneg (x := x) (y := a)]
  let P : E →L[ℝ] E := d • ContinuousLinearMap.id ℝ E
  let T := fun z => x + P z
  let L : F →L[ℝ] F := M⁻¹ • ContinuousLinearMap.id ℝ F
  let g := fun z => L (f (T z))
  let W := fun z => A (T z)
  have hT (z : E) : HasFDerivAt T P z := P.hasFDerivAt.const_add x
  have hTc (z : E) : ContDiffAt ℝ 2 T z := contDiffAt_const.add P.contDiff.contDiffAt
  have hr (z : E) (hz : z ∈ closedBall (0 : E) 1) : d ≤ R - dist (T z) a := by
    have h₁ : dist (T z) x ≤ d := by
      rw [dist_eq_norm]
      change ‖x + d • z - x‖ ≤ d
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hd]
      have hz' := mem_closedBall.mp hz
      rw [dist_zero_right] at hz'
      simpa using mul_le_mul_of_nonneg_left hz' hd.le
    have h₂ : 2 * d = R - dist x a := by dsimp only [d]; ring
    linarith only [dist_triangle (T z) x a, h₁, h₂]
  have hi (z : E) (hz : z ∈ closedBall (0 : E) 1) : T z ∈ closedBall a R :=
    mem_closedBall.mpr (by linarith [hr z hz])
  have hW : FrameBounds W (closedBall 0 1) K := by
    refine ⟨fun z hz => hA.bound _ (hi z hz), ?_, fun z hz => hA.expand _ (hi z hz)⟩
    intro z hz y hy i
    apply (hA.lip _ (hi z hz) _ (hi y hy) i).trans
    apply mul_le_mul_of_nonneg_left _ hK
    have hsub : T z - T y = d • (z-y) := by
      change x + d • z - (x + d • y) = _
      rw [smul_sub]; abel
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos hd]
    simpa using mul_le_mul_of_nonneg_right hd' (norm_nonneg (z-y))
  have hg (z : E) (hz : z ∈ closedBall (0 : E) 1) : ContDiffAt ℝ 2 g z :=
    L.contDiff.contDiffAt.comp z ((hf _ (hi z hz)).comp z (hTc z))
  have hsmall (z : E) (hz : z ∈ closedBall (0 : E) 1) : ‖g z‖ ≤ δ := by
    change ‖M⁻¹ • f (T z)‖ ≤ δ
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hM₀)]
    apply (inv_mul_le_iff₀ hM₀).mpr
    exact (hb _ (hi z hz)).trans ((div_le_iff₀ hδ).mp (by linarith : B / δ ≤ M))
  have htrace (z : E) (hz : z ∈ closedBall (0 : E) 1) : ‖secondTrace (W z) g z‖ ≤ 2 * B := by
    have h₁ := hf _ (hi z hz)
    have h₂ : ContDiffAt ℝ 2 (fun y => f (T y)) z := h₁.comp z (hTc z)
    dsimp only [g]
    rw [traceOut (W z) L h₂, traceIn (W z) hT h₁]
    change ‖M⁻¹ • secondTrace (fun i => d • W z i) f (T z)‖ ≤ _
    rw [traceScale, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hM₀), abs_of_nonneg (sq_nonneg d)]
    have h₃ : d * ‖fderiv ℝ f (T z)‖ ≤ M :=
      (mul_le_mul_of_nonneg_right (hr z hz) (norm_nonneg _)).trans (hmax (hi z hz))
    apply (inv_mul_le_iff₀ hM₀).mpr
    calc
      _ ≤ d ^ 2 * (B * (1 + ‖fderiv ℝ f (T z)‖)) :=
        mul_le_mul_of_nonneg_left (ht _ (hi z hz)) (sq_nonneg _)
      _ = B * (d ^ 2 + d * (d * ‖fderiv ℝ f (T z)‖)) := by ring
      _ ≤ B * (M + M) := by
        apply mul_le_mul_of_nonneg_left _ hB.le
        exact add_le_add (by nlinarith) ((mul_le_mul_of_nonneg_left h₃ hd.le).trans
          (by simpa using mul_le_mul_of_nonneg_right hd' hM₀.le))
      _ = _ := by ring
  have hle := hs 0 W g hW hg htrace hsmall
  have hzero : T 0 = x := by simp [T]
  have hdf : DifferentiableAt ℝ f (T 0) := by rw [hzero]; exact (hf _ hx).differentiableAt (by norm_num)
  have hder : fderiv ℝ g 0 = (M⁻¹ * d) • fderiv ℝ f x := by
    have h := (L.hasFDerivAt.comp 0 (hdf.hasFDerivAt.comp 0 (hT 0))).fderiv
    change fderiv ℝ g 0 = L.comp ((fderiv ℝ f (T 0)).comp P) at h
    rw [h,hzero]
    ext v
    simp only [P,L,ContinuousLinearMap.comp_apply,ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.id_apply,map_smul,smul_smul]
    rw [mul_comm d (M⁻¹)]
  rw [hder,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < M⁻¹ * d)] at hle
  have hh : M⁻¹ * d * ‖fderiv ℝ f x‖ = 1 / 2 := by
    field_simp <;> linarith only [he]
  linarith only [hh,hle]

end ComplexFiberBundle.Analysis.HarmonicMaps.EllipticLimit
end