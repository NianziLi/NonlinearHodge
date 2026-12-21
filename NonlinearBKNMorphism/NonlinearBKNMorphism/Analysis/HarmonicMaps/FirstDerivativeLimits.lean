import NonlinearBKNMorphism.Analysis.HarmonicMaps.MetricFrameBounds
import Mathlib.Analysis.InnerProductSpace.Dual

/-! The elliptic estimate applied to scalar projections of pairwise differences
makes the coordinate derivatives uniformly Cauchy. The mean value inequality
identifies their limit with the derivative of the limiting coordinate map. -/

noncomputable section

open Filter Set Metric
open scoped Topology InnerProductSpace

set_option maxHeartbeats 2700000
open NonlinearHodge.PaperGeometry.HarmonicReduction

namespace ComplexFiberBundle.Analysis.HarmonicMaps.LocalCompactness

variable {X G : Type*} [NormedAddCommGroup G]

def SeqCauchyOn (S : Set X) (f : ℕ → X → G) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ N, ∀ x ∈ S, ‖f n x - f m x‖ ≤ ε

def SeqUniformOn (S : Set X) (f : ℕ → X → G) (g : X → G) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ x ∈ S, ‖f n x - g x‖ ≤ ε

theorem SeqCauchyOn.limit_at [CompleteSpace G] {S : Set X} {f : ℕ → X → G}
    (h : SeqCauchyOn S f) {x : X} (hx : x ∈ S) :
    ∃ y : G, Tendsto (fun n => f n x) atTop (𝓝 y) := by
  apply cauchySeq_tendsto_of_complete
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := h (ε / 2) (half_pos hε)
  refine ⟨N, ?_⟩
  intro i hi j hj
  rw [dist_eq_norm]
  exact (hN i hi j hj x hx).trans_lt (half_lt_self hε)

theorem SeqCauchyOn.uniform {S : Set X} {f : ℕ → X → G} {g : X → G}
    (h : SeqCauchyOn S f) (hp : ∀ x ∈ S, Tendsto (fun n => f n x) atTop (𝓝 (g x))) :
    SeqUniformOn S f g := by
  intro ε hε
  obtain ⟨N, hN⟩ := h ε hε
  refine ⟨N, ?_⟩
  intro n hn x hx
  have hl : Tendsto (fun m => ‖f n x - f m x‖) atTop (𝓝 ‖f n x - g x‖) :=
    (tendsto_const_nhds.sub (hp x hx)).norm
  exact le_of_tendsto hl (eventually_atTop.mpr ⟨N, fun m hm => hN n hn m hm x hx⟩)

private theorem continuous_limit [TopologicalSpace X] {S : Set X}
    {f : ℕ → X → G} {g : X → G} {x : X} (hs : S ∈ 𝓝 x)
    (h : SeqUniformOn S f g) (hcont : ∃ N : ℕ, ∀ n ≥ N, ContinuousAt (f n) x) :
    ContinuousAt g x := by
  change Tendsto g (𝓝 x) (𝓝 (g x))
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hε' : 0 < ε / 3 := by positivity
  obtain ⟨N, hN⟩ := h (ε / 3) hε'
  obtain ⟨M, hM⟩ := hcont
  let i := max N M
  have hi : N ≤ i := le_max_left _ _
  have hc := hM i (le_max_right _ _)
  have hn : ∀ᶠ y in 𝓝 x, dist (f i y) (f i x) < ε / 3 :=
    hc.preimage_mem_nhds (ball_mem_nhds _ hε')
  filter_upwards [hs, hn] with y hy hy'
  have h₁ : dist (g y) (f i y) ≤ ε / 3 := by
    rw [dist_comm, dist_eq_norm]
    exact hN i hi y hy
  have h₂ : dist (f i x) (g x) ≤ ε / 3 := by
    rw [dist_eq_norm]
    exact hN i hi x (mem_of_mem_nhds hs)
  linarith only [dist_triangle (g y) (f i y) (g x),
    dist_triangle (f i y) (f i x) (g x), h₁, h₂, hy']

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {ι : Type*} [Fintype ι]

private theorem norming (v : F) : ∃ L : F →L[ℝ] ℝ, ‖L‖ ≤ 1 ∧ L v = ‖v‖ := by
  by_cases hv : v = 0
  · exact ⟨0, by simp, by simp [hv]⟩
  let w := ‖v‖⁻¹ • v
  have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  have hw : ‖w‖ = 1 := by
    dsimp only [w]
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]
  refine ⟨innerSL ℝ w, ?_, ?_⟩
  · apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    change ‖⟪w, x⟫_ℝ‖ ≤ 1 * ‖x‖
    exact (norm_inner_le_norm w x).trans (by rw [hw])
  · change ⟪‖v‖⁻¹ • v, v⟫_ℝ = ‖v‖
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
    field_simp

private theorem trace_comp (V : ι → E) (L : F →L[ℝ] ℝ)
    {f : E → F} {x : E} (hf : ContDiffAt ℝ 2 f x) :
    secondTrace V (L ∘ f) x = L (secondTrace V f x) := by
  unfold secondTrace
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  have h := covariantHessian_comp_add (fun _ _ => (0 : E))
    (fun _ _ => (0 : F)) (fun _ _ => (0 : ℝ)) f L x (V i) (V i) hf
    L.contDiff.contDiffAt
  have hL : fderiv ℝ (fun y => L y) = fun _ : F => L := by
    funext y
    exact L.hasFDerivAt.fderiv
  simpa [covariantHessian, hL] using h

private theorem trace_sub (V : ι → E) {f g : E → F} {x : E}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    secondTrace V (fun y => f y - g y) x = secondTrace V f x - secondTrace V g x := by
  have h : fderiv ℝ (fun y => f y - g y) =ᶠ[𝓝 x]
      (fderiv ℝ f - fderiv ℝ g) := by
    filter_upwards [hf.eventually (by simp), hg.eventually (by simp)] with y hy hy'
    exact ((hy.differentiableAt (by norm_num)).hasFDerivAt.sub
      (hy'.differentiableAt (by norm_num)).hasFDerivAt).fderiv
  have hd := (((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt
    (by norm_num)).hasFDerivAt.sub
    ((hg.fderiv_right (m := 1) (by norm_num)).differentiableAt
      (by norm_num)).hasFDerivAt).fderiv
  unfold secondTrace
  rw [h.fderiv_eq, hd]
  simp only [ContinuousLinearMap.sub_apply, Finset.sum_sub_distrib]

private theorem derivative_cauchy [ProperSpace E] {V : E → ι → E} {a : E}
    {R K B : ℝ} {f : ℕ → E → F}
    (hR : 0 < R) (hB : 0 ≤ B) (hV : FrameBounds V (closedBall a R) K)
    (hs : ∃ N : ℕ, ∀ n ≥ N, ∀ x ∈ closedBall a R,
      ContDiffAt ℝ 2 (f n) x ∧ ‖secondTrace (V x) (f n) x‖ ≤ B)
    (hc : SeqCauchyOn (closedBall a R) f) :
    SeqCauchyOn (closedBall a (R / 2)) (fun n => fderiv ℝ (f n)) := by
  intro ε hε
  let k := min ε 1
  have hk : 0 < k := lt_min hε zero_lt_one
  obtain ⟨δ, hδ, he⟩ := scalar_interior_gradient hR hV
    (show 0 ≤ 2 * B by positivity) hk (min_le_right _ _)
  obtain ⟨N, hN⟩ := hs
  obtain ⟨P, hP⟩ := hc δ hδ
  refine ⟨max N P, ?_⟩
  intro n hn m hm x hx
  have hn' := (le_max_left N P).trans hn
  have hm' := (le_max_left N P).trans hm
  let g : E → F := fun y => f n y - f m y
  have hg (y : E) (hy : y ∈ closedBall a R) : ContDiffAt ℝ 2 g y :=
    (hN n hn' y hy).1.sub (hN m hm' y hy).1
  have hx' : x ∈ closedBall a R :=
    closedBall_subset_closedBall (half_le_self hR.le) hx
  have hdg : fderiv ℝ g x = fderiv ℝ (f n) x - fderiv ℝ (f m) x :=
    (((hN n hn' x hx').1.differentiableAt (by norm_num)).hasFDerivAt.sub
      ((hN m hm' x hx').1.differentiableAt (by norm_num)).hasFDerivAt).fderiv
  change ‖fderiv ℝ (f n) x - fderiv ℝ (f m) x‖ ≤ ε
  rw [← hdg]
  refine le_trans ?_ (show k ≤ ε from min_le_left _ _)
  apply ContinuousLinearMap.opNorm_le_bound _ hk.le
  intro v
  obtain ⟨L, hL, hv⟩ := norming (fderiv ℝ g x v)
  have hL' (u : F) : ‖L u‖ ≤ ‖u‖ := by
    exact (L.le_opNorm u).trans (by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hL (norm_nonneg u))
  have hsm (y : E) (hy : y ∈ closedBall a R) : ContDiffAt ℝ 2 (L ∘ g) y :=
    L.contDiff.contDiffAt.comp y (hg y hy)
  have ht (y : E) (hy : y ∈ closedBall a R) :
      |secondTrace (V y) (L ∘ g) y| ≤ 2 * B := by
    rw [trace_comp _ _ (hg y hy), ← Real.norm_eq_abs]
    refine (hL' _).trans ?_
    have t := trace_sub (V y) (hN n hn' y hy).1 (hN m hm' y hy).1
    change secondTrace (V y) g y = _ at t
    rw [t]
    exact (norm_sub_le _ _).trans (by
      linarith only [(hN n hn' y hy).2, (hN m hm' y hy).2])
  have hsmall (y : E) (hy : y ∈ closedBall a R) : |(L ∘ g) y| ≤ δ := by
    rw [← Real.norm_eq_abs]
    exact (hL' _).trans (hP n ((le_max_right N P).trans hn)
      m ((le_max_right N P).trans hm) y hy)
  have h := he (L ∘ g) hsm ht hsmall x hx v
  rw [fderiv_comp x L.hasFDerivAt.differentiableAt
    ((hg x hx').differentiableAt (by norm_num)), L.hasFDerivAt.fderiv,
    ContinuousLinearMap.comp_apply, hv] at h
  exact h

private theorem derivative_of_limit {S : Set E} {f : ℕ → E → F} {g : E → F}
    {D : E → E →L[ℝ] F} {x : E} (hs : S ∈ 𝓝 x)
    (hf : ∃ N : ℕ, ∀ n ≥ N, ∀ y ∈ S, DifferentiableAt ℝ (f n) y)
    (hp : ∀ y ∈ S, Tendsto (fun n => f n y) atTop (𝓝 (g y)))
    (hu : SeqUniformOn S (fun n => fderiv ℝ (f n)) D)
    (hd : ContinuousAt D x) : HasFDerivAt g (D x) x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  have hc' := half_pos hc
  obtain ⟨N, hN⟩ := hf
  obtain ⟨M, hM⟩ := hu (c / 2) hc'
  have hnear : {y | y ∈ S ∧ ‖D y - D x‖ < c / 2} ∈ 𝓝 x := by
    have he : ∀ᶠ y in 𝓝 x, dist (D y) (D x) < c / 2 :=
      hd.preimage_mem_nhds (ball_mem_nhds _ hc')
    filter_upwards [hs, he] with y hy hy'
    exact ⟨hy, by simpa only [dist_eq_norm] using hy'⟩
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp hnear
  have hx : x ∈ ball x r := mem_ball_self hr
  filter_upwards [ball_mem_nhds (0 : E) hr] with v hv
  have hv' : x + v ∈ ball x r := by
    simpa only [mem_ball, dist_eq_norm, add_sub_cancel_left, sub_zero] using hv
  have hl : Tendsto (fun n => ‖f n (x + v) - f n x - D x v‖) atTop
      (𝓝 ‖g (x + v) - g x - D x v‖) :=
    (((hp _ (hsub hv').1).sub (hp x (hsub hx).1)).sub tendsto_const_nhds).norm
  refine le_of_tendsto hl (eventually_atTop.mpr ⟨max N M, ?_⟩)
  intro n hn
  let u : E → F := fun y => f n y - D x y
  have du (y : E) (hy : y ∈ ball x r) :
      HasFDerivAt u (fderiv ℝ (f n) y - D x) y :=
    (hN n ((le_max_left N M).trans hn) y (hsub hy).1).hasFDerivAt.sub
      (D x).hasFDerivAt
  have db (y : E) (hy : y ∈ ball x r) : ‖fderiv ℝ u y‖ ≤ c := by
    rw [(du y hy).fderiv]
    have h₁ := hM n ((le_max_right N M).trans hn) y (hsub hy).1
    have h₂ := (hsub hy).2
    have h₃ := dist_triangle (fderiv ℝ (f n) y) (D y) (D x)
    simp only [dist_eq_norm] at h₃
    linarith only [h₁, h₂, h₃]
  have hm := mean_dist (convex_ball x r) (fun y hy => (du y hy).differentiableAt)
    db hv' hx
  rw [dist_eq_norm, dist_eq_norm, add_sub_cancel_left] at hm
  dsimp only [u] at hm
  rw [show f n (x + v) - D x (x + v) - (f n x - D x x) =
    f n (x + v) - f n x - D x v by rw [map_add]; abel] at hm
  exact hm

/-- Uniform convergence of a locally trace-bounded sequence improves to
uniform convergence of the first derivatives on the smaller ball. -/
theorem first_derivatives_converge [ProperSpace E] [CompleteSpace F]
    {V : E → ι → E} {a : E} {R K B : ℝ} {f : ℕ → E → F} {g : E → F}
    (hR : 0 < R) (hB : 0 ≤ B) (hV : FrameBounds V (closedBall a R) K)
    (hs : ∃ N : ℕ, ∀ n ≥ N, ∀ x ∈ closedBall a R,
      ContDiffAt ℝ 2 (f n) x ∧ ‖secondTrace (V x) (f n) x‖ ≤ B)
    (hc : SeqCauchyOn (closedBall a R) f)
    (hp : ∀ x ∈ closedBall a R, Tendsto (fun n => f n x) atTop (𝓝 (g x))) :
    SeqUniformOn (ball a (R / 2)) f g ∧
    SeqUniformOn (ball a (R / 2)) (fun n => fderiv ℝ (f n)) (fderiv ℝ g) ∧
    ∀ x ∈ ball a (R / 2), DifferentiableAt ℝ g x ∧ ContinuousAt (fderiv ℝ g) x := by
  classical
  let S := closedBall a (R / 2)
  have sub : S ⊆ closedBall a R := closedBall_subset_closedBall (half_le_self hR.le)
  have hdc := derivative_cauchy hR hB hV hs hc
  have hex (x : E) : ∃ l : E →L[ℝ] F, x ∈ S →
      Tendsto (fun n => fderiv ℝ (f n) x) atTop (𝓝 l) := by
    by_cases hx : x ∈ S
    · obtain ⟨l, hl⟩ := hdc.limit_at hx
      exact ⟨l, fun _ => hl⟩
    exact ⟨0, fun h => False.elim (hx h)⟩
  choose D hD using hex
  have hu := hdc.uniform (g := D) hD
  obtain ⟨N, hN⟩ := hs
  have hn (x : E) (hx : x ∈ ball a (R / 2)) : S ∈ 𝓝 x :=
    mem_of_superset (isOpen_ball.mem_nhds hx) ball_subset_closedBall
  have hcont (x : E) (hx : x ∈ ball a (R / 2)) : ContinuousAt D x := by
    apply continuous_limit (hn x hx) hu
    refine ⟨N, ?_⟩
    intro n hn'
    exact ((hN n hn' x (sub (ball_subset_closedBall hx))).1.fderiv_right
      (m := 1) (by norm_num)).continuousAt
  have hd (x : E) (hx : x ∈ ball a (R / 2)) : HasFDerivAt g (D x) x := by
    refine derivative_of_limit (hn x hx) ?_ (fun y hy => hp y (sub hy)) hu (hcont x hx)
    exact ⟨N, fun n hn' y hy => (hN n hn' y (sub hy)).1.differentiableAt (by norm_num)⟩
  have he (x : E) (hx : x ∈ ball a (R / 2)) : fderiv ℝ g x = D x := (hd x hx).fderiv
  refine ⟨?_, ?_, ?_⟩
  · intro ε hε
    obtain ⟨P, hP⟩ := hc.uniform hp ε hε
    exact ⟨P, fun n hn' x hx => hP n hn' x (sub (ball_subset_closedBall hx))⟩
  · intro ε hε
    obtain ⟨P, hP⟩ := hu ε hε
    refine ⟨P, ?_⟩
    intro n hn' x hx
    rw [he x hx]
    exact hP n hn' x (ball_subset_closedBall hx)
  intro x hx
  refine ⟨(hd x hx).differentiableAt, ?_⟩
  change Tendsto (fderiv ℝ g) (𝓝 x) (𝓝 (fderiv ℝ g x))
  rw [he x hx]
  refine (hcont x hx).tendsto.congr' ?_
  filter_upwards [isOpen_ball.mem_nhds hx] with y hy
  exact (he y hy).symm

end ComplexFiberBundle.Analysis.HarmonicMaps.LocalCompactness

end