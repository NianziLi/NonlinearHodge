import ComplexFiberBundle.Geometry.Mabuchi.StripApproximationData
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz

noncomputable section
open Set Filter Metric
open scoped NNReal Topology ContDiff
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback

namespace ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ} {U : StripPoint n → ℝ} {x : Coord n} {r : ℝ} {L : ℝ≥0}

private theorem strip_taylor
    (hd : DifferentiableOn ℝ U (Ioo (0:ℝ) 1 ×ˢ ball x r))
    (hl : LipschitzOnWith L (fderiv ℝ U) (Ioo (0:ℝ) 1 ×ˢ ball x r))
    {p q : StripPoint n} (hp : p ∈ Ioo (0:ℝ) 1 ×ˢ ball x r)
    (hq : q ∈ Ioo (0:ℝ) 1 ×ˢ ball x r) :
    ‖U q - U p - fderiv ℝ U p (q - p)‖ ≤ L * ‖q-p‖ * ‖q-p‖ := by
  let V := (Ioo (0:ℝ) 1 ×ˢ ball x r) ∩ closedBall p ‖q-p‖
  have hv : Convex ℝ V := ((convex_Ioo (0:ℝ) 1).prod (convex_ball x r)).inter
    (convex_closedBall _ _)
  have h₁ : p ∈ V := ⟨hp,mem_closedBall_self (norm_nonneg _)⟩
  have h₂ : q ∈ V := ⟨hq,mem_closedBall.mpr (dist_eq_norm _ _).le⟩
  refine hv.norm_image_sub_le_of_norm_fderiv_le' (𝕜 := ℝ) ?_ ?_ h₁ h₂
  · intro y hy
    exact hd.differentiableAt ((isOpen_Ioo.prod isOpen_ball).mem_nhds hy.1)
  intro y hy
  rw [← dist_eq_norm]
  exact (hl.dist_le_mul y hy.1 p hp).trans
    (mul_le_mul_of_nonneg_left (mem_closedBall.mp hy.2) L.coe_nonneg)

private theorem strip_deriv_unique :
    UniqueDiffOn ℝ (Icc (0:ℝ) 1 ×ˢ (univ : Set (Coord n))) := by
  apply uniqueDiffOn_convex ((convex_Icc _ _).prod (convex_univ))
  rw [interior_prod_eq,interior_Icc,interior_univ]
  exact ⟨(1/2,0),⟨by norm_num,by norm_num⟩,mem_univ _⟩

/-- Approach a strip point in the time coordinate, preserving both the
limit of the function and convergence of the interior differentials. -/
private theorem strip_sequence
    (hl : LipschitzOnWith L (fderiv ℝ U) (Ioo (0:ℝ) 1 ×ˢ ball x r))
    (hc : ∀ z ∈ ball x r, ContinuousOn (fun t => U (t,z)) (Icc (0:ℝ) 1))
    {p : StripPoint n} (hp : p ∈ Icc (0:ℝ) 1 ×ˢ ball x r) :
    ∃ (a : ℕ → StripPoint n) (G : StripPoint n →L[ℝ] ℝ),
      (∀ i, a i ∈ Ioo (0:ℝ) 1 ×ˢ ball x r) ∧ Tendsto a atTop (𝓝 p) ∧
      Tendsto (U ∘ a) atTop (𝓝 (U p)) ∧ Tendsto (fderiv ℝ U ∘ a) atTop (𝓝 G) := by
  have ha : p.1 ∈ closure (Ioo (0:ℝ) 1) := by rw [closure_Ioo zero_ne_one]; exact hp.1
  obtain ⟨t,ht,ht'⟩ := mem_closure_iff_seq_limit.mp ha
  let a := fun i => (t i,p.2)
  have hm (i) : a i ∈ Ioo (0:ℝ) 1 ×ˢ ball x r := ⟨ht i,hp.2⟩
  have he : Tendsto a atTop (𝓝 p) := ht'.prodMk_nhds tendsto_const_nhds
  have hu : Tendsto (U ∘ a) atTop (𝓝 (U p)) :=
    (hc _ hp.2 _ hp.1).tendsto.comp (tendsto_nhdsWithin_iff.mpr
      ⟨ht',Eventually.of_forall (fun i => Ioo_subset_Icc_self (ht i))⟩)
  obtain ⟨G,hG⟩ := cauchySeq_tendsto_of_complete
    (hl.cauchySeq_comp he.cauchySeq (range_subset_iff.mpr hm))
  exact ⟨a,G,hm,he,hu,hG⟩

private theorem strip_sequence_derivative
    (hd : DifferentiableOn ℝ U (Ioo (0:ℝ) 1 ×ˢ ball x r))
    (hl : LipschitzOnWith L (fderiv ℝ U) (Ioo (0:ℝ) 1 ×ˢ ball x r))
    (hc : ∀ z ∈ ball x r, ContinuousOn (fun t => U (t,z)) (Icc (0:ℝ) 1))
    {p : StripPoint n} (hp : p ∈ Icc (0:ℝ) 1 ×ˢ ball x r)
    {a : ℕ → StripPoint n} {G : StripPoint n →L[ℝ] ℝ}
    (ha : ∀ i, a i ∈ Ioo (0:ℝ) 1 ×ˢ ball x r)
    (he : Tendsto a atTop (𝓝 p)) (hu : Tendsto (U ∘ a) atTop (𝓝 (U p)))
    (hG : Tendsto (fderiv ℝ U ∘ a) atTop (𝓝 G)) :
    HasFDerivWithinAt U G (Icc (0:ℝ) 1 ×ˢ (univ : Set (Coord n))) p := by
  have ht (q : StripPoint n) (hq : q ∈ Icc (0:ℝ) 1 ×ˢ ball x r) :
      ‖U q - U p - G (q - p)‖ ≤ L * ‖q-p‖ * ‖q-p‖ := by
    obtain ⟨b,_,hb,hb',hv,_⟩ := strip_sequence hl hc hq
    have hy := (hb'.sub he).norm
    have happ : Continuous (fun v : (StripPoint n →L[ℝ] ℝ) × StripPoint n => v.1 v.2) :=
      continuous_fst.clm_apply continuous_snd
    have hg : Tendsto (fun i => fderiv ℝ U (a i) (b i - a i)) atTop (𝓝 (G (q-p))) :=
      (happ.tendsto (G,q-p)).comp (hG.prodMk_nhds (hb'.sub he))
    exact le_of_tendsto_of_tendsto
      ((hv.sub hu).sub hg).norm
      ((hy.const_mul (L:ℝ)).mul hy)
      (Eventually.of_forall (fun i => strip_taylor hd hl (ha i) (hb i)))
  let S := Icc (0:ℝ) 1 ×ˢ (univ : Set (Coord n))
  have h0 : Tendsto (fun q => (L:ℝ) * ‖q-p‖) (𝓝[S] p) (𝓝 0) := by
    have hi : Tendsto (fun y => y) (𝓝[S] p) (𝓝 p) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [sub_self,norm_zero,mul_zero] using
      (hi.sub (tendsto_const_nhds (x := p))).norm.const_mul (L:ℝ)
  rw [hasFDerivWithinAt_iff_tendsto]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0
    (Eventually.of_forall (fun _ => mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (norm_nonneg _))) ?_
  have hb : ∀ᶠ q in 𝓝[S] p, q.2 ∈ ball x r :=
    (continuousAt_snd.eventually (isOpen_ball.eventually_mem hp.2)).filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin,hb] with q hq hq'
  by_cases hz : q = p
  · simp [hz]
  exact (inv_mul_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hz))).mpr
    ((ht q ⟨hq.1,hq'⟩).trans_eq (mul_comm _ _))

/-- A continuous trace in time identifies the boundary differential.
The closed strip inherits the original interior Lipschitz constant. -/
theorem stripD_boundary
    (hd : DifferentiableOn ℝ U (Ioo (0:ℝ) 1 ×ˢ ball x r))
    (hl : LipschitzOnWith L (fderiv ℝ U) (Ioo (0:ℝ) 1 ×ˢ ball x r))
    (hc : ∀ z ∈ ball x r, ContinuousOn (fun t => U (t,z)) (Icc (0:ℝ) 1)) :
    (∀ p ∈ Icc (0:ℝ) 1 ×ˢ ball x r,
      HasFDerivWithinAt U (stripD U p) (Icc (0:ℝ) 1 ×ˢ (univ : Set (Coord n))) p) ∧
    LipschitzOnWith L (stripD U) (Icc (0:ℝ) 1 ×ˢ ball x r) := by
  have aux (p : StripPoint n) (hp : p ∈ Icc (0:ℝ) 1 ×ˢ ball x r) :
      HasFDerivWithinAt U (stripD U p) (Icc (0:ℝ) 1 ×ˢ (univ : Set (Coord n))) p ∧
      ∃ a : ℕ → StripPoint n, (∀ i, a i ∈ Ioo (0:ℝ) 1 ×ˢ ball x r) ∧
        Tendsto a atTop (𝓝 p) ∧ Tendsto (fderiv ℝ U ∘ a) atTop (𝓝 (stripD U p)) := by
    obtain ⟨a,G,ha,he,hu,hG⟩ := strip_sequence hl hc hp
    have h := strip_sequence_derivative hd hl hc hp ha he hu hG
    have eq : stripD U p = G := h.fderivWithin (strip_deriv_unique p ⟨hp.1,mem_univ _⟩)
    rw [eq]
    exact ⟨h,a,ha,he,hG⟩
  refine ⟨fun p hp => (aux p hp).1,lipschitzOnWith_iff_dist_le_mul.mpr ?_⟩
  intro p hp q hq
  obtain ⟨a,ha,ha',h₁⟩ := (aux p hp).2
  obtain ⟨b,hb,hb',h₂⟩ := (aux q hq).2
  exact le_of_tendsto_of_tendsto (h₁.dist h₂) ((ha'.dist hb').const_mul (L:ℝ))
    (Eventually.of_forall (fun i => hl.dist_le_mul _ (ha i) _ (hb i)))

theorem stripD_space {t : ℝ} {z : Coord n} (ht : t ∈ Icc (0:ℝ) 1)
    (h : HasFDerivWithinAt U (stripD U (t,z)) (Icc (0:ℝ) 1 ×ˢ (univ : Set (Coord n))) (t,z)) :
    fderiv ℝ (fun x => U (t,x)) z =
      (stripD U (t,z)).comp (ContinuousLinearMap.inr ℝ ℝ (Coord n)) := by
  have h₀ : HasFDerivAt (fun w : Coord n => (t,w)) (ContinuousLinearMap.inr ℝ ℝ (Coord n)) z :=
    (hasFDerivAt_const t z).prodMk (hasFDerivAt_id z)
  exact (h.comp_hasFDerivAt z h₀ (Eventually.of_forall fun _ => ⟨ht,mem_univ _⟩)).fderiv

end ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic
end
