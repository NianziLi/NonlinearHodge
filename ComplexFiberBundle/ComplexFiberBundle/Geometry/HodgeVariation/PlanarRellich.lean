import ComplexFiberBundle.Geometry.HodgeVariation.PlanarFourierSamples

noncomputable section
open Set Filter Topology Metric MeasureTheory
open scoped ContDiff FourierTransform SchwartzMap RealInnerProductSpace Real
namespace ComplexFiberBundle.Geometry.HodgeVariation.PlanarDolbeault
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 250000

open FourierTransform
private def unitBallIndicator (R : ℝ) : ℂ → ℝ :=
  (closedBall (0:ℂ) R).indicator (fun _ => 1)

private theorem unitBallIndicator_mem (R : ℝ) :
    MemLp (unitBallIndicator R) 2 volume :=
  memLp_indicator_const 2 measurableSet_closedBall.nullMeasurableSet 1
    (Or.inr (isCompact_closedBall (0:ℂ) R).measure_lt_top.ne)

private theorem lpNorm_scale {p : ℝ} (hp : 0 < p) (g : ℂ → ℝ) :
    lpNorm (p • g) 2 volume = p * lpNorm g 2 volume := by
  rw [lpNorm_const_smul,coe_nnNorm,Real.norm_of_nonneg hp.le]

theorem fourier_low_high (f g : 𝓢(ℂ, ℂ)) {R a δ C : ℝ}
    (ha : 0 < a) (hR : 1 = a * π * R) (hd : 0 < δ)
    (hdf : lpNorm (dbar ⇑f) 2 volume ≤ C) (hdg : lpNorm (dbar ⇑g) 2 volume ≤ C)
    (hlo : ∀ ξ ∈ closedBall (0:ℂ) R, dist (𝓕 f ξ) (𝓕 g ξ) ≤ δ) :
    lpNorm ⇑(f - g) 2 volume ≤ δ * lpNorm (unitBallIndicator R) 2 volume + a * (C+C) := by
  let D : 𝓢(ℂ, ℂ) := 𝓕 (schwartzDbar f) - 𝓕 (schwartzDbar g)
  have hDf : lpNorm ⇑(𝓕 (schwartzDbar f) : 𝓢(ℂ, ℂ)) 2 volume ≤ C := by
    rwa [schwartz_plancherel,schwartzDbar_coe]
  have hDg : lpNorm ⇑(𝓕 (schwartzDbar g) : 𝓢(ℂ, ℂ)) 2 volume ≤ C := by
    rwa [schwartz_plancherel,schwartzDbar_coe]
  have hD : lpNorm ⇑D 2 volume ≤ C+C :=
    (lpNorm_sub_le ((𝓕 (schwartzDbar f) : 𝓢(ℂ, ℂ)).memLp 2 volume)
      (g := ⇑(𝓕 (schwartzDbar g) : 𝓢(ℂ, ℂ))) (by norm_num)).trans (add_le_add hDf hDg)
  let b := fun ξ => ‖D ξ‖
  have hmem : MemLp b 2 volume := (D.memLp 2 volume).norm
  have hm (ξ : ℂ) : ‖𝓕 (f-g) ξ‖ ≤ (δ • unitBallIndicator R + a • b) ξ := by
    change _ ≤ δ * unitBallIndicator R ξ + a * ‖D ξ‖
    rw [FourierTransform.fourier_sub]
    by_cases hξ : ξ ∈ closedBall (0:ℂ) R
    · rw [unitBallIndicator,indicator_of_mem hξ,mul_one]
      exact ((show ‖𝓕 f ξ - 𝓕 g ξ‖ ≤ δ by simpa only [dist_eq_norm] using hlo ξ hξ)).trans
        (le_add_of_nonneg_right (by positivity))
    rw [unitBallIndicator,indicator_of_notMem hξ,mul_zero,zero_add]
    have hr : R ≤ ‖ξ‖ := by
      rw [mem_closedBall,dist_zero_right,not_le] at hξ
      exact hξ.le
    have hge : 1 ≤ a * π * ‖ξ‖ := by
      calc
        _ = a * π * R := hR
        _ ≤ _ := by gcongr
    have he : D ξ = π * Complex.I * ξ * (𝓕 f ξ - 𝓕 g ξ) := by
      change 𝓕 (schwartzDbar f) ξ - 𝓕 (schwartzDbar g) ξ = _
      rw [fourier_schwartzDbar,fourier_schwartzDbar,mul_sub]
    change ‖𝓕 f ξ - 𝓕 g ξ‖ ≤ _
    rw [he,norm_mul,norm_mul,norm_mul,Complex.norm_I,mul_one,
      Complex.norm_of_nonneg Real.pi_pos.le,← mul_assoc,← mul_assoc]
    exact le_mul_of_one_le_left (norm_nonneg _) hge
  rw [← schwartz_plancherel]
  have hi := (unitBallIndicator_mem R).const_smul δ
  refine (lpNorm_mono_real (hi.add (hmem.const_smul a)) hm).trans
    ((lpNorm_add_le hi (by norm_num)).trans ?_)
  rw [lpNorm_scale hd,lpNorm_scale ha]
  have hb : lpNorm b 2 volume = lpNorm ⇑D 2 volume :=
    lpNorm_norm D.continuous.aestronglyMeasurable 2
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (hb.le.trans hD) ha.le)

private theorem schwartz_dist (f g : 𝓢(ℂ, ℂ)) :
    dist (f.toLp 2 volume) (g.toLp 2 volume) = lpNorm ⇑(f-g) 2 volume := by
  rw [Lp.dist_def]
  exact congrArg ENNReal.toReal (eLpNorm_congr_ae
    ((f.coeFn_toLp 2 volume).sub (g.coeFn_toLp 2 volume)))

/-- The bounded family lies in a totally bounded subset of L². -/
theorem schwartz_totallyBounded (f : ℕ → 𝓢(ℂ, ℂ)) {K : Set ℂ} (hK : IsCompact K)
    (hs : ∀ k, tsupport ⇑(f k) ⊆ K) {C : ℝ}
    (hC : ∀ k, lpNorm ⇑(f k) 2 volume ≤ C ∧ lpNorm (dbar ⇑(f k)) 2 volume ≤ C) :
    TotallyBounded (range (fun k => (f k).toLp 2 volume)) := by
  classical
  have hc : 0 ≤ C := lpNorm_nonneg.trans (hC 0).1
  obtain ⟨M,L,hL,hF⟩ := fourier_equi_bounds hK C
  let F := fun (i : ℕ) (ξ : ℂ) => 𝓕 (f i) ξ
  have hm (i : ℕ) (ξ : ℂ) : ‖F i ξ‖ ≤ M := (hF (f i) (hs i) (hC i).1).1 ξ
  have hl (i : ℕ) (ξ η : ℂ) : dist (F i ξ) (F i η) ≤ L * dist ξ η :=
    (hF (f i) (hs i) (hC i).1).2 ξ η
  apply Metric.totallyBounded_of_finite_discretization
  intro ε hε
  let a := ε/2 / (C+C+1)
  have ha : 0 < a := by unfold a; positivity
  have ht : a * (C+C) < ε/2 := by
    have he : a * (C+C+1) = ε/2 := div_mul_cancel₀ _ (by positivity)
    linarith only [ha,he]
  let R := 1 / (a * π)
  have hR : 1 = a * π * R := (mul_div_cancel₀ _ (by positivity)).symm
  let N := lpNorm (unitBallIndicator R) 2 volume
  have hn : 0 ≤ N := lpNorm_nonneg
  let δ := ε/2 / (N+1)
  have hd : 0 < δ := by unfold δ; positivity
  have hu : δ * N < ε/2 := by
    have he : δ * (N+1) = ε/2 := div_mul_cancel₀ _ (by positivity)
    linarith only [hd,he]
  obtain ⟨β,hβ,c,hcode⟩ := finite_frequency_samples F hL hm hl R hd
  let G := fun k => (f k).toLp 2 volume
  let idx := fun x : range G => x.property.choose
  have he (x : range G) : G (idx x) = x.val := x.property.choose_spec
  refine ⟨β,hβ,c ∘ idx,?_⟩
  intro x y hxy
  rw [← he x,← he y]
  unfold G
  rw [schwartz_dist]
  refine (fourier_low_high _ _ ha hR hd (hC (idx x)).2 (hC (idx y)).2
    (hcode (idx x) (idx y) hxy)).trans_lt ?_
  change δ * N + a * (C+C) < ε
  linarith only [ht,hu]

/-- Rellich compactness for compactly supported functions on the complex
plane controlled in L² together with the antiholomorphic derivative. -/
theorem planar_rellich (f : ℕ → ℂ → ℂ) (hf : ∀ k, ContDiff ℝ ∞ (f k))
    {K : Set ℂ} (hK : IsCompact K) (hs : ∀ k, tsupport (f k) ⊆ K) {C : ℝ}
    (hC : ∀ k, lpNorm (f k) 2 volume ≤ C ∧ lpNorm (dbar (f k)) 2 volume ≤ C) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ g : ℂ → ℂ, Measurable g ∧ MemLp g 2 volume ∧
      Tendsto (fun k => lpNorm (f (σ k) - g) 2 volume) atTop (𝓝 0) := by
  have hc (k : ℕ) : HasCompactSupport (f k) :=
    hK.of_isClosed_subset (isClosed_tsupport _) (hs k)
  let F := fun k => (hc k).toSchwartzMap (hf k)
  let G := fun k => (F k).toLp 2 volume
  have ht : TotallyBounded (range G) := schwartz_totallyBounded F hK hs hC
  have hk : IsCompact (closure (range G)) := ht.closure.isCompact_of_isClosed isClosed_closure
  obtain ⟨g,_,σ,hσ,hlim⟩ := hk.tendsto_subseq (x := G)
    (fun k => subset_closure (mem_range_self k))
  refine ⟨σ,hσ,⇑g,(Lp.stronglyMeasurable g).measurable,Lp.memLp g,?_⟩
  have he (k : ℕ) : dist ((G ∘ σ) k) g = lpNorm (f (σ k) - ⇑g) 2 volume := by
    rw [Lp.dist_def]
    have heq : ⇑((G ∘ σ) k) =ᵐ[volume] f (σ k) := (F (σ k)).coeFn_toLp 2 volume
    exact congrArg ENNReal.toReal (eLpNorm_congr_ae
      (heq.sub (EventuallyEq.rfl : ⇑g =ᵐ[volume] ⇑g)))
  exact (tendsto_iff_dist_tendsto_zero.mp hlim).congr he

end ComplexFiberBundle.Geometry.HodgeVariation.PlanarDolbeault
end
