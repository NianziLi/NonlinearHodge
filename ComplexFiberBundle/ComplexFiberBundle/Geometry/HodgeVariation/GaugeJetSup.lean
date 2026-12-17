import ComplexFiberBundle.Geometry.HodgeVariation.GaugeJetBound
import ComplexFiberBundle.Geometry.HodgeVariation.SquarePointEstimate

noncomputable section
open Complex Set Filter MeasureTheory Metric
open scoped Topology ContDiff NNReal ENNReal
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.CompactJet.JetBound
open SobolevPoint
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000


private theorem small_square {δ : ℝ} (hδ : 0 < δ) :
    ∃ e : Plane ≃L[ℝ] ℂ, ∀ p ∈ box, ‖e p‖ ≤ δ := by
  let E := Complex.equivRealProdCLM.symm
  have hB : IsCompact box := isCompact_Icc.prod isCompact_Icc
  obtain ⟨C,hC⟩ := hB.exists_bound_of_continuousOn E.continuous.continuousOn
  let r := δ / (|C| + 1)
  have hc : 0 < |C| + 1 := by positivity
  have hr : 0 < r := div_pos hδ hc
  let L : Plane →L[ℝ] ℂ := r • E.toContinuousLinearMap
  have hi : Function.Injective L := fun _ _ he =>
    E.injective (smul_right_injective ℂ hr.ne' he)
  have hs : Function.Surjective L := by
    intro x
    refine ⟨E.symm (r⁻¹ • x),?_⟩
    change r • E (E.symm (r⁻¹ • x)) = x
    rw [E.apply_symm_apply,smul_inv_smul₀ hr.ne']
  refine ⟨ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.mpr hi)
    (LinearMap.range_eq_top.mpr hs),?_⟩
  intro p hp
  change ‖r • E p‖ ≤ δ
  rw [norm_smul,Real.norm_of_nonneg hr.le]
  calc
    r * ‖E p‖ ≤ r * (|C| + 1) :=
      mul_le_mul_of_nonneg_left ((hC p hp).trans (by linarith [le_abs_self C])) hr.le
    _ = δ := div_mul_cancel₀ _ hc.ne'

private theorem square_image_measure (e : Plane ≃L[ℝ] ℂ) :
    ∃ a : ℝ≥0, ∀ z : ℂ,
      MeasurePreserving (fun p : Plane => z + e p) volume (a • (volume : Measure ℂ)) := by
  let μ := Measure.map e volume
  refine ⟨Measure.addHaarScalarFactor μ volume,fun z => ?_⟩
  have he : MeasurePreserving e volume μ := ⟨e.continuous.measurable,rfl⟩
  rw [← Measure.isAddLeftInvariant_eq_smul μ volume]
  exact (measurePreserving_add_left μ z).comp he

private theorem l2_sq {f : ℂ → ℂ} {μ : Measure ℂ} (h : MemLp f 2 μ) :
    (∫ z, ‖f z‖ ^ 2 ∂μ) = lpNorm f 2 μ ^ 2 := by
  rw [← toReal_eLpNorm,← Lp.norm_toLp _ h,← real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [h.coeFn_toLp] with z hz
  change ‖f z‖ ^ 2 = inner ℝ (h.toLp f z) (h.toLp f z)
  rw [hz,real_inner_self_eq_norm_sq]

variable {U : Set ℂ} {k : ℕ} {f : ℕ → ℂ → ℂ}

private theorem square_integral (hf : JetBound U k f)
    (e : Plane ≃L[ℝ] ℂ) (K H : Set ℂ) (hH : IsCompact H) (hs : H ⊆ U)
    (hKH : ∀ z ∈ K, MapsTo (fun p : Plane => z + e p) box H)
    (l : List ℂ) (hl : l.length ≤ k) :
    ∃ C : ℝ, ∀ n z, z ∈ K →
      IntegrableOn (fun p => ‖spatial l (f n) (z + e p)‖ ^ 2) box ∧
      (∫ p in box, ‖spatial l (f n) (z + e p)‖ ^ 2) ≤ C := by
  obtain ⟨D,hD⟩ := hf.2 l hl H hH hs
  obtain ⟨a,ha⟩ := square_image_measure e
  refine ⟨(a : ℝ) * D ^ 2,?_⟩
  intro n z hz
  let F := spatial l (f n)
  let E := fun p => z + e p
  have hm : MeasurableEmbedding E :=
    (e.toHomeomorph.trans (Homeomorph.addLeft z)).measurableEmbedding
  have hc : ContinuousOn F H := fun w hw =>
    (spatial_smooth (hf.1 n w (hs hw)) l).continuousAt.continuousWithinAt
  have hL : MemLp F 2 (volume.restrict H) :=
    (memLp_two_iff_integrable_sq_norm (hc.aestronglyMeasurable hH.measurableSet)).mpr
      ((hc.norm.pow 2).integrableOn_compact hH)
  have hI := (memLp_two_iff_integrable_sq_norm hL.aestronglyMeasurable).mp hL
  constructor
  · have hB : IsCompact box := isCompact_Icc.prod isCompact_Icc
    have he : Continuous E := continuous_const.add e.continuous
    exact ((hc.comp he.continuousOn (hKH z hz)).norm.pow 2).integrableOn_compact hB
  · have hp : MeasurePreserving E volume (a • (volume : Measure ℂ)) := ha z
    change (∫ p in box, ‖F (E p)‖ ^ 2) ≤ _
    rw [← hp.setIntegral_image_emb hm (fun w => ‖F w‖^2) box,
      Measure.restrict_smul,integral_smul_nnreal_measure]
    apply mul_le_mul_of_nonneg_left _ a.coe_nonneg
    calc
      (∫ w in E '' box, ‖F w‖ ^ 2) ≤ ∫ w in H, ‖F w‖ ^ 2 :=
        setIntegral_mono_set hI (ae_of_all _ fun _ => sq_nonneg _) (ae_of_all _ fun _ hw =>
          (hKH z hz).image_subset hw)
      _ = lpNorm F 2 (volume.restrict H) ^ 2 := l2_sq hL
      _ ≤ D ^ 2 := pow_le_pow_left₀ lpNorm_nonneg (hD n) 2


private theorem partial_translate (e : Plane ≃L[ℝ] ℂ) (z : ℂ) (p v : Plane)
    {F : ℂ → ℂ} (hF : DifferentiableAt ℝ F (z + e p)) :
    partialAt v (fun t => F (z + e t)) p = fderiv ℝ F (z + e p) (e v) := by
  have he : HasFDerivAt (fun t => z + e t) e.toContinuousLinearMap p :=
    (e.hasFDerivAt (x := p)).const_add z
  exact DFunLike.congr_fun (hF.hasFDerivAt.comp p he).fderiv v

/-- Two extra orders of uniform local L² control give pointwise bounds
on any compact subset, in every fixed list of real directions. -/
theorem sup_bound (hf : JetBound U k f) (hU : IsOpen U)
    (l : List ℂ) (hl : l.length + 2 ≤ k) (K : Set ℂ) (hK : IsCompact K) (hs : K ⊆ U) :
    ∃ C : ℝ, ∀ n z, z ∈ K → ‖spatial l (f n) z‖ ≤ C := by
  obtain ⟨δ,hδ,hδU⟩ := hK.exists_cthickening_subset_open hU hs
  obtain ⟨e,he⟩ := small_square hδ
  let H := cthickening δ K
  have hKH : ∀ z ∈ K, MapsTo (fun p => z + e p) box H := by
    intro z hz p hp
    apply mem_cthickening_of_dist_le _ z _ _ hz
    rw [dist_eq_norm,add_sub_cancel_left]
    exact he p hp
  have hi := hf.square_integral e K H hK.cthickening hδU hKH
  obtain ⟨C₀,h₀⟩ := hi l (by omega)
  obtain ⟨C₁,h₁⟩ := hi (e ex :: l) (by simp only [List.length_cons]; omega)
  obtain ⟨C₂,h₂⟩ := hi (e ey :: l) (by simp only [List.length_cons]; omega)
  obtain ⟨C₃,h₃⟩ := hi (e ey :: e ex :: l) (by simp only [List.length_cons]; omega)
  refine ⟨Real.sqrt (4 * (C₀ + C₂ + (C₁ + C₃))),?_⟩
  intro n z hz
  let F := fun (q : List ℂ) (p : Plane) => spatial q (f n) (z + e p)
  have hmem : ∀ p ∈ box, z + e p ∈ U := fun p hp => hδU (hKH z hz hp)
  have hc (p : Plane) (hp : p ∈ box) : ContDiffAt ℝ 2 (F l) p := by
    have ha : ContDiffAt ℝ ∞ (fun p => z + e p) p := contDiffAt_const.add e.contDiff.contDiffAt
    exact ((spatial_smooth (hf.1 n _ (hmem p hp)) l).comp p ha).of_le (by simp)
  have hb : (0 : Plane) ∈ box := ⟨⟨le_rfl,zero_le_one⟩,⟨le_rfl,zero_le_one⟩⟩
  have ho := smooth_square_estimate (F l) hc 0 hb
  have hv (v : Plane) (q : List ℂ) (p : Plane) (hp : z + e p ∈ U) :
      partialAt v (F q) p = F (e v :: q) p :=
    partial_translate e z p v ((spatial_smooth (hf.1 n _ hp) q).differentiableAt (by simp))
  have hm (p : Plane) (hp : p ∈ box) :
      partialAt ey (partialAt ex (F l)) p = F (e ey :: e ex :: l) p := by
    have heq : partialAt ex (F l) =ᶠ[𝓝 p] F (e ex :: l) := by
      have hd : ContinuousAt (fun w => z + e w) p := continuousAt_const.add e.continuous.continuousAt
      filter_upwards [hd.eventually (hU.eventually_mem (hmem p hp))] with t ht
      exact hv ex l t ht
    rw [← hv ey _ p (hmem p hp)]
    exact DFunLike.congr_fun heq.fderiv_eq ey
  have heq : (∫ t in box, fourSquares (F l) (partialAt ex (F l))
      (partialAt ey (F l)) (partialAt ey (partialAt ex (F l))) t) =
      ∫ t in box, fourSquares (F l) (F (e ex :: l)) (F (e ey :: l)) (F (e ey :: e ex :: l)) t := by
    refine setIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Icc) ?_
    intro t ht
    rw [fourSquares,fourSquares,hm t ht,hv ex _ _ (hmem t ht),hv ey _ _ (hmem t ht)]
  rw [heq] at ho
  obtain ⟨hI₀,hb₀⟩ := h₀ n z hz
  obtain ⟨hI₁,hb₁⟩ := h₁ n z hz
  obtain ⟨hI₂,hb₂⟩ := h₂ n z hz
  obtain ⟨hI₃,hb₃⟩ := h₃ n z hz
  have heval : F l 0 = spatial l (f n) z := by simp [F]
  rw [heval] at ho
  apply Real.le_sqrt_of_sq_le
  apply ho.trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  unfold fourSquares F
  have hab := integral_add (hI₀.add hI₂) (hI₁.add hI₃)
  simp only [Pi.add_apply] at hab
  rw [hab,integral_add hI₀ hI₂,integral_add hI₁ hI₃]
  exact add_le_add (add_le_add hb₀ hb₂) (add_le_add hb₁ hb₃)

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.CompactJet.JetBound
end

