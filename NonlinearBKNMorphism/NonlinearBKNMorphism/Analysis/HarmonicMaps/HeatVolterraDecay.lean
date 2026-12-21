import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatParametrixCorrection

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff BoundedContinuousFunction
namespace ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parametrix

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

/-- Exponentially weighted bound on a finite time interval, with no
conditions outside that interval. -/
def ExpBound {X Y : Type*} [Norm Y] (T a M : ℝ) (u : ℝ × X → Y) : Prop :=
  ∀ p : ℝ × X, p.1 ∈ Icc 0 T → Real.exp (-a * p.1) * ‖u p‖ ≤ M

theorem lagDecay {T : ℝ} {m : ℝ → ℝ}
    (hm : IntegrableOn m (Ioo 0 T)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ a : ℝ in atTop, IntegrableOn (fun s => m s * Real.exp (-a*s)) (Ioo 0 T) ∧
      (∫ s in Ioo 0 T, m s * Real.exp (-a*s)) ≤ ε := by
  let μ := volume.restrict (Ioo 0 T)
  let f := fun a s : ℝ => m s * Real.exp (-a*s)
  have h₁ (a : ℝ) : AEStronglyMeasurable (f a) μ :=
    hm.aestronglyMeasurable.mul
      ((continuous_const.mul continuous_id).rexp.aestronglyMeasurable)
  have h₂ : ∀ᶠ a : ℝ in atTop, ∀ᵐ s ∂μ, ‖f a s‖ ≤ ‖m s‖ := by
    filter_upwards [eventually_ge_atTop 0] with a ha
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    unfold f
    rw [norm_mul,Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_of_le_one_right (norm_nonneg _)
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha) hs.1.le))
  have h₃ : ∀ᵐ s ∂μ, Tendsto (fun a => f a s) atTop (𝓝 0) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have h := Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.atTop_mul_const hs.1)
    simpa only [f,neg_mul,Function.comp_apply,id_eq,mul_zero] using h.const_mul (m s)
  have h₄ := tendsto_integral_filter_of_dominated_convergence
    (μ:=μ) (F:=f) (f:=fun _ => (0:ℝ)) (fun s => ‖m s‖)
    (Eventually.of_forall h₁) h₂ hm.norm h₃
  rw [integral_zero] at h₄
  filter_upwards [h₂,h₄.eventually (gt_mem_nhds hε)] with a h₅ h₆
  exact ⟨hm.norm.mono' (h₁ a) h₅,h₆.le⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {F G J : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup J] [NormedSpace ℝ J]

/-- Any space-time Volterra kernel admitting an integrable spatial
majorant with integrable mass becomes arbitrarily small in the exponential
norm on a fixed time interval. -/
theorem volterraB_decay (B : G →L[ℝ] F →L[ℝ] J)
    (hB : ∀ a b, ‖B a b‖ ≤ ‖a‖ * ‖b‖) (R : ℝ → E → E → G) (H : ℝ → E → ℝ)
    {T ε : ℝ} (hI : IntegrableOn (fun s => ∫ z, H s z) (Ioo 0 T))
    (hS : ∀ {s : ℝ}, 0 < s → Integrable (H s))
    (hb : ∀ {s : ℝ}, 0 < s → ∀ x z, ‖R s x (x-z)‖ ≤ H s z) (hε : 0 < ε) :
    ∀ᶠ a : ℝ in atTop, ∀ (u : ℝ × E → F) {M : ℝ}, 0 ≤ M → ExpBound T a M u →
      ExpBound T a (ε*M) (volterraB B R T u) := by
  filter_upwards [lagDecay hI hε] with a ha
  intro u M hM hu p hp
  let L (s : ℝ) := if s < p.1 then
    (∫ z, B (R s p.2 (p.2-z)) (u (p.1-s,p.2-z))) else 0
  let m (s : ℝ) := ∫ z, H s z
  have hm (s : ℝ) (hs : 0 < s) : 0 ≤ m s :=
    integral_nonneg fun z => (norm_nonneg _).trans (hb hs p.2 z)
  have hd : ∀ᵐ s ∂volume.restrict (Ioo 0 T),
      ‖Real.exp (-a*p.1) • L s‖ ≤ m s * Real.exp (-a*s) * M := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    by_cases h : s < p.1
    · have hts : p.1-s ∈ Icc 0 T :=
        ⟨(sub_pos.mpr h).le,(sub_le_self _ hs.1.le).trans hp.2⟩
      have hab : Real.exp (-a*p.1) = Real.exp (-a*s) * Real.exp (-a*(p.1-s)) := by
        rw [← Real.exp_add,← mul_add,add_sub_cancel]
      have H' := ((hS hs.1).mul_const (Real.exp (-a*s))).mul_const M
      simp only [L,ite_eq_left h,← integral_smul]
      refine (norm_integral_le_of_norm_le H' (Eventually.of_forall fun z => ?_)).trans ?_
      · rw [norm_smul,Real.norm_of_nonneg (Real.exp_pos _).le,hab]
        refine (mul_le_mul_of_nonneg_left (hB _ _) (by positivity)).trans ?_
        have hz := hu (p.1-s,p.2-z) hts
        have hR := (norm_nonneg _).trans (hb hs.1 p.2 z)
        have hmul := mul_le_mul (hb hs.1 p.2 z) hz
          (mul_nonneg (Real.exp_pos _).le (norm_nonneg _)) hR
        have hs' := mul_le_mul_of_nonneg_left hmul (Real.exp_pos (-a*s)).le
        simp only [mul_assoc,mul_comm,mul_left_comm] at hs' ⊢
        exact hs'
      · rw [integral_mul_const,integral_mul_const]
    · simp only [L,ite_eq_right h,smul_zero,norm_zero]
      exact mul_nonneg (mul_nonneg (hm s hs.1) (Real.exp_pos _).le) hM
  change Real.exp (-a*p.1) * ‖∫ s in Ioo 0 T, L s‖ ≤ ε*M
  rw [← Real.norm_of_nonneg (Real.exp_pos (-a*p.1)).le,← norm_smul,← integral_smul]
  refine (norm_integral_le_of_norm_le (ha.1.mul_const M) hd).trans ?_
  rw [integral_mul_const]
  exact mul_le_mul_of_nonneg_right ha.2 hM

theorem volterra_decay (R : ℝ → E → E → ℝ) (H : ℝ → E → ℝ)
    {T ε : ℝ} (hI : IntegrableOn (fun s => ∫ z, H s z) (Ioo 0 T))
    (hS : ∀ {s : ℝ}, 0 < s → Integrable (H s))
    (hb : ∀ {s : ℝ}, 0 < s → ∀ x z, |R s x (x-z)| ≤ H s z) (hε : 0 < ε) :
    ∀ᶠ a : ℝ in atTop, ∀ (u : ℝ × E → F) {M : ℝ}, 0 ≤ M → ExpBound T a M u →
      ExpBound T a (ε*M) (volterra R T u) :=
  volterraB_decay (ContinuousLinearMap.lsmul ℝ ℝ)
    (fun r v => (norm_smul r v).le) R H hI hS hb hε

/-- A common exponential weight makes the potential, gradient and
residual arbitrarily small on any fixed finite time interval. -/
theorem heatVolterraDecay {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ E)
    (A : E → E ≃L[ℝ] E) (b : E → E) {L : ℝ} (hL : 1 ≤ L)
    (ha : ∀ x, ‖(A x).toContinuousLinearMap‖ ≤ L)
    (hi : ∀ x, ‖(A x).symm.toContinuousLinearMap‖ ≤ L)
    (hl : ∀ x y, ‖(A x).toContinuousLinearMap - (A y).toContinuousLinearMap‖ ≤ L * ‖x-y‖)
    (hb : ∀ x, ‖b x‖ ≤ L) {T ε : ℝ} (hT : 0 < T) (hε : 0 < ε) :
    ∀ᶠ a : ℝ in atTop, ∀ (u : ℝ × E → F) {M : ℝ}, 0 ≤ M → ExpBound T a M u →
      ExpBound T a (ε*M) (volterra (frozen A) T u) ∧
      ExpBound T a (ε*M)
        (volterraB (ContinuousLinearMap.smulRightL ℝ E F) (frozenGradient A) T u) ∧
      ExpBound T a (ε*M) (volterra (defect e A b) T u) := by
  have hp := zero_lt_one.trans_le hL
  obtain ⟨C,_,hC⟩ := frozen_bound A hL ha hi
  obtain ⟨D,hD,hD'⟩ := frozen_gradient_bound A hL ha hi
  obtain ⟨R,hR,hR'⟩ := defect_majorized e A b hL ha hi hl hb
  have m₁ := gaussianEnvelope (D:=C) (E:=E) hp
  obtain ⟨_,_,m₂⟩ := majorantEnvelope (E:=E) hp hD
  obtain ⟨_,_,m₃⟩ := majorantEnvelope (E:=E) (mul_pos hp hp) hR
  have K₁ := volterra_decay (F:=F) (frozen A) _ (m₁.2 hT).1 m₁.1
    (fun hs x z => by simpa only [sub_sub_cancel] using hC hs x (x-z)) hε
  have K₂ := volterraB_decay (ContinuousLinearMap.smulRightL ℝ E F)
    (fun v w => (ContinuousLinearMap.norm_smulRight_apply v w).le) (frozenGradient A)
    _ (m₂.2 hT).1 m₂.1 (fun hs x z => by
      simpa only [sub_sub_cancel,frozenGradient] using hD' hs x (x-z)) hε
  have K₃ := volterra_decay (F:=F) (defect e A b) _ (m₃.2 hT).1 m₃.1
    (fun hs x z => by simpa only [sub_sub_cancel] using hR' hs x (x-z)) hε
  filter_upwards [K₁,K₂,K₃] with a ha₁ ha₂ ha₃
  intro u M hM hu
  exact ⟨ha₁ u hM hu,ha₂ u hM hu,ha₃ u hM hu⟩

end ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parametrix
end
