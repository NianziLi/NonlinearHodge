import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatTranslatedKernels

noncomputable section
open Filter Set MeasureTheory
open scoped Topology ContDiff BoundedContinuousFunction
namespace ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parametrix

set_option maxHeartbeats 2400000
set_option maxSynthPendingDepth 6
set_option synthInstance.maxHeartbeats 250000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {ι : Type*} [Fintype ι]
    {F G J : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup J] [NormedSpace ℝ J]

/-- A smooth factor in the sup norm gives a smooth family in the
operator norm. The envelope can have an integrable singularity at zero. -/
theorem smoothOperator_of_factors (B : G →L[ℝ] F →L[ℝ] J)
    (hB : ∀ a b, ‖B a b‖ ≤ ‖a‖ * ‖b‖) (H : ℝ → E → ℝ) (Ph : ℝ → ℝ)
    (hH : Envelope H Ph)
    (hc : ∀ {s : ℝ}, 0 < s → ∀ z, ContinuousAt (fun p : ℝ × E => H p.1 p.2) (s,z))
    (hn : ∀ {s : ℝ}, 0 < s → ∀ z, 0 ≤ H s z)
    (R : ℝ → E → E → G) (hR : TranslatedKernel H R) {T : ℝ} (hT : 0 < T) :
    ∃ U : E → ((ℝ × E) →ᵇ F) →L[ℝ] ((ℝ × E) →ᵇ J), ContDiff ℝ ∞ U ∧
      ∀ a u p, U a u p = volterraB B (fun s x y => R s (x+a) (y+a)) T u p := by
  obtain ⟨V,hV,_⟩ := weightedOperator B hB H Ph hH hc hn hT
  obtain ⟨Y,hY,he⟩ := hR
  refine ⟨V ∘ Y,V.contDiff.comp hY,?_⟩
  intro a u p
  rw [Function.comp_apply,hV]
  unfold volterraB
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  have hw (x y : E) : weightedKernel H (Y a) s x y = R s (x+a) (y+a) := by
    rw [he a s hs.1,weightedKernel,dite_eq_left hs.1]
  simp_rw [hw]

omit [MeasurableSpace E] [BorelSpace E] in
private theorem body_continuous {D : ℝ} (hD : 0 < D) {s : ℝ} (hs : 0 < s) (z : E) :
    ContinuousAt (fun p : ℝ × E => gaussianBody D p.1 p.2) (s,z) := by
  have h := (kernel_smooth (show 0 < D^2*s by positivity) z).continuousAt.comp
    (f := fun p : ℝ × E => (p.2,D^2*p.1))
    ((continuous_snd.prodMk (continuous_const.mul continuous_fst)).continuousAt (x:=(s,z)))
  exact h

omit [MeasurableSpace E] [BorelSpace E] in
private theorem edge_continuous {D : ℝ} (hD : 0 < D) {s : ℝ} (hs : 0 < s) (z : E) :
    ContinuousAt (fun p : ℝ × E => gaussianEdge D p.1 p.2) (s,z) :=
  (body_continuous hD hs z).div continuousAt_fst.sqrt (Real.sqrt_pos.mpr hs).ne'

theorem gaussianEdge_envelope {D : ℝ} (hD : 0 < D) :
    Envelope (E:=E) (gaussianEdge D) (fun T => 2 * Real.sqrt T) := by
  have h₁ (t : ℝ) (z : E) : |gaussianEdge D t z| = gaussianEdge D t z :=
    abs_of_nonneg (div_nonneg (kernel_nonneg _ _) (Real.sqrt_nonneg _))
  constructor
  · intro s hs
    exact (kernel_integrable (show 0 < D^2*s by positivity)).div_const _
  intro T hT
  have hb (s : ℝ) (hs : 0 < s) :
      (∫ z : E, |gaussianEdge D s z|) ≤ 1 / Real.sqrt s := by
    simp_rw [h₁]
    unfold gaussianEdge
    rw [integral_div,kernel_mass (show 0 < D^2*s by positivity)]
  have h := integrate_time_bound (gaussianEdge D) (fun _ hs => edge_continuous hD hs)
    zero_le_one hb hT
  simpa only [h₁,mul_one] using h

/-- Smooth dependence on simultaneous spatial translation of the frozen
potential, its gradient, and the actual residual operator. -/
theorem heatTranslationOperator (e : OrthonormalBasis ι ℝ E)
    (A : E → E ≃L[ℝ] E) (b : E → E) {L : ℝ} (hL : 1 ≤ L)
    (ha : ∀ x, ‖(A x).toContinuousLinearMap‖ ≤ L)
    (hA : ContDiff ℝ ∞ (fun x => (A x).toContinuousLinearMap))
    (hP : ContDiff ℝ ∞ (fun x => (A x).symm.toContinuousLinearMap))
    (hJ : ContDiff ℝ ∞ (weight A))
    (heA : ∃ c : E ≃L[ℝ] E, ∃ T : ℝ, ∀ x, T ≤ ‖x‖ → A x = c)
    (hb : ContDiff ℝ ∞ b) (heb : ∃ c : E, ∃ T : ℝ, ∀ x, T ≤ ‖x‖ → b x = c)
    {T : ℝ} (hT : 0 < T) :
    (∃ P : E → ((ℝ × E) →ᵇ F) →L[ℝ] ((ℝ × E) →ᵇ F), ContDiff ℝ ∞ P ∧
      ∀ a u p, P a u p = volterra (fun s x y => frozen A s (x+a) (y+a)) T u p) ∧
    (∃ D : E → ((ℝ × E) →ᵇ F) →L[ℝ] ((ℝ × E) →ᵇ (E →L[ℝ] F)), ContDiff ℝ ∞ D ∧
      ∀ a u p, D a u p = volterraB (ContinuousLinearMap.smulRightL ℝ E F)
        (fun s x y => frozenGradient A s (x+a) (y+a)) T u p) ∧
    (∃ R : E → ((ℝ × E) →ᵇ F) →L[ℝ] ((ℝ × E) →ᵇ F), ContDiff ℝ ∞ R ∧
      ∀ a u p, R a u p = volterra (fun s x y => defect e A b s (x+a) (y+a)) T u p) := by
  obtain ⟨h₁,h₂,h₃⟩ := translatedKernels e A b hL ha hA hP hJ heA hb heb
  have hL' : 0 < L := zero_lt_one.trans_le hL
  have hD : 0 < 2*L := by positivity
  have hbody : Envelope (E:=E) (gaussianBody (2*L)) (fun t => t) := by
    unfold gaussianBody
    simpa only [one_mul] using gaussianEnvelope (E:=E) (D:=1) hD
  have hedge := gaussianEdge_envelope (E:=E) hD
  have hn {s : ℝ} (_ : 0 < s) (z : E) : 0 ≤ gaussianEdge (2*L) s z :=
    div_nonneg (kernel_nonneg _ _) (Real.sqrt_nonneg _)
  let B : ℝ →L[ℝ] F →L[ℝ] F := ContinuousLinearMap.lsmul ℝ ℝ
  have hB : ∀ a b, ‖B a b‖ ≤ ‖a‖ * ‖b‖ := fun a b => (norm_smul a b).le
  refine ⟨smoothOperator_of_factors B hB _ _ hbody (body_continuous hD)
    (fun _ z => kernel_nonneg _ z) _ h₁ hT,?_,
    smoothOperator_of_factors B hB _ _ hedge (edge_continuous hD) hn _ h₃ hT⟩
  exact smoothOperator_of_factors (ContinuousLinearMap.smulRightL ℝ E F)
    (fun a b => (ContinuousLinearMap.norm_smulRight_apply a b).le) _ _ hedge
    (edge_continuous hD) hn _ h₂ hT

end ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parametrix
end
