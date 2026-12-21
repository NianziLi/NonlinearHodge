import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatVolterraIntegral
import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatVolterraEnvelope
import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatVolterraContraction

open scoped BoundedContinuousFunction
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ContDiff NNReal
namespace ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parametrix

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {ι : Type*} [Fintype ι]


omit [FiniteDimensional ℝ F] in
/-- On the time interval of interest the truncated operator is precisely
the causal integral, in the original spatial variable. -/
theorem volterra_eq (R : ℝ → E → E → ℝ) (T : ℝ) (u : ℝ × E → F) {t : ℝ}
    (ht : t ≤ T) (x : E) :
    volterra R T u (t,x) =
      ∫ s in Ioo 0 t, ∫ y : E, R s x y • u (t-s,y) := by
  let I := fun s => ∫ y : E, R s x y • u (t-s,y)
  have h (s : ℝ) :
      (if s < t then ∫ z : E, R s x (x-z) • u (t-s,x-z) else 0) =
        (Iio t).indicator I s := by
    rw [integral_sub_left_eq_self (fun y => R s x y • u (t-s,y)) volume x]
    simp [Set.indicator,I]
  have he : Ioo 0 T ∩ Iio t = Ioo 0 t := by
    ext s
    exact ⟨fun hs => ⟨hs.1.1,hs.2⟩,fun hs => ⟨⟨hs.1,lt_of_lt_of_le hs.2 ht⟩,hs.2⟩⟩
  unfold volterra
  simp_rw [h]
  rw [setIntegral_indicator measurableSet_Iio,he]

theorem correctionEquation (e : OrthonormalBasis ι ℝ E)
    (A : E → E ≃L[ℝ] E) (b : E → E) {L : ℝ} (hL : 1 ≤ L)
    (ha : ∀ x, ‖(A x).toContinuousLinearMap‖ ≤ L)
    (hi : ∀ x, ‖(A x).symm.toContinuousLinearMap‖ ≤ L)
    (hl : ∀ x y, ‖(A x).toContinuousLinearMap - (A y).toContinuousLinearMap‖ ≤ L * ‖x-y‖)
    (hb : ∀ x, ‖b x‖ ≤ L) (hc : Continuous b) :
    ∃ T₀ : ℝ, 0 < T₀ ∧ ∀ T : ℝ, 0 < T → T ≤ T₀ →
      ∀ g : (ℝ × E) →ᵇ F, ∃ u : (ℝ × E) →ᵇ F,
        (∀ p, u p + volterra (defect e A b) T u p = g p) ∧
        ‖u‖ ≤ 2 * ‖g‖ ∧
        ∀ v : (ℝ × E) →ᵇ F, (∀ p, v p + volterra (defect e A b) T v p = g p) → v = u := by
  have hA : LipschitzWith ⟨L,zero_le_one.trans hL⟩ (fun x => (A x).toContinuousLinearMap) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [dist_eq_norm,dist_eq_norm]
    exact hl x y
  obtain ⟨D,hD,hd⟩ := defect_majorized e A b hL ha hi hl hb
  have hL' : 0 < L := zero_lt_one.trans_le hL
  obtain ⟨C,hC,hH⟩ := majorantEnvelope (E:=E) (mul_pos hL' hL') hD
  obtain ⟨T₀,hT₀,hs⟩ := existsShortTime hC
  refine ⟨T₀,hT₀,?_⟩
  intro T hT hT' g
  let R := defect e A b
  let H := fun s z => D * majorant (L*L) s (z : E)
  have hdom {s : ℝ} (hs : 0 < s) (x z : E) : |R s x (x-z)| ≤ H s z := by
    simpa only [sub_sub_cancel] using hd hs x (x-z)
  have hI := (hH.2 hT).1
  have hbnd := (hH.2 hT).2.trans (hs T hT')
  refine boundedCorrection (volterra R T) ?_ ?_ g
  · intro u
    have h := volterra_bound R T H (defect_continuous e A b hA.continuous hc)
      hI hH.1 hdom u.continuous u.norm_coe_le_norm
    refine ⟨h.1,fun p => (h.2 p).trans ?_⟩
    exact (mul_le_mul_of_nonneg_right hbnd (norm_nonneg u)).trans
      (le_of_eq (by ring))
  · intro u v
    exact volterra_sub R T H (defect_continuous e A b hA.continuous hc)
      hI hH.1 hdom u.continuous v.continuous u.norm_coe_le_norm v.norm_coe_le_norm

end ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parametrix
end
