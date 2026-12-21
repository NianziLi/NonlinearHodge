import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatCorrectionEquation
import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatFrozenPotential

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
theorem potentialBound (A : E → E ≃L[ℝ] E) {L : ℝ} (hL : 1 ≤ L)
    (ha : ∀ x, ‖(A x).toContinuousLinearMap‖ ≤ L)
    (hi : ∀ x, ‖(A x).symm.toContinuousLinearMap‖ ≤ L)
    (hac : Continuous (fun x => (A x).toContinuousLinearMap)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℝ, 0 < T → ∀ u : (ℝ × E) →ᵇ F,
      Continuous (volterra (frozen A) T u) ∧
      ∀ p, ‖volterra (frozen A) T u p‖ ≤ C * T * ‖u‖ := by
  obtain ⟨C,hC,hK⟩ := frozen_bound A hL ha hi
  have h := gaussianEnvelope (D:=C) (E:=E) (zero_lt_one.trans_le hL)
  refine ⟨C,hC,?_⟩
  intro T hT u
  have hb {s : ℝ} (hs : 0 < s) (x z : E) :
      |frozen A s x (x-z)| ≤ C * kernel (L^2*s) z := by
    simpa only [sub_sub_cancel] using hK hs x (x-z)
  have hv := volterra_bound (frozen A) T _ (frozen_continuous A hac)
    (h.2 hT).1 h.1 hb u.continuous u.norm_coe_le_norm
  exact ⟨hv.1,fun p => (hv.2 p).trans
    (mul_le_mul_of_nonneg_right (h.2 hT).2 (norm_nonneg u))⟩

omit [FiniteDimensional ℝ F] in
theorem potentialGradientBound (A : E → E ≃L[ℝ] E) {L : ℝ} (hL : 1 ≤ L)
    (ha : ∀ x, ‖(A x).toContinuousLinearMap‖ ≤ L)
    (hi : ∀ x, ‖(A x).symm.toContinuousLinearMap‖ ≤ L)
    (hac : Continuous (fun x => (A x).toContinuousLinearMap)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℝ, 0 < T → ∀ u : (ℝ × E) →ᵇ F,
      let w := volterra (frozen A) T u
      let dw := fun p : ℝ × E => fderiv ℝ (fun x => w (p.1,x)) p.2
      Continuous dw ∧ ∀ p, HasFDerivAt (fun x => w (p.1,x)) (dw p) p.2 ∧
        ‖dw p‖ ≤ C * Real.sqrt T * ‖u‖ := by
  obtain ⟨D,hD,hK⟩ := frozen_gradient_bound A hL ha hi
  obtain ⟨C,hC,h⟩ := majorantEnvelope (E:=E) (zero_lt_one.trans_le hL) hD
  refine ⟨C,hC,?_⟩
  intro T hT u
  have hb {s : ℝ} (hs : 0 < s) (x z : E) :
      ‖frozenGradient A s x (x-z)‖ ≤ D * majorant L s z := by
    simpa only [sub_sub_cancel,frozenGradient] using hK hs x (x-z)
  let B := ContinuousLinearMap.smulRightL ℝ E F
  have hB : ∀ a b, ‖B a b‖ ≤ ‖a‖ * ‖b‖ :=
    fun a b => (ContinuousLinearMap.norm_smulRight_apply a b).le
  have hv := volterraB_bound B hB (frozenGradient A) T _ (frozen_gradient_continuous A hac)
    (h.2 hT).1 h.1 hb u.continuous u.norm_coe_le_norm
  let w := volterra (frozen A) T u
  have hd (p : ℝ × E) : HasFDerivAt (fun x => w (p.1,x))
      (volterraB B (frozenGradient A) T u p) p.2 :=
    frozen_potential_deriv A hL ha hi hac hT u.continuous u.norm_coe_le_norm p.1 p.2
  have he : (fun p : ℝ × E => fderiv ℝ (fun x => w (p.1,x)) p.2) =
      volterraB B (frozenGradient A) T u := funext fun p => (hd p).fderiv
  change Continuous (fun p : ℝ × E => fderiv ℝ (fun x => w (p.1,x)) p.2) ∧ _
  refine ⟨he.symm ▸ hv.1,?_⟩
  intro p
  change HasFDerivAt (fun x => w (p.1,x))
    (fderiv ℝ (fun x => w (p.1,x)) p.2) p.2 ∧
    ‖fderiv ℝ (fun x => w (p.1,x)) p.2‖ ≤ _
  rw [(hd p).fderiv]
  exact ⟨hd p,(hv.2 p).trans (mul_le_mul_of_nonneg_right (h.2 hT).2 (norm_nonneg u))⟩

/-- A genuine correction for the variable-coefficient residual. The
constants are independent of the time horizon and of the source.
The potential is continuous with continuous spatial derivative, even
at the zero initial time. -/
theorem parametrixCorrection (e : OrthonormalBasis ι ℝ E)
    (A : E → E ≃L[ℝ] E) (b : E → E) {L : ℝ} (hL : 1 ≤ L)
    (ha : ∀ x, ‖(A x).toContinuousLinearMap‖ ≤ L)
    (hi : ∀ x, ‖(A x).symm.toContinuousLinearMap‖ ≤ L)
    (hl : ∀ x y, ‖(A x).toContinuousLinearMap - (A y).toContinuousLinearMap‖ ≤ L * ‖x-y‖)
    (hb : ∀ x, ‖b x‖ ≤ L) (hc : Continuous b) :
    ∃ T₀ C D : ℝ, 0 < T₀ ∧ 0 ≤ C ∧ 0 ≤ D ∧
      ∀ T : ℝ, 0 < T → T ≤ T₀ → ∀ g : (ℝ × E) →ᵇ F,
        ∃ u : (ℝ × E) →ᵇ F,
          (∀ p, u p + volterra (defect e A b) T u p = g p) ∧
          ‖u‖ ≤ 2 * ‖g‖ ∧
          (∀ v : (ℝ × E) →ᵇ F, (∀ p, v p + volterra (defect e A b) T v p = g p) → v = u) ∧
          (∀ t : ℝ, t ≤ T → ∀ x : E, u (t,x) +
            (∫ s in Ioo 0 t, ∫ y, defect e A b s x y • u (t-s,y)) = g (t,x)) ∧
          let w := volterra (frozen A) T u
          let dw := fun p : ℝ × E => fderiv ℝ (fun x => w (p.1,x)) p.2
          Continuous w ∧ Continuous dw ∧
          (∀ t : ℝ, t ≤ T → ∀ x : E,
            w (t,x) = ∫ s in Ioo 0 t, ∫ y, frozen A s x y • u (t-s,y)) ∧
          ∀ p : ℝ × E, (p.1 ≤ 0 → w p = 0) ∧
            HasFDerivAt (fun x => w (p.1,x)) (dw p) p.2 ∧
            ‖w p‖ ≤ C * T * ‖g‖ ∧ ‖dw p‖ ≤ D * Real.sqrt T * ‖g‖ := by
  have hA : LipschitzWith ⟨L,zero_le_one.trans hL⟩ (fun x => (A x).toContinuousLinearMap) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [dist_eq_norm,dist_eq_norm]
    exact hl x y
  obtain ⟨T₀,hT₀,hU⟩ := correctionEquation (F:=F) e A b hL ha hi hl hb hc
  obtain ⟨C,hC,hW⟩ := potentialBound (F:=F) A hL ha hi hA.continuous
  obtain ⟨D,hD,hG⟩ := potentialGradientBound (F:=F) A hL ha hi hA.continuous
  refine ⟨T₀,2*C,2*D,hT₀,by positivity,by positivity,?_⟩
  intro T hT hT' g
  obtain ⟨u,hu,hub,huu⟩ := hU T hT hT' g
  obtain ⟨hw,hwb⟩ := hW T hT u
  obtain ⟨hd,hdb⟩ := hG T hT u
  refine ⟨u,hu,hub,huu,?_,hw,hd,fun _ ht x => volterra_eq (frozen A) T u ht x,?_⟩
  · intro t ht x
    rw [← volterra_eq (defect e A b) T u ht x]
    exact hu (t,x)
  · intro p
    refine ⟨volterra_zero (frozen A) T,(hdb p).1,(hwb p).trans ?_,(hdb p).2.trans ?_⟩
    · exact (mul_le_mul_of_nonneg_left hub (by positivity : 0 ≤ C*T)).trans (le_of_eq (by ring))
    · exact (mul_le_mul_of_nonneg_left hub (by positivity : 0 ≤ D*Real.sqrt T)).trans
        (le_of_eq (by ring))

end ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parametrix
end
