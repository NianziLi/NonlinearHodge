import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatFrozenSource
import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatPotentialSpace
import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatVolterraTime

noncomputable section
open MeasureTheory Filter Set
open scoped ContDiff Topology NNReal
namespace ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parametrix

set_option maxHeartbeats 2400000
set_option maxSynthPendingDepth 6
set_option synthInstance.maxHeartbeats 250000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {ι : Type*} [Fintype ι]


/-- Differentiate the potential in positive time. The boundary term is
the actual source. No time derivative of the source enters. -/
theorem potential_time_integral (e : OrthonormalBasis ι ℝ E)
    (A : E → E ≃L[ℝ] E) (b : E → E) {L : ℝ} (hL : 1 ≤ L)
    (ha : ∀ x, ‖(A x).toContinuousLinearMap‖ ≤ L)
    (hi : ∀ x, FirstBound (fun y => (A y).symm.toContinuousLinearMap) x L)
    (hw : ∀ x, FirstBound (weight A) x L)
    (hl : ∀ x y, ‖(A x).toContinuousLinearMap - (A y).toContinuousLinearMap‖ ≤ L * ‖x-y‖)
    (hb : ∀ x, ‖b x‖ ≤ L) (hc : Continuous b)
    {u : ℝ × E → F} (hu : Continuous u)
    (hU : ∀ r x, FirstBound (fun y => u (r,y)) x L) {t : ℝ} (ht : 0 < t) (x : E) :
    IntegrableOn (fun s => deriv (fun a => lagValue A a (fun y => u (t-s,y)) x) s) (Ioo 0 t) ∧
    HasDerivAt (fun r => frozenPotential A u r x)
      (u (t,x) + ∫ s in Ioo 0 t, deriv (fun a => lagValue A a (fun y => u (t-s,y)) x) s) t := by
  have hA : LipschitzWith ⟨L,zero_le_one.trans hL⟩ (fun x => (A x).toContinuousLinearMap) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [dist_eq_norm,dist_eq_norm]
    exact hl x y
  have hi' (y : E) := (hi y).val
  have hM (p : ℝ × E) : ‖u p‖ ≤ L := (hU p.1 p.2).val
  let K := extendedLag A u x
  let D := fun s r => deriv (fun a => lagValue A a (fun y => u (r,y)) x) s
  have hK : ContinuousOn (fun p : ℝ × ℝ => K p.1 p.2) (Ici 0 ×ˢ univ) :=
    (extendedLag_continuous A hL ha hi' hA.continuous hu hM x).continuousOn
  have hD (s : ℝ) (hs : 0 < s) (r : ℝ) :
      ContinuousAt (fun p : ℝ × ℝ => D p.1 p.2) (s,r) :=
    lag_time_continuous A hL ha hi' hA.continuous hu hM x hs r
  have hd (s : ℝ) (hs : 0 < s) (r : ℝ) : HasDerivAt (fun a => K a r) (D s r) s := by
    let g := fun y : E => u (r,y)
    have hg : Continuous g := hu.comp (continuous_const.prodMk continuous_id)
    have h := (lagEquation e A b hL ha hi' hA.continuous hs hg (fun _ => hM _) x)
    apply h.differentiableAt.hasDerivAt.congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hs] with a ha'
    exact extendedLag_eq A u x ha' r
  obtain ⟨C,hC,hC'⟩ := lagDerivativeBound (F:=F) e A b hL ha hi hw hl hb hc x
  let B := fun s => C / Real.sqrt s
  have hbound (s : ℝ) (hs : 0 < s) (r : ℝ) : ‖D s r‖ ≤ B s :=
    hC' hs _ (hU r)
  have hI := sqrt_time_integrable hC
  refine ⟨volterra_source_integrable D hD B hI hbound t ht,?_⟩
  have H := volterra_time_derivative K D hK hD hd B hI hbound t ht
  have h₀ : K 0 t = u (t,x) := extendedLag_zero A u x t
  rw [h₀] at H
  apply H.congr_of_eventuallyEq
  refine Eventually.of_forall fun r => ?_
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  exact (extendedLag_eq A u x hs.1 (r-s)).symm

/-- The frozen potential vanishes initially and solves the variable
coefficient equation with the explicitly integrated residual. -/
theorem frozenPotentialEquation (e : OrthonormalBasis ι ℝ E)
    (A : E → E ≃L[ℝ] E) (b : E → E) {L : ℝ} (hL : 1 ≤ L)
    (ha : ∀ x, ‖(A x).toContinuousLinearMap‖ ≤ L)
    (hi : ∀ x, FirstBound (fun y => (A y).symm.toContinuousLinearMap) x L)
    (hw : ∀ x, FirstBound (weight A) x L)
    (hl : ∀ x y, ‖(A x).toContinuousLinearMap - (A y).toContinuousLinearMap‖ ≤ L * ‖x-y‖)
    (hb : ∀ x, ‖b x‖ ≤ L) (hc : Continuous b)
    {u : ℝ × E → F} (hu : Continuous u)
    (hU : ∀ r x, FirstBound (fun y => u (r,y)) x L) :
    let w := frozenPotential A u
    (∀ x, w 0 x = 0) ∧ ∀ {t : ℝ}, 0 < t → ∀ x,
      DifferentiableAt ℝ (w t) x ∧ DifferentiableAt ℝ (fderiv ℝ (w t)) x ∧
      HasDerivAt (fun s => w s x)
        ((∑ i, fderiv ℝ (fderiv ℝ (w t)) x (A x (e i)) (A x (e i))) +
          fderiv ℝ (w t) x (b x) + u (t,x) +
          ∫ s in Ioo 0 t, ∫ y, defect e A b s x y • u (t-s,y)) t := by
  have hA : LipschitzWith ⟨L,zero_le_one.trans hL⟩ (fun x => (A x).toContinuousLinearMap) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [dist_eq_norm,dist_eq_norm]
    exact hl x y
  have hi' (y : E) := (hi y).val
  have hM (p : ℝ × E) : ‖u p‖ ≤ L := (hU p.1 p.2).val
  refine ⟨fun x => by simp [frozenPotential],?_⟩
  intro t ht x
  let g := fun s y => u (t-s,y)
  let P := fun s => fderiv ℝ (lagValue A s (g s)) x
  let Q := fun s => fderiv ℝ (fderiv ℝ (lagValue A s (g s))) x
  let D := fun s => deriv (fun a => lagValue A a (g s) x) s
  let S := symbolTrace (F:=F) (fun i => A x (e i))
  let B := ContinuousLinearMap.apply ℝ F (b x)
  let W := frozenPotential A u
  have hp : IntegrableOn P (Ioo 0 t) ∧ HasFDerivAt (W t) (∫ s in Ioo 0 t, P s) x :=
    potential_gradient_integral A hL ha hi' hA.continuous hu hM ht x
  have hq : IntegrableOn Q (Ioo 0 t) ∧ HasFDerivAt (fderiv ℝ (W t)) (∫ s in Ioo 0 t, Q s) x :=
    potential_second_integral A hL ha hi hw hA.continuous hu hU ht x
  have hd : IntegrableOn D (Ioo 0 t) ∧
      HasDerivAt (fun s => W s x) (u (t,x) + ∫ s in Ioo 0 t, D s) t :=
    potential_time_integral e A b hL ha hi hw hl hb hc hu hU ht x
  refine ⟨hp.2.differentiableAt,hq.2.differentiableAt,?_⟩
  have hE : (∫ s in Ioo 0 t, ∫ y, defect e A b s x y • u (t-s,y)) =
      (∫ s in Ioo 0 t, D s) - S (∫ s in Ioo 0 t, Q s) - B (∫ s in Ioo 0 t, P s) := by
    have h₁ : IntegrableOn (fun s => D s - S (Q s)) (Ioo 0 t) :=
      hd.1.integrable.sub (S.integrable_comp hq.1.integrable)
    rw [← S.integral_comp_comm hq.1.integrable,← B.integral_comp_comm hp.1.integrable,
      ← integral_sub hd.1.integrable (S.integrable_comp hq.1.integrable),
      ← integral_sub h₁.integrable (B.integrable_comp hp.1.integrable)]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hg : Continuous (g s) := hu.comp (continuous_const.prodMk continuous_id)
    have h : D s = S (Q s) + B (P s) + ∫ y, defect e A b s x y • u (t-s,y) :=
      (lagEquation e A b hL ha hi' hA.continuous hs.1 hg (fun _ => hM _) x).deriv
    rw [h]
    abel
  have h₀ := hd.2
  have he : (∑ i, fderiv ℝ (fderiv ℝ (W t)) x (A x (e i)) (A x (e i))) =
      S (∫ s in Ioo 0 t, Q s) := by
    rw [hq.2.fderiv]
    exact (symbolTrace_apply _ _).symm
  change HasDerivAt (fun s => W s x)
    ((∑ i, fderiv ℝ (fderiv ℝ (W t)) x (A x (e i)) (A x (e i))) +
      fderiv ℝ (W t) x (b x) + u (t,x) +
      ∫ s in Ioo 0 t, ∫ y, defect e A b s x y • u (t-s,y)) t
  have he' : fderiv ℝ (W t) x (b x) = B (∫ s in Ioo 0 t, P s) := by
    rw [hp.2.fderiv]
    rfl
  rw [he,he',hE]
  convert h₀ using 1
  abel


/-- If the prescribed forcing is the right-hand side of the Volterra
equation, the residual cancels in the heat equation. -/
theorem correctedPotentialEquation (e : OrthonormalBasis ι ℝ E)
    (A : E → E ≃L[ℝ] E) (b : E → E) {L : ℝ} (hL : 1 ≤ L)
    (ha : ∀ x, ‖(A x).toContinuousLinearMap‖ ≤ L)
    (hi : ∀ x, FirstBound (fun y => (A y).symm.toContinuousLinearMap) x L)
    (hw : ∀ x, FirstBound (weight A) x L)
    (hl : ∀ x y, ‖(A x).toContinuousLinearMap - (A y).toContinuousLinearMap‖ ≤ L * ‖x-y‖)
    (hb : ∀ x, ‖b x‖ ≤ L) (hc : Continuous b)
    {u : ℝ × E → F} (hu : Continuous u)
    (hU : ∀ r x, FirstBound (fun y => u (r,y)) x L) {T : ℝ} {g : ℝ × E → F}
    (h : ∀ p, u p + volterra (defect e A b) T u p = g p) :
    let w := frozenPotential A u
    (∀ x, w 0 x = 0) ∧ ∀ {t : ℝ}, 0 < t → t ≤ T → ∀ x,
      DifferentiableAt ℝ (w t) x ∧ DifferentiableAt ℝ (fderiv ℝ (w t)) x ∧
      HasDerivAt (fun s => w s x)
        ((∑ i, fderiv ℝ (fderiv ℝ (w t)) x (A x (e i)) (A x (e i))) +
          fderiv ℝ (w t) x (b x) + g (t,x)) t := by
  have h₀ := frozenPotentialEquation e A b hL ha hi hw hl hb hc hu hU
  refine ⟨h₀.1,?_⟩
  intro t ht hT x
  obtain ⟨h₁,h₂,h₃⟩ := h₀.2 ht x
  refine ⟨h₁,h₂,?_⟩
  rw [← h (t,x),volterra_eq _ _ _ hT,← add_assoc]
  exact h₃

end ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parametrix
end
