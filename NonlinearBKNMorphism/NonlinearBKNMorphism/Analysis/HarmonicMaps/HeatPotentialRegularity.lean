import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatSpatialTranslation
import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatPotentialEquation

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

/-- For a smoothly translatable bounded source, the finite-horizon
potential solves the variable-coefficient heat equation with the explicit
Volterra correction at every positive interior time. -/
theorem potentialRegularity (e : OrthonormalBasis ι ℝ E)
    (A : E → E ≃L[ℝ] E) (b : E → E) {L : ℝ} (hL : 1 ≤ L)
    (ha : ∀ x, ‖(A x).toContinuousLinearMap‖ ≤ L)
    (hi : ∀ x, FirstBound (fun y => (A y).symm.toContinuousLinearMap) x L)
    (hw : ∀ x, FirstBound (weight A) x L)
    (hl : ∀ x y, ‖(A x).toContinuousLinearMap - (A y).toContinuousLinearMap‖ ≤ L * ‖x-y‖)
    (hb : ∀ x, ‖b x‖ ≤ L) (hc : Continuous b)
    {u : ℝ × E → F}
    (hs : SmoothBoundedFamily (fun a : E => fun p : ℝ × E => u (p.1,p.2+a)))
    {T : ℝ} (hT : 0 < T) :
    let w := volterra (frozen A) T u
    (∀ x, w (0,x) = 0) ∧ ∀ {t : ℝ}, 0 < t → t < T → ∀ x,
      DifferentiableAt ℝ (fun y => w (t,y)) x ∧
      DifferentiableAt ℝ (fderiv ℝ (fun y => w (t,y))) x ∧
      HasDerivAt (fun s => w (s,x))
        ((∑ i, fderiv ℝ (fderiv ℝ (fun y => w (t,y))) x (A x (e i)) (A x (e i))) +
          fderiv ℝ (fun y => w (t,y)) x (b x) + u (t,x) +
          volterra (defect e A b) T u (t,x)) t := by
  obtain ⟨C,hU⟩ := spatialFirstBound (u:=u) hs
  have hu := (spatialSmooth (u:=u) hs).1
  have hL' : L ≤ max L C := le_max_left L C
  have hC : C ≤ max L C := le_max_right L C
  have h := frozenPotentialEquation e A b (hL.trans hL')
    (fun x => (ha x).trans hL')
    (fun x => ⟨(hi x).diff,(hi x).val.trans hL',(hi x).der.trans hL'⟩)
    (fun x => ⟨(hw x).diff,(hw x).val.trans hL',(hw x).der.trans hL'⟩)
    (fun x y => (hl x y).trans (mul_le_mul_of_nonneg_right hL' (norm_nonneg _)))
    (fun x => (hb x).trans hL') hc hu
    (fun r x => ⟨(hU r x).diff,(hU r x).val.trans hC,(hU r x).der.trans hC⟩)
  refine ⟨fun x => (frozenPotential_volterra A u hT.le x).symm.trans (h.1 x),?_⟩
  intro t ht ht' x
  have eqt : frozenPotential A u t = (fun y => volterra (frozen A) T u (t,y)) :=
    funext (frozenPotential_volterra A u ht'.le)
  obtain ⟨h₁,h₂,h₃⟩ := h.2 ht x
  rw [eqt] at h₁ h₂ h₃
  rw [← volterra_eq (defect e A b) T u ht'.le x] at h₃
  refine ⟨h₁,h₂,h₃.congr_of_eventuallyEq ?_⟩
  filter_upwards [gt_mem_nhds ht'] with s hs'
  exact (frozenPotential_volterra A u hs'.le x).symm

end ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parametrix
end
