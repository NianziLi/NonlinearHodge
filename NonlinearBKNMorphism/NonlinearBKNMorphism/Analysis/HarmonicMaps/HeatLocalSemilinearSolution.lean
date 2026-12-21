import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatSmoothNonlinearVolterra
import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatPotentialRegularity

open scoped BoundedContinuousFunction
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parametrix

set_option maxHeartbeats 2400000
set_option maxSynthPendingDepth 6
set_option synthInstance.maxHeartbeats 250000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {ι : Type*} [Fintype ι]
    {F V : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]


/-- Short-time solution of the semilinear equation with zero initial
value and a smooth first-jet nonlinearity. The right hand side contains
only the specified coefficients, the solution, and its spatial derivatives. -/
theorem localSemilinearHeat (e : OrthonormalBasis ι ℝ E)
    (A : E → E ≃L[ℝ] E) (b : E → E) {L : ℝ} (hL : 1 ≤ L)
    (ha : ∀ x, ‖(A x).toContinuousLinearMap‖ ≤ L)
    (hi : ∀ x, FirstBound (fun y => (A y).symm.toContinuousLinearMap) x L)
    (hw : ∀ x, FirstBound (weight A) x L)
    (hl : ∀ x y, ‖(A x).toContinuousLinearMap - (A y).toContinuousLinearMap‖ ≤ L * ‖x-y‖)
    (hb : ∀ x, ‖b x‖ ≤ L)
    (hA : ContDiff ℝ ∞ (fun x => (A x).toContinuousLinearMap))
    (hInv : ContDiff ℝ ∞ (fun x => (A x).symm.toContinuousLinearMap))
    (hJ : ContDiff ℝ ∞ (weight A))
    (heA : ∃ c : E ≃L[ℝ] E, ∃ T : ℝ, ∀ x, T ≤ ‖x‖ → A x = c)
    (hsb : ContDiff ℝ ∞ b) (heb : ∃ c : E, ∃ T : ℝ, ∀ x, T ≤ ‖x‖ → b x = c)
    (c : E → V) (hc : ContDiff ℝ ∞ c)
    (hec : ∃ d : V, ∃ T : ℝ, ∀ x, T ≤ ‖x‖ → c x = d)
    (N : V × F × (E →L[ℝ] F) → F) (hN : ContDiff ℝ ∞ N) :
    ∃ T₀ C : ℝ, 0 < T₀ ∧ 0 ≤ C ∧ ∀ T, 0 < T → T ≤ T₀ →
      ∃ w : ℝ × E → F, Continuous w ∧
        SmoothBoundedFamily (fun a : E => fun p : ℝ × E => w (p.1,p.2+a)) ∧
        (∀ t, ContDiff ℝ ∞ (fun x => w (t,x))) ∧
        (∀ p : ℝ × E, (p.1 ≤ 0 → w p = 0) ∧ ‖w p‖ ≤ C*T ∧
          ‖fderiv ℝ (fun y => w (p.1,y)) p.2‖ ≤ C*Real.sqrt T) ∧
        ∀ t : ℝ, 0 < t → t < T → ∀ x : E,
          HasDerivAt (fun s => w (s,x))
            ((∑ i, fderiv ℝ (fderiv ℝ (fun y => w (t,y))) x (A x (e i)) (A x (e i))) +
              fderiv ℝ (fun y => w (t,y)) x (b x) +
              N (c x,w (t,x),fderiv ℝ (fun y => w (t,y)) x)) t := by
  have hi' := fun x => (hi x).val
  obtain ⟨T₀,M,h₀,hM,h⟩ := smoothNonlinearVolterra e A b hL ha hi' hl hb
    hA hInv hJ heA hsb heb c hc hec N hN
  obtain ⟨C,hC,hP⟩ := potentialBound (F := F) A hL ha hi' hA.continuous
  obtain ⟨D,hD,hG⟩ := potentialGradientBound (F := F) A hL ha hi' hA.continuous
  refine ⟨T₀,(C+D)*M,h₀,by positivity,?_⟩
  intro T hT hT'
  obtain ⟨u,hu,he,_,hsu,hsw,_⟩ := h T hT hT'
  let w := volterra (frozen A) T u
  have hs := spatialSmooth (u := w) hsw
  refine ⟨w,hs.1,hsw,hs.2,?_,?_⟩
  · intro p
    refine ⟨volterra_zero (frozen A) T,((hP T hT u).2 p).trans ?_,
      (((hG T hT u).2 p).2).trans ?_⟩
    · have h₁ := mul_le_mul (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hD : C ≤ C+D)
        hT.le) hu.le (norm_nonneg _) (by positivity)
      exact h₁.trans (le_of_eq (by ring))
    · have h₂ := mul_le_mul (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC : D ≤ C+D)
        (Real.sqrt_nonneg T)) hu.le (norm_nonneg _) (by positivity)
      exact h₂.trans (le_of_eq (by ring))
  · intro t ht ht' x
    have hreg := potentialRegularity e A b hL ha hi hw hl hb hsb.continuous (u := u) hsu hT
    have hder := (hreg.2 ht ht' x).2.2
    have hsrc : u (t,x) + volterra (defect e A b) T u (t,x) =
        N (c x,w (t,x),fderiv ℝ (fun y => w (t,y)) x) := he (t,x)
    rw [add_assoc _ (u (t,x)),hsrc] at hder
    exact hder

end ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parametrix
end
