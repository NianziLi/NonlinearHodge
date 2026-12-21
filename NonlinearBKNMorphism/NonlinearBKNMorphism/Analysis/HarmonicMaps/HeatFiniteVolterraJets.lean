import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatJetData
import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatVolterraOperators

open scoped BoundedContinuousFunction
noncomputable section
open Set Metric Filter
open scoped Topology ContDiff
namespace ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parametrix

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {E F J ι : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Fintype ι]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype J]


/-- All three fields supplied by one chart to a coupled heat equation. -/
def frozenJet (e : OrthonormalBasis ι ℝ E) (A : E → E ≃L[ℝ] E)
    (b : E → E) (T : ℝ) (u : ℝ × E → F) (p : ℝ × E) : HeatJet E F :=
  let w := volterra (frozen A) T u
  (w p,fderiv ℝ (fun y => w (p.1,y)) p.2,volterra (defect e A b) T u p)

/-- The three jet components are continuous in space-time. Their
supremum norm differences on a finite atlas have a common short-time
bound. This includes the residual component, not only the potential. -/
theorem finiteVolterraJets (e : OrthonormalBasis ι ℝ E)
    (A : J → E → E ≃L[ℝ] E) (b : J → E → E) {L : J → ℝ} (hL : ∀ i, 1 ≤ L i)
    (ha : ∀ i x, ‖(A i x).toContinuousLinearMap‖ ≤ L i)
    (hi : ∀ i x, ‖(A i x).symm.toContinuousLinearMap‖ ≤ L i)
    (hl : ∀ i x y, ‖(A i x).toContinuousLinearMap - (A i y).toContinuousLinearMap‖ ≤ L i * ‖x-y‖)
    (hb : ∀ i x, ‖b i x‖ ≤ L i) (hc : ∀ i, Continuous (b i)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T, 0 < T → T ≤ 1 →
      ∃ W : (J → (ℝ × E) →ᵇ F) → (J → (ℝ × E) →ᵇ HeatJet E F),
        W 0 = 0 ∧ (∀ u v, ‖W u - W v‖ ≤ C * Real.sqrt T * ‖u-v‖) ∧
        (∀ u i p, W u i p = frozenJet e (A i) (b i) T (u i) p) ∧
        ∀ u i p, ‖(W u i p).1‖ ≤ C*T*‖u‖ ∧
          HasFDerivAt (fun x => (W u i (p.1,x)).1) (W u i p).2.1 p.2 := by
  choose c hn ho using fun i => frozenVolterraOperators (F := F) e (A i) (b i)
    (hL i) (ha i) (hi i) (hl i) (hb i) (hc i)
  obtain ⟨M,hM⟩ := Finite.bddAbove_range c
  let C := max 0 M
  have hC : 0 ≤ C := le_max_left _ _
  have hci (i : J) : c i ≤ C := (hM ⟨i,rfl⟩).trans (le_max_right _ _)
  refine ⟨C,hC,?_⟩
  intro T hT hT'
  choose P D R hP hD hR he using fun i => ho i T hT
  have ht : T ≤ Real.sqrt T := by
    have hr := Real.sqrt_nonneg T
    nlinarith [Real.sq_sqrt hT.le]
  let X := J → (ℝ × E) →ᵇ F
  let H (u : X) (i : J) (p : ℝ × E) : HeatJet E F :=
    (P i (u i) p,D i (u i) p,R i (u i) p)
  have h₁ (u : X) (i : J) (p : ℝ × E) : ‖(H u i p).1‖ ≤ C*T*‖u‖ :=
    ((P i (u i)).norm_coe_le_norm p).trans (((P i).le_opNorm _).trans
      (mul_le_mul ((hP i).trans (mul_le_mul_of_nonneg_right (hci i) hT.le))
        (norm_le_pi_norm u i) (norm_nonneg _) (by positivity)))
  have h₂ (u : X) (i : J) (p : ℝ × E) : ‖H u i p‖ ≤ C * Real.sqrt T * ‖u‖ := by
    apply (heatJet_norm_le _ _).mpr
    have hbi : c i * Real.sqrt T ≤ C * Real.sqrt T :=
      mul_le_mul_of_nonneg_right (hci i) (Real.sqrt_nonneg _)
    refine ⟨(h₁ u i p).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left ht hC) (norm_nonneg _)),?_,?_⟩
    · exact ((D i (u i)).norm_coe_le_norm p).trans ((hD i (u i)).trans
        (mul_le_mul hbi (norm_le_pi_norm u i) (norm_nonneg _) (by positivity)))
    · exact ((R i (u i)).norm_coe_le_norm p).trans (((R i).le_opNorm _).trans
        (mul_le_mul ((hR i).trans hbi) (norm_le_pi_norm u i) (norm_nonneg _) (by positivity)))
  have hcont (u : X) (i : J) : Continuous (H u i) :=
    (P i (u i)).continuous.prodMk ((D i (u i)).continuous.prodMk (R i (u i)).continuous)
  let W (u : X) (i : J) := BoundedContinuousFunction.ofNormedAddCommGroup _ (hcont u i) _
    (h₂ u i)
  refine ⟨W,?_,?_,?_,fun u i p => ⟨h₁ u i p,(he i (u i) p).2.1⟩⟩
  · funext i
    apply BoundedContinuousFunction.ext
    intro p
    change H 0 i p = 0
    simp [H,X]
  · intro u v
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i =>
      BoundedContinuousFunction.norm_le_of_nonempty.mpr fun p => ?_
    have hsub : H (u-v) i p = H u i p - H v i p := by
      simp only [H,Pi.sub_apply,map_sub,sub_apply]
      rfl
    change ‖H u i p - H v i p‖ ≤ _
    rw [← hsub]
    exact h₂ (u-v) i p
  · intro u i p
    have hd := (he i (u i) p).2.1
    have hpe (q : ℝ × E) := (he i (u i) q).1
    simp only [hpe] at hd
    change H u i p = _
    simp only [H,frozenJet,hpe,hd.fderiv,(he i (u i) p).2.2]

end ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parametrix
end
