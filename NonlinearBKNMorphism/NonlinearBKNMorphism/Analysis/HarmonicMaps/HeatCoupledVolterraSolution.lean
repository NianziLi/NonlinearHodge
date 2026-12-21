import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatFiniteVolterraJets
import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatCoupledFieldCorrection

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
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [Fintype J]


section Norm

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

private theorem linear_control (G : X →L[ℝ] X) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x y, ‖G x - G y‖ ≤ K * ‖x-y‖ :=
  ⟨‖G‖,norm_nonneg _,fun x y => by rw [← map_sub]; exact G.le_opNorm _⟩

end Norm

/-- The local source equations including coupling across all the coordinate
patches. Transition functions are evaluated in their own coordinates. -/
def CoupledSourceEquation (e : OrthonormalBasis ι ℝ E)
    (A : J → E → E ≃L[ℝ] E) (b : J → E → E)
    (B : J → J → E → HeatJet E F →L[ℝ] HeatJet E F) (φ : J → J → E → E)
    (N : J → E → HeatJet E F → F) (T : ℝ) (u : J → (ℝ × E) →ᵇ F) : Prop :=
  ∀ i t x, u i (t,x) = N i x
    (∑ j, B i j x (frozenJet e (A j) (b j) T (u j) (t,φ i j x)))

/-- Fix the atlas, the spatial coefficients, a bound at zero and a
Lipschitz bound on a prescribed jet ball. The same positive time works
for every reaction obeying just these bounds and spatial continuity. -/
theorem coupledVolterraUniform (e : OrthonormalBasis ι ℝ E)
    (A : J → E → E ≃L[ℝ] E) (b : J → E → E) {L : J → ℝ} (hL : ∀ i, 1 ≤ L i)
    (ha : ∀ i x, ‖(A i x).toContinuousLinearMap‖ ≤ L i)
    (hi : ∀ i x, ‖(A i x).symm.toContinuousLinearMap‖ ≤ L i)
    (hl : ∀ i x y, ‖(A i x).toContinuousLinearMap - (A i y).toContinuousLinearMap‖ ≤ L i * ‖x-y‖)
    (hb : ∀ i x, ‖b i x‖ ≤ L i) (hc : ∀ i, Continuous (b i))
    (center : J → E) (r : J → ℝ) (hr : ∀ i, 0 < r i)
    (B : J → J → E → HeatJet E F →L[ℝ] HeatJet E F) (φ : J → J → E → E)
    (hB : ∀ i j, ContDiffOn ℝ ∞ (B i j) (ball (center i) (3*r i)))
    (hφ : ∀ i j x, x ∈ ball (center i) (3*r i) → B i j x ≠ 0 → ContinuousAt (φ i j) x)
    {m l δ : ℝ} (hδ : 0 < δ) (hm₀ : 0 ≤ m) (hl₀ : 0 ≤ l) :
    ∃ T₀ C : ℝ, 0 < T₀ ∧ T₀ ≤ 1 ∧ 0 ≤ C ∧
      ∀ T, 0 < T → T ≤ T₀ → ∀ N : J → E → HeatJet E F → F,
      (∀ i, Continuous (Function.uncurry (N i))) →
      (∀ i x, ‖N i x 0‖ ≤ m) →
      (∀ i x y z, ‖y‖ ≤ δ → ‖z‖ ≤ δ → ‖N i x y - N i x z‖ ≤ l * ‖y-z‖) →
      (∀ i x, x ∉ ball (center i) (2*r i) → ∀ z, N i x z = 0) →
      let M := 2*m+1
      ∃ u : J → (ℝ × E) →ᵇ F, ‖u‖ < M ∧ CoupledSourceEquation e A b B φ N T u ∧
        (∀ v : J → (ℝ × E) →ᵇ F, ‖v‖ ≤ M → CoupledSourceEquation e A b B φ N T v → v = u) ∧
        ∀ i, Continuous (frozenJet e (A i) (b i) T (u i)) ∧
          (∀ t x, x ∉ ball (center i) (2*r i) → u i (t,x) = 0) ∧
          ∀ p : ℝ × E, let Jt := frozenJet e (A i) (b i) T (u i)
            ‖Jt p‖ ≤ C * Real.sqrt T * ‖u‖ ∧ ‖(Jt p).1‖ ≤ C*T*‖u‖ ∧
            HasFDerivAt (fun x => (Jt (p.1,x)).1) (Jt p).2.1 p.2 := by
  obtain ⟨η,G,hη,_,hG⟩ := heatJetRebuild center r hr B φ hB hφ
  obtain ⟨K,hK,hk⟩ := linear_control (X := J → (ℝ × E) →ᵇ HeatJet E F) G
  obtain ⟨C,hC,h⟩ := finiteVolterraJets (F := F) e A b hL ha hi hl hb hc
  obtain ⟨T₀,h₀,h₀',hs⟩ := coupledFieldCorrection (E := E) (F := F)
    (J := J) (Z := HeatJet E F) hδ hm₀ hl₀ (mul_nonneg hK hC)
  refine ⟨T₀,C,h₀,h₀',hC,?_⟩
  intro T hT ht N hN hm hl' hN₀
  obtain ⟨W,hw₀,hw,hj,hp⟩ := h T hT (ht.trans h₀')
  let P := fun u => G (W u)
  have hP : P 0 = 0 := by simp only [P,hw₀,map_zero]
  have hd (u v : J → (ℝ × E) →ᵇ F) :
      ‖P u - P v‖ ≤ K*C*Real.sqrt T*‖u-v‖ := by
    refine (hk _ _).trans ((mul_le_mul_of_nonneg_left (hw u v) hK).trans ?_)
    exact le_of_eq (by ring)
  have he (u : J → (ℝ × E) →ᵇ F) (i : J) (t : ℝ) (x : E) :
      N i x (P u i (t,x)) = N i x
        (∑ j, B i j x (frozenJet e (A j) (b j) T (u j) (t,φ i j x))) := by
    by_cases hx : x ∈ ball (center i) (2*r i)
    · simp only [P,hG,(hη i).2.1 x hx,one_smul,hj]
    · rw [hN₀ i x hx,hN₀ i x hx]
  obtain ⟨u,hu,heq,huniq,_⟩ := hs T hT ht N hN hm hl' P hP hd
  have heq' : CoupledSourceEquation e A b B φ N T u :=
    fun i t x => (heq i (t,x)).trans (he u i t x)
  refine ⟨u,hu,heq',?_,?_⟩
  · intro v hv hv'
    exact huniq v hv fun i p => (hv' i p.1 p.2).trans (he v i p.1 p.2).symm
  · intro i
    have hh : ⇑(W u i) = frozenJet e (A i) (b i) T (u i) := funext (hj u i)
    refine ⟨hh ▸ (W u i).continuous,?_,?_⟩
    · intro t x hx
      exact (heq' i t x).trans (hN₀ i x hx _)
    · intro p
      have hnorm : ‖W u‖ ≤ C * Real.sqrt T * ‖u‖ := by
        have hsub : W u - W 0 = W u := by
          rw [hw₀]
          exact sub_zero (W u)
        have h' := hw u 0
        rw [hsub,sub_zero] at h'
        exact h'
      have hb' := ((W u i).norm_coe_le_norm p).trans ((norm_le_pi_norm _ _).trans hnorm)
      have hp' := hp u i p
      rw [hh] at hb'
      simp only [hh] at hp'
      exact ⟨hb',hp'⟩

/-- Coupled short-time solution on a finite collection of charts with
one time horizon for the whole system. -/
theorem coupledVolterraSolution (e : OrthonormalBasis ι ℝ E)
    (A : J → E → E ≃L[ℝ] E) (b : J → E → E) {L : J → ℝ} (hL : ∀ i, 1 ≤ L i)
    (ha : ∀ i x, ‖(A i x).toContinuousLinearMap‖ ≤ L i)
    (hi : ∀ i x, ‖(A i x).symm.toContinuousLinearMap‖ ≤ L i)
    (hl : ∀ i x y, ‖(A i x).toContinuousLinearMap - (A i y).toContinuousLinearMap‖ ≤ L i * ‖x-y‖)
    (hb : ∀ i x, ‖b i x‖ ≤ L i) (hc : ∀ i, Continuous (b i))
    (center : J → E) (r : J → ℝ) (hr : ∀ i, 0 < r i)
    (B : J → J → E → HeatJet E F →L[ℝ] HeatJet E F) (φ : J → J → E → E)
    (hB : ∀ i j, ContDiffOn ℝ ∞ (B i j) (ball (center i) (3*r i)))
    (hφ : ∀ i j x, x ∈ ball (center i) (3*r i) → B i j x ≠ 0 → ContinuousAt (φ i j) x)
    (N : J → E → HeatJet E F → F)
    (hN : ∀ i, ContDiff ℝ ∞ (Function.uncurry (N i)))
    (hN₀ : ∀ i x, x ∉ ball (center i) (2*r i) → ∀ z, N i x z = 0) :
    ∃ T₀ M C : ℝ, 0 < T₀ ∧ T₀ ≤ 1 ∧ 0 < M ∧ 0 ≤ C ∧
      ∀ T, 0 < T → T ≤ T₀ →
      ∃ u : J → (ℝ × E) →ᵇ F, ‖u‖ < M ∧ CoupledSourceEquation e A b B φ N T u ∧
        (∀ v : J → (ℝ × E) →ᵇ F, ‖v‖ ≤ M → CoupledSourceEquation e A b B φ N T v → v = u) ∧
        ∀ i, Continuous (frozenJet e (A i) (b i) T (u i)) ∧
          (∀ t x, x ∉ ball (center i) (2*r i) → u i (t,x) = 0) ∧
          ∀ p : ℝ × E, let Jt := frozenJet e (A i) (b i) T (u i)
            ‖Jt p‖ ≤ C * Real.sqrt T * ‖u‖ ∧ ‖(Jt p).1‖ ≤ C*T*‖u‖ ∧
            HasFDerivAt (fun x => (Jt (p.1,x)).1) (Jt p).2.1 p.2 := by
  obtain ⟨m,l,hm,hl',hm',hl''⟩ := finiteReaction (Z := HeatJet E F) center r N hN hN₀
  obtain ⟨T₀,C,h₀,h₀',hC,h⟩ := coupledVolterraUniform e A b hL ha hi hl hb hc center r hr
    B φ hB hφ zero_lt_one hm hl'
  exact ⟨T₀,2*m+1,C,h₀,h₀',by positivity,hC,fun T hT ht =>
    h T hT ht N (fun i => (hN i).continuous) hm' hl'' hN₀⟩
end ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parametrix
end
