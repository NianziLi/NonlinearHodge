import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatCoupledPicard
import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatChartPicard
import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatFrozenJetStep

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


/-- On a common positive time strip every bounded solution of the coupled
source system has smooth spatial translations after clamping time to that
strip. Higher derivatives of the reaction are not used to select time. -/
theorem coupledRegularityUniform (e : OrthonormalBasis ι ℝ E)
    (A : J → E → E ≃L[ℝ] E) (b : J → E → E) {L : J → ℝ} (hL : ∀ i, 1 ≤ L i)
    (ha : ∀ i x, ‖(A i x).toContinuousLinearMap‖ ≤ L i)
    (hi : ∀ i x, ‖(A i x).symm.toContinuousLinearMap‖ ≤ L i)
    (hl : ∀ i x y, ‖(A i x).toContinuousLinearMap - (A i y).toContinuousLinearMap‖ ≤ L i * ‖x-y‖)
    (hb : ∀ i x, ‖b i x‖ ≤ L i)
    (hA : ∀ i, ContDiff ℝ ∞ (fun x => (A i x).toContinuousLinearMap))
    (hInv : ∀ i, ContDiff ℝ ∞ (fun x => (A i x).symm.toContinuousLinearMap))
    (hJ : ∀ i, ContDiff ℝ ∞ (weight (A i)))
    (heA : ∀ i, ∃ c : E ≃L[ℝ] E, ∃ T : ℝ, ∀ x, T ≤ ‖x‖ → A i x = c)
    (hsb : ∀ i, ContDiff ℝ ∞ (b i))
    (heb : ∀ i, ∃ c : E, ∃ T : ℝ, ∀ x, T ≤ ‖x‖ → b i x = c)
    (center : J → E) (r : J → ℝ) (hr : ∀ i, 0 < r i)
    (B : J → J → E → HeatJet E F →L[ℝ] HeatJet E F) (φ : J → J → E → E)
    (hB : ∀ i j, ContDiff ℝ ∞ (B i j))
    (hcompact : ∀ i j, HasCompactSupport (B i j))
    (hφ : ∀ i j x, x ∈ tsupport (B i j) → ContDiffAt ℝ ∞ (φ i j) x)
    {m l δ : ℝ} (hδ : 0 < δ) (hm₀ : 0 ≤ m) (hl₀ : 0 ≤ l) :
    ∃ T₁ : ℝ, 0 < T₁ ∧ T₁ ≤ 1 ∧
      ∀ T, 0 < T → T ≤ T₁ → ∀ N : J → E → HeatJet E F → F,
      (∀ i, ContDiff ℝ ∞ (Function.uncurry (N i))) →
      (∀ i x, ‖N i x 0‖ ≤ m) →
      (∀ i x y z, ‖y‖ ≤ δ → ‖z‖ ≤ δ → ‖N i x y - N i x z‖ ≤ l * ‖y-z‖) →
      (∀ i x, x ∉ ball (center i) (2*r i) → ∀ z, N i x z = 0) →
      ∀ u : J → (ℝ × E) →ᵇ F, ‖u‖ ≤ 2*m+1 → CoupledSourceEquation e A b B φ N T u →
      ∀ i, SmoothBoundedFamily (fun z : E => fun p : ℝ × E =>
        u i (max 0 (min T p.1),p.2+z)) := by
  have hφ' (i j : J) (x : E) (_ : x ∈ ball (center i) (3*r i)) (hx : B i j x ≠ 0) :
      ContinuousAt (φ i j) x :=
    (hφ i j x (subset_tsupport _ hx)).continuousAt
  obtain ⟨T₁,ht₁,ht₁',hp⟩ := coupledPicardUniform e A b hL ha hi hl hb
    (fun i => (hsb i).continuous) center r hr B φ (fun i j => (hB i j).contDiffOn)
    hφ' hδ hm₀ hl₀
  refine ⟨T₁,ht₁,ht₁',?_⟩
  intro T hT ht N hN hm hl' hN₀ u hu heq
  obtain ⟨v,hv,hs,hbound,htend⟩ := hp T hT ht N (fun i => (hN i).continuous)
    hm hl' hN₀ u hu heq
  refine chartPicardRegularity (F := F) (G := HeatJet E F) hT (fun i => frozenJet e (A i) (b i) T)
    ?_ ?_ B φ hB hcompact hφ N hN hN₀ v hv hs (by positivity) hbound htend
  · intro i w hw
    exact frozenJet_smooth e (A i) (b i) (hL i) (ha i) (hi i)
      (hA i) (hInv i) (hJ i) (heA i) (hsb i) (heb i) hT (u := w) hw
  · intro i n w hw hlow
    exact frozenJet_step e (A i) (b i) (hL i) (ha i) (hi i) (hl i) (hb i)
      (hA i) (hInv i) (hJ i) (heA i) (hsb i) (heb i) hT n (u := w) hw hlow

end ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parametrix
end
