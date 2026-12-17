import ComplexFiberBundle.Geometry.HodgeVariation.FlatHiggsAtlas
import ComplexFiberBundle.Geometry.HodgeVariation.DeRhamHiggsFields

noncomputable section
open Filter Topology NonlinearHodge.PaperGeometry
open scoped Manifold ContDiff
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open NzLean.NonlinearHarmonicMetrics.Definition515
open ComplexFiberBundle.Analysis.HarmonicMaps
open ComplexFiberBundle.Geometry.HarmonicMetrics
open ComplexFiberBundle.Geometry.HarmonicMetrics.Horizontal

namespace ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli
open GermContinuation Common
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {X G : Type} {S : Type*} [TopologicalSpace X] [TopologicalSpace S]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {d : ℕ} {e : OpenPartialHomeomorph G (Coord d)}

/-- Holomorphic principal Higgs pairs for all de Rham representatives,
with their explicit monodromy, deck lifts and local frames. -/
theorem deRhamHiggsAtlas (f : X → S) (A : SmoothProjectiveCurves f)
    (genus : ∀ t, ∃ g : ℕ, 2 ≤ g ∧ HasGenus (CurveFiber f t) g)
    [T2Space G] [ConnectedSpace G] (L₀ : ComplexLieChart e)
    (ss : SemisimpleGroup G) (s : S) (o : CurveFiber f s) :
    let C := curveCoordinates A
    let L := LieCharts.ofComplex e L₀
    let B := curveManifold A genus s
    let Y := L.manifold
    letI := B.charted
    letI := L.charts
    letI := L.countable
    letI : InnerProductSpace ℝ B.model := inferInstanceAs (InnerProductSpace ℝ ℂ)
    letI : NormedSpace ℝ Y.model := inferInstanceAs (NormedSpace ℝ (Coord L.dim))
    let M := fun i : Object L₀ C s => representation (germ i) o
    ∃ K : Subgroup G, CompactRealFormVelocity Y K ∧
    ∃ (D : Type) (_ : TopologicalSpace D) (_ : SimplyConnectedSpace D)
      (_ : MulAction (FundamentalGroup (CurveFiber f s) o) D)
      (_ : ContinuousConstSMul (FundamentalGroup (CurveFiber f s) o) D)
      (π : D → CurveFiber f s),
      (IsCoveringMap π ∧ Function.Surjective π) ∧
      ((∀ (γ : FundamentalGroup (CurveFiber f s) o) (d : D), π (γ • d) = π d) ∧
        (∀ a b : D, π b = π a →
          ∃! γ : FundamentalGroup (CurveFiber f s) o, γ • a = b)) ∧
      (∃ d₀ : D, π d₀ = o ∧ ∀ (c : Path o o) (d : D),
        (∃ l : Path d₀ d, ∀ t, π (l t) = c t) ↔
          d = (FundamentalGroup.fromPath (X := CurveFiber f s) (x := o) ⟦c⟧)⁻¹ • d₀) ∧
      ∃ H : Object L₀ C s → Field B Y D,
        (∀ i, (∃ u : D → G ⧸ K,
          (∀ (γ : FundamentalGroup (CurveFiber f s) o) y, u (γ • y) = M i γ • u y) ∧
          harmonicOnQuotient B Y π (curveKahler A genus s).val K u) ∧
          ReadsAll B Y π (M i) (H i) ∧ IsHiggsField B Y π (M i) (H i)) ∧
        (∀ i j, Isom i j ↔ conjugate (M i) (M j)) ∧
        (∀ i j, ∀ g : G, (∀ γ, M j γ * g = g * M i γ) →
          ∀ p : B.carrier, ∀ x ∈ (chartAt B.model p).target,
            ∀ τ, Siu.LiftGerm π p x τ → ∀ v, H j p τ x v = localAd Y g (H i p τ x v)) ∧
        ∀ i, ∃ (P : HolomorphicHiggsAtlas (chartAt ℂ : B.carrier → _) L)
          (τ : B.carrier → ℂ → D) (g : B.carrier → ℂ → G),
          FromSheets P π (M i) τ g ∧
          (∀ p, g p (chartAt ℂ p p) = 1) ∧
          (∀ p x, x ∈ P.U p → Siu.LiftGerm π p (chartAt ℂ p x) (τ p) ∧
            ∀ᶠ z in 𝓝 (chartAt ℂ p x), L.BarFrameAt
              (fun w : ℂ => bar B Y (H i p (τ p)) w (1:ℂ) 0) (g p) z) ∧
          (∀ p z, P.Φ p z = localAd Y (g p z)⁻¹ (theta B Y (H i p (τ p)) z (1:ℂ) 0)) := by
  intro C L B Y
  let := B.charted
  let := L.charts
  have := L.countable
  let : InnerProductSpace ℝ B.model := inferInstanceAs (InnerProductSpace ℝ ℂ)
  let : NormedSpace ℝ Y.model := inferInstanceAs (NormedSpace ℝ (Coord L.dim))
  intro M
  obtain ⟨K,hK,D,t,sc,act,cts,π,cover,deck,endpoint,H,hH,hM,hg⟩ :=
    deRhamHiggsFields f A genus L₀ ss s o
  let := t
  let := sc
  let := act
  let := cts
  refine ⟨K,hK,D,t,sc,act,cts,π,cover,deck,endpoint,H,hH,hM,hg,?_⟩
  exact fun i => flatHiggsAtlas L ss A genus s (M i) (hH i).2.2 deck.1 deck.2

end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli
end
