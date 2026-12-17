import ComplexFiberBundle.Geometry.HodgeVariation.FlatHiggsAssignment
import ComplexFiberBundle.Geometry.HodgeVariation.GroupStart
import ComplexFiberBundle.Geometry.HodgeVariation.CurveHeatSource

noncomputable section
open Filter NonlinearHodge.PaperGeometry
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

/-- The flat-to-Higgs construction on each genuine curve fiber, simultaneously
for every de Rham object. The statements in horizontal frames are the smooth
Higgs equations and their transformation under changes of charts, sheets
and flat representatives. Stability and the moduli topology are separate. -/
theorem deRhamHiggsFields (f : X → S) (A : SmoothProjectiveCurves f)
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
        ∀ i j, ∀ g : G, (∀ γ, M j γ * g = g * M i γ) →
          ∀ p : B.carrier, ∀ x ∈ (chartAt B.model p).target,
            ∀ τ, Siu.LiftGerm π p x τ → ∀ v, H j p τ x v = localAd Y g (H i p τ x v) := by
  intro C L B Y
  let := B.charted
  let := L.charts
  have := L.countable
  let : InnerProductSpace ℝ B.model := inferInstanceAs (InnerProductSpace ℝ ℂ)
  let : NormedSpace ℝ Y.model := inferInstanceAs (NormedSpace ℝ (Coord L.dim))
  intro M
  let := B.smoothAtlas
  have : IsManifold 𝓘(ℂ,B.model) 1 B.carrier := IsManifold.of_le (n := ⊤) le_top
  let : IsScalarTower ℝ ℂ B.model := inferInstanceAs (IsScalarTower ℝ ℂ ℂ)
  let : IsScalarTower ℝ ℂ Y.model := inferInstanceAs (IsScalarTower ℝ ℂ (Coord L.dim))
  have : CompactSpace B.carrier := curveCompact A genus s
  have : T2Space B.carrier := B.hausdorff
  have : FiniteDimensional ℝ B.model := FiniteDimensional.trans ℝ ℂ B.model
  obtain ⟨i,hG,⟨K,hK⟩,hc⟩ := L.groupStart ss
  let := i
  obtain ⟨D,t,sc,act,cts,π,cover,deck,hpath⟩ := curveDeck A genus s o
  let := t
  let := sc
  let := act
  let := cts
  obtain ⟨H,hH,hg⟩ := harmonicFieldsOfConnections B Y o π cover deck (curveKahler A genus s)
    K hG hK ss L hc (fun i : Object L₀ C s => germ i)
  refine ⟨K,hK,D,t,sc,act,cts,π,cover,deck,hpath,H,hH,?_,hg⟩
  obtain ⟨_,hs⟩ := flatGermMonodromy f A genus L₀ s o
  exact fun i => (hs i).2.2.2

end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli
end
