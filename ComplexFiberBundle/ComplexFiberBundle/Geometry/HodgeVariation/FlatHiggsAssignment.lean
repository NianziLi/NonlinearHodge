import ComplexFiberBundle.Geometry.HodgeVariation.GaugeHiggsField
import ComplexFiberBundle.Geometry.HodgeVariation.IrreducibleHarmonicMap
noncomputable section
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts
open ComplexFiberBundle.Algebra.LieGroups.Ray
open NzLean.NonlinearHarmonicMetrics.ConnectedActionPreservesKahlerClass (IsKahler)
open NonlinearHodge.PaperGeometry NonlinearHodge.PaperGeometry.Suspension TopologicalSpace ChartedSpace Filter
open scoped Manifold ContDiff Topology BigOperators
open NzLean.NonlinearHarmonicMetrics.Definition515
open NzLean.Algebra.RealFormDifferentialExtension (differential)
open NzLean.NonlinearHarmonicMetrics.CentralCompactImaginaryReturn

open MeasureTheory ComplexFiberBundle.Algebra.LieGroups
namespace ComplexFiberBundle.Analysis.HarmonicMaps

open CompactRealFormMetricDescent CartanGeometry HeatFlow HeatFlow.Parabolic

set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2400000
set_option maxSynthPendingDepth 6

universe u



open ComplexFiberBundle.Geometry.HarmonicMetrics
open ComplexFiberBundle.Geometry.HarmonicMetrics.Horizontal
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.GermContinuation

variable (S G : ComplexManifold.{u})
    [InnerProductSpace ℝ S.model] [IsScalarTower ℝ ℂ S.model]
    [FiniteDimensional ℂ S.model] [FiniteDimensional ℝ S.model]
    [NormedSpace ℝ G.model] [IsScalarTower ℝ ℂ G.model]
    [FiniteDimensional ℂ G.model]
    [IsManifold 𝓘(ℂ,S.model) 1 S.carrier] [T2Space S.carrier]
    [CompactSpace S.carrier]
    [Group G.carrier] [IsTopologicalGroup G.carrier] [LieGroup 𝓘(ℂ,G.model) ∞ G.carrier]
    [T2Space G.carrier] [SecondCountableTopology G.carrier]
    [ConnectedSpace G.carrier]
    (s₀ : S.carrier) (ρ : FundamentalGroup S.carrier s₀ →* G.carrier)
    {D : Type u} [TopologicalSpace D] [SimplyConnectedSpace D]
    [MulAction (FundamentalGroup S.carrier s₀) D]
    [ContinuousConstSMul (FundamentalGroup S.carrier s₀) D]
    (π : D → S.carrier) (cover : IsCoveringMap π ∧ Function.Surjective π)
    (deck :
      (∀ (γ : FundamentalGroup S.carrier s₀) (d : D), π (γ • d) = π d) ∧
       (∀ a b : D, π b = π a → ∃! γ : FundamentalGroup S.carrier s₀, γ • a = b))

    (ωS : {w : S.carrier → Bil S.model // IsKahler w})
    (K : Subgroup G.carrier)
    (hG : IsComplexReductive G.model G.carrier)
    (hK : CompactRealFormVelocity G K)
    (ss : SemisimpleGroup G.carrier)
    (L : LieCharts G.carrier) (hl : CompatibleExponential (cartanExpChart hG).choose L)


include hK ss hl deck cover in
/-- A single cover and compact form work for every flat connection. Each
field satisfies the Higgs equations, reads every harmonic reduction and
transforms by the given intertwiner of the two monodromy representations. -/
theorem harmonicFieldsOfConnections {Λ : Type*} (a : Λ → Connection L S.carrier) :
    let M := fun i => representation (a i) s₀
    ∃ A : Λ → Field S G D,
      (∀ i, (∃ f : D → G.carrier ⧸ K,
        (∀ (γ : FundamentalGroup S.carrier s₀) d, f (γ • d) = M i γ • f d) ∧ harmonicOnQuotient S G π ωS.val K f) ∧
        ReadsAll S G π (M i) (A i) ∧ IsHiggsField S G π (M i) (A i)) ∧
      ∀ i j, ∀ g : G.carrier, (∀ γ, M j γ * g = g * M i γ) →
        ∀ p : S.carrier, ∀ x ∈ (chartAt S.model p).target, ∀ τ, Siu.LiftGerm π p x τ →
          ∀ v, A j p τ x v = localAd G g (A i p τ x v) := by
  intro M
  let : FiniteDimensional ℝ G.model := FiniteDimensional.trans ℝ ℂ G.model
  obtain ⟨X,c,l,hi,split⟩ := compactForm_of_velocity G K hG hK
  let := c
  let := l
  have ex (i : Λ) : ∃ f : D → G.carrier ⧸ K,
      (∀ (γ : FundamentalGroup S.carrier s₀) d, f (γ • d) = M i γ • f d) ∧ harmonicOnQuotient S G π ωS.val K f :=
    harmonicMapOfFlatConnection S G s₀ π cover deck ωS K hG hK ss L hl (a i)
  choose f he hf using ex
  have existsA (i : Λ) := assembleField S G π (M i) hG K hK.1 X split hi
    cover.1 cover.2 deck.1 deck.2 ωS.property (hf i) (he i)
  choose A hA hB _hu using existsA
  refine ⟨A,fun i => ⟨⟨f i,he i,hf i⟩,hA i,hB i⟩,?_⟩
  intro i j g eg
  exact gaugeHiggsField S G hG K hK.1 X split hi cover.1 cover.2 deck.1 deck.2
    ωS.property (M i) (M j) g eg (hf i) (hf j) (he i) (he j) (hA i) (hA j)

end ComplexFiberBundle.Analysis.HarmonicMaps
end
