import NonlinearBKNMorphism.Algebra.LieTheory.ConnectedCartanFactors
import NonlinearBKNMorphism.Algebra.LieTheory.CartanUniverseReduction
import NonlinearBKNMorphism.Algebra.LieTheory.SemisimpleFactorBridge
import NonlinearBKNMorphism.Algebra.LieTheory.CartanSpanningReduction
import NonlinearBKNMorphism.Algebra.LieTheory.CartanCoordinatesReduction

/-! Li–Sheng, Proposition 5.28, the Cartan decomposition used for the
retraction at line 2219. Work with the specified maximal compact subgroup.
First reduce to a connected semisimple factor and recover spanning in that
factor by the compact real form and the adjoint covering. The already
proved differential and properness criterion then applies to every
closed subgroup of the maximal compact. -/

noncomputable section
open Filter Topology Set
open scoped Manifold ContDiff
open NzLean.NonlinearHarmonicMetrics.CentralCompactImaginaryReturn
open NzLean.NonlinearHarmonicMetrics.CartanAdjointWeightFlow
open NzLean.NonlinearHarmonicMetrics.CartanProductDifferentialRank
namespace ComplexFiberBundle.Algebra.LieGroups

open CartanFactors CartanConjugation

set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2400000
set_option maxSynthPendingDepth 6

universe u
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℂ E]
    {G : Type u} [Group G] [TopologicalSpace G] [T2Space G]
    [SecondCountableTopology G] [ConnectedSpace G] [ChartedSpace E G]
    [IsManifold 𝓘(ℂ,E) ∞ G]

/-- Global Cartan coordinates with the usual smooth quotient structures.
In particular the original differential gives the real direct sum. -/
theorem cartanCoordinatesOnCosets
    (hG : IsComplexReductive E G) (L : Subgroup G) (hL : IsMaximalCompact L) :
    letI : IsTopologicalGroup G := {
      continuous_mul := hG.1.continuous
      continuous_inv := hG.2.1.continuous }
    (∀ K : Subgroup L, IsClosed (K : Set L) → HasCartanCosetDiffeomorphism E L K) ∧
      ∃ e : ExpChart G E,
        (∀ X g, ExpGraph E G X g ↔ e.exp X = g) ∧
        (∀ X, chartD E E e.exp 0 X = X) ∧
        (compactLie e L hL.1 : Set E) = subgroupLie E G L ∧
        Disjoint (compactLie e L hL.1) (imaginary (compactLie e L hL.1)) ∧
        (compactLie e L hL.1 ⊔ imaginary (compactLie e L hL.1) = ⊤) ∧
        (∀ X a, Function.Bijective (differential e L hL.1 X a)) ∧
        (∀ Y A : compactLie e L hL.1,
          differential e L hL.1 0 1 (Y,A) = Complex.I • (Y : E) + (A : E)) := by
  let _ : IsTopologicalGroup G := {
    continuous_mul := hG.1.continuous
    continuous_inv := hG.2.1.continuous }
  apply (cartanCosetDiffeomorphisms_iff_spanning hG L hL).mp
  obtain ⟨r,n,S,gs,ts,cs,ht,hs,conn,hmfd,hmS,hiS,hss,q,hq,_,_,hB,span⟩ :=
    connectedReduction hG L hL
  exact span.mpr (reduceUniverse semisimpleSpansSmall n S hmS hiS hss (factorCompact q L) hB)

end ComplexFiberBundle.Algebra.LieGroups
end
