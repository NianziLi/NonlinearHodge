import ComplexFiberBundle.Geometry.HolomorphicConnections.IntrinsicPartitionLift

/-!
# Existence of fiberwise holomorphic connections

Li–Sheng, Proposition 2.24, in the vertical J definition of the paper.
Both implications have the same bundle P, vertical complex structure P.J
and fixed reference fiber. A negative connection is represented by the
conjugate of a positive lift. The first implication constructs an actual
positive lift and uses its conjugate. The second starts from independent
A and B. The section tests are the two Lie bracket lifting conditions.
The real coordinate spaces in P are never assumed to be complex charts.

The usual second countability of the base manifold enters only in the
first implication, to construct the smooth partition of unity. The
averaging argument for an existing partition and the entire converse
do not require a countability hypothesis.
-/

noncomputable section
open Set
open scoped Topology ContDiff Manifold
open NzLean.HolomorphicConnections.RealBundleTransport
open ComplexFiberBundle.Geometry.ParallelTransport.Intrinsic
namespace ComplexFiberBundle.Geometry.HolomorphicConnections
open FiniteTangent.ProductCharts (ProjectionAtlas)
open FiniteTangent.ProductCharts.ProjectionAtlas (Isotrivial IsHolomorphicBundle)

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000
universe u

/-- Both directions refer to the same smooth bundle with its specified
integrable vertical complex structure. For a compact-fiber holomorphic
submersion the resulting products can be chosen jointly holomorphic. -/
theorem existenceOfFiberwiseHolomorphicConnections
    {n m : ℕ} {X S Y : Type u}
    [TopologicalSpace X] [T2Space X] [ChartedSpace (TotalModel n m) X]
    [IsManifold 𝓘(ℝ,TotalModel n m) ∞ X]
    [TopologicalSpace S] [T2Space S] [ChartedSpace (Coord n) S]
    [IsManifold 𝓘(ℂ,Coord n) 1 S] [ConnectedSpace S]
    [TopologicalSpace Y] [T2Space Y] [ChartedSpace (Coord m) Y]
    [IsManifold 𝓘(ℝ,Coord m) ∞ Y] {f : X → S}
    (P : ComplexBundle n m Y f) :
    (∀ [SecondCountableTopology S], ∀ b : S, Isotrivial P b →
      ∃ A : OneZeroConnection P, Lifting A (-j0 n) ∧ Lifting A (j0 n)) ∧
    ((∀ s : S, IsCompact (f ⁻¹' {s})) →
      ∀ (A B : OneZeroConnection P), Lifting A (-j0 n) → Lifting B (j0 n) →
      ∀ b : S, Isotrivial P b ∧ ∀ D : ProjectionAtlas P, IsHolomorphicBundle D b) := by
  constructor
  · intro _ b h
    exact CompatibleAtlas.existence h
  · intro hc A B hA hB b
    exact ProjectionAtlas.compactConverse hc A B hA hB b

end ComplexFiberBundle.Geometry.HolomorphicConnections
end
