import NonlinearBKNMorphism.Geometry.HodgeVariation.MarkedOverlapSwitch
import NonlinearBKNMorphism.Geometry.HodgeVariation.SmoothChartPaths
import Mathlib.Topology.Algebra.MulAction

open Filter Topology Set TopologicalSpace NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open scoped Manifold ContDiff ContinuousMap unitInterval
noncomputable section
namespace ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.MarkedPatch
open MarkedGluing MarkedPoints

universe u v
variable {S : Type v} [TopologicalSpace S] [ChartedSpace Plane S] {o : SurfaceOrientation S}

variable {A B : Type*} {X Y : Type u} [TopologicalSpace A] [TopologicalSpace B]
  [TopologicalSpace X] [TopologicalSpace Y]
  {p : X → A} {q : Y → B}
  [∀ a, ChartedSpace ℂ (Fiber p a)] [∀ b, ChartedSpace ℂ (Fiber q b)]
  {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [ChartedSpace V A] [ChartedSpace W B]
  [IsManifold 𝓘(ℝ,V) ∞ A] [IsManifold 𝓘(ℝ,W) ∞ B]
  [IsManifold 𝓘(ℝ,Plane) ∞ S]
  {D E : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace D X] [ChartedSpace E Y]
  [IsManifold 𝓘(ℝ,D) ∞ X] [IsManifold 𝓘(ℝ,E) ∞ Y]
  {P : X → Set (D × D)} {Q : Y → Set (E × E)}
  {G H : Type*} [Group G] [Group H] [MulAction G A] [MulAction G X]
  [MulAction H B] [MulAction H Y] [ContinuousConstSMul G X] [ContinuousConstSMul H Y]
  [CompactSpace S] [T2Space S] {g : ℕ} [ConnectedSpace A] [ConnectedSpace B]

theorem markedParameterInjective
    (hg : HasGenus S g) (h2 : 2 ≤ g)
    (hx : ∀ a, ComplexAtlas (Fiber p a)) (F : SurfaceTrivialization V D p o P)
    {a : A} (orb : OrbitData p G a) :
    Function.Injective (classifier o hx (LocalMarking.marking F)) := by
  let _ : LocallyPathConnectedSpace A := ChartedSpace.locallyPathConnectedSpace V A
  let _ : PathConnectedSpace A := PathConnectedSpace.of_locallyPathConnectedSpace
  apply injective hg h2 hx (LocalMarking.marking F) _ (fun x => (F.e.symm x).2)
    (continuous_snd.comp F.inverse_smooth.continuous) _ orb
  · exact F.smooth.continuous
  · intro b s
    exact congrArg (fun z : A × S => z.2) (F.e.symm_apply_apply (b,s))

/-- Local patch comparison for the marking step of Theorem 6.32.
The unmarked orbit and local extension hypotheses are explicit.
No construction of Kuranishi families or covering claim is made here. -/
theorem markedPatches
    (hg : HasGenus S g) (h2 : 2 ≤ g)
    (hx : ∀ a, ComplexAtlas (Fiber p a)) (hy : ∀ b, ComplexAtlas (Fiber q b))
    (F : SurfaceTrivialization V D p o P) (K : SurfaceTrivialization W E q o Q)
    {a : A} {b : B} (orb : OrbitData p G a) (orb' : OrbitData q H b)
    (ext : Extends V W o (LocalMarking.marking F) (LocalMarking.marking K))
    (ext' : Extends W V o (LocalMarking.marking K) (LocalMarking.marking F)) :
    let α := classifier o hx (LocalMarking.marking F)
    let β := classifier o hy (LocalMarking.marking K)
    Function.Injective α ∧ Function.Injective β ∧
      ∃ e : OpenPartialHomeomorph A B,
        e.source = overlap α β ∧ e.target = overlap β α ∧
        (∀ x ∈ e.source, β (e x) = α x) ∧
        ContMDiffOn 𝓘(ℂ,V) 𝓘(ℂ,W) 1 e e.source ∧
        ContMDiffOn 𝓘(ℂ,W) 𝓘(ℂ,V) 1 e.symm e.target := by
  have ia := markedParameterInjective hg h2 hx F orb
  have ib := markedParameterInjective hg h2 hy K orb'
  exact ⟨ia,ib,transitionOfInjection hx hy ext ext' ia ib a b⟩

end ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.MarkedPatch
end
