import ComplexFiberBundle.Geometry.HodgeVariation.TransverseInvariant
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.JointReal
open TensorJet Marked BundleTypes ProductChart Exponential Exponential.UnitSection CompactJet FramedJet
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {P S E G ι α η κ : Type*} [TopologicalSpace P] [TopologicalSpace S]
    [Group G] [TopologicalSpace G] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {B Z F : Type*} [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {A : Atlas P E S G ι} {c : B → α → OpenPartialHomeomorph S ℂ}
    {H : Charts G Z η} {e : η}
    {D : Charts S (Fin 2 → ℝ) κ}
    {T : Parameter}

variable [IsTopologicalGroup G] [FiniteDimensional ℂ Z] [CompleteSpace F]
    [FiniteDimensional ℝ E] [T2Space S] [CompactSpace S] [SecondCountableTopology S]
    [T2Space G] [SecondCountableTopology G] [T2Space P] [SecondCountableTopology P]

variable [TopologicalSpace B] {U : Type*} [TopologicalSpace U]
    {Y : U → Type*} [∀ u, TopologicalSpace (Y u)]
    {M : ComplexBase U} {N : ComplexBase B} {φ : U → B}

/-- Pullback of functions read from transverse charts, without
assuming a lifting property for its points. Every open parameter is
allowed, as is further pullback by any analytic parameter map. -/
theorem transverse_pull_partial (hg : ComplexSemisimple H e) (surface : Oriented D)
    (h : Principal A D H) (hT : IsOpen T.region)
    (hc : MarkedCoordinates N D c) (hφ : ComplexBase.Hol M N φ)
    (a : ∀ u, S ≃ₜ Y u)
    (q : T.Pts → Space F (X := Y) (V := fun _ => P)
      (fun u => markedPullbackAtlas (a u).symm A)
      (fun u => markedCurveCharts (a u).symm (c (φ u))) H e)
    (hq : families F (X := Y) (V := fun _ => P)
      (fun u => markedPullbackAtlas (a u).symm A)
      (fun u => markedCurveCharts (a u).symm (c (φ u))) H e M T q)
    {f : Joint F A c H e → Option ℂ} (hf : TransverseFunction h hg f) :
    let k := fun t => pull F (X := fun _ => S) (V := fun _ => P) (fun _ => A)
      c H e (φ := φ) (fun u => (a u).symm) (q t)
    PartialHol T (f ∘ k) ∧
      ∀ (Q : Parameter) (g : Q.Pts → T.Pts), ParamHol Q T g →
        PartialHol Q (f ∘ k ∘ g) := by
  exact invariant_pull_partial hg surface h hT hc hφ a q hq hf.invariant

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.JointReal
end
