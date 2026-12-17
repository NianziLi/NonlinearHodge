import ComplexFiberBundle.Geometry.HodgeVariation.MarkedParameterCharts
import ComplexFiberBundle.Geometry.HodgeVariation.JointClassificationChart

noncomputable section
open Set Filter
open scoped Topology ContDiff
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.ProductChart
open BundleTypes Marked
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {S G E Z κ η ι α : Type*} [TopologicalSpace S] [Group G] [TopologicalSpace G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    {T : Parameter} {D : Charts S (Fin 2 → ℝ) κ} {H : Charts G Z η} {e : η}
    {U B : Type*} [TopologicalSpace U] [TopologicalSpace B]
    {Y : U → Type*} [∀ u, TopologicalSpace (Y u)]
    {P : Type*} [TopologicalSpace P]
    {A : Atlas P E S G ι} {c : B → α → OpenPartialHomeomorph S ℂ}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {M : ComplexBase U} {N : ComplexBase B} {φ : U → B}
    [IsTopologicalGroup G] [FiniteDimensional ℂ Z] [CompleteSpace F]
    [FiniteDimensional ℝ E] [T2Space S] [CompactSpace S] [SecondCountableTopology S]
    [T2Space G] [SecondCountableTopology G]
    [T2Space P] [SecondCountableTopology P]

/-- A fixed bundle type in the marked pullback. The auxiliary parameter
may be any reduced analytic locus. Its map into the open parameter
domain is allowed to vary independently of the observable. -/
theorem marked_partial_transport (hg : ComplexSemisimple H e) (surface : Oriented D)
    (h : Principal A D H) (hT : IsOpen T.region)
    (hc : MarkedCoordinates N D c) (hφ : ComplexBase.Hol M N φ)
    (a : ∀ u, S ≃ₜ Y u)
    (q : T.Pts → Space F (X := Y) (V := fun _ => P)
      (fun u => markedPullbackAtlas ((a u).symm) A)
      (fun u => markedCurveCharts ((a u).symm) (c (φ u))) H e)
    (hq : families F (X := Y) (V := fun _ => P)
      (fun u => markedPullbackAtlas ((a u).symm) A)
      (fun u => markedCurveCharts ((a u).symm) (c (φ u))) H e M T q) :
    let k : T.Pts → JointReal.Joint F A c H e := fun t =>
      pull F (X := fun _ => S) (V := fun _ => P) (fun _ => A) c H e
        (φ := φ) (fun u => (a u).symm) (q t)
    (∀ t, (k t).1 = φ (q t).1 ∧ (k t).2.val =
      (markedClassEquiv (a (q t).1).symm A (c (k t).1) H e F).symm (q t).2.val) ∧
    families F (X := fun _ => S) (V := fun _ => P) (fun _ => A) c H e N T k ∧
    (∀ (Q : Parameter) (l : Q.Pts → T.Pts), ParamHol Q T l →
      ∀ (W V : Type) [NormedAddCommGroup W] [NormedSpace ℂ W]
        [NormedAddCommGroup V] [NormedSpace ℂ V]
        (u : Q.Pts → JointReal.Joint F A c H e → Option V),
        (∀ x y d, u x y = some d →
          ∃ (O : Set (JointReal.Joint F A c H e)) (f : JointReal.Joint F A c H e → W)
              (r : Coord Q.dim × W → V),
            y ∈ O ∧ JointReal.ComplexFunction O f ∧
            (∀ᶠ z in 𝓝 (x.val,f y), DifferentiableAt ℂ r z) ∧
            ∀ᶠ z in 𝓝 x, ∀ w ∈ O, u z w = some (r (z.val,f w))) →
        PartialHol Q (fun x => u x (k (l x)))) ∧
    ∀ {Z' : Type*} {r : Plots Z'} (j : JointReal.Joint F A c H e → Z'),
      (∀ t : T.Pts, ∃ (O : Set (JointReal.Joint F A c H e)) (C : GeometricChart r)
        (f : JointReal.Joint F A c H e → Coord C.D.dim), k t ∈ O ∧
        JointReal.ComplexFunction O f ∧ ∀ y ∈ O, ∃ z : C.D.Pts, z.val = f y ∧ C.c z = j y) →
      ChartPlot r T (j ∘ k) ∧ Saturated r T (j ∘ k) := by
  intro k
  have hk : families F (X := fun _ => S) (V := fun _ => P) (fun _ => A) c H e N T k :=
    pull_families F (X := fun _ => S) (V := fun _ => P) (fun _ => A) c H e
      (fun u => (a u).symm) hφ T q hq
  have hp : N.plots T (fun t => (k t).1) := hk.1
  have hm := MarkedCoordinates.marking hc hp
  have hj := MarkedCoordinates.joint hT hc hp
  have hol := MarkedCoordinates.curve_hol hT hc hp
  refine ⟨fun _ => ⟨rfl,rfl⟩,hk,?_,?_⟩
  · intro Q l hl W V _ _ _ _ u hu x d hx
    have test := MarkedCoordinates.realizes hT hc hp (l x)
    exact JointReal.classifying_auxiliary (q := k) (Y := W) hg surface h hT
      hm hj hol _ test hk.2 hl hu x d hx
  · intro Z' r j hs'
    suffices hh : ChartPlot r T (j ∘ k) from ⟨hh,hh.saturated⟩
    intro x
    have test := MarkedCoordinates.realizes hT hc hp x
    exact (JointReal.classifying_chart_plot (q := k) hg surface h hT
      hm hj hol _ test hk.2 j hs').1 x

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.ProductChart
end
