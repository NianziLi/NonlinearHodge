import ComplexFiberBundle.Geometry.HodgeVariation.SliceUniformizers
import ComplexFiberBundle.Geometry.HodgeVariation.PlotSaturatedDescent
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

/-- Pullback on the smooth parts, with the target quotient given
by its ordinary slice charts. Every reduced analytic parameter and
every auxiliary parameter in the target tests are allowed. -/
theorem slice_comparison_hol (hg : ComplexSemisimple H e) (surface : Oriented D)
    (h : Principal A D H) (hc : MarkedCoordinates N D c) (hφ : ComplexBase.Hol M N φ)
    (a : ∀ u, Y u ≃ₜ S)
    (slices : SliceAtlas (c := c) (F := F) h hg)
    (r : Plots (Joint F A c H e))
    (hsource : QuotientCover (Y := Y) (V := fun _ => P) F
      (fun u => markedPullbackAtlas (a u) A)
      (fun u => markedCurveCharts (a u) (c (φ u))) H e M)
    (htarget : slices.Covered r) :
    ∀ T q, smoothPlots F (X := Y) (V := fun _ => P)
      (fun u => markedPullbackAtlas (a u) A)
      (fun u => markedCurveCharts (a u) (c (φ u))) H e M T q →
    inducedPlots (Saturated r) (inclusion F (X := fun _ => S)
      (V := fun _ => P) (fun _ => A) c H e) T
      (fun t => comparison F (X := fun _ => S) (V := fun _ => P)
        (fun _ => A) c H e (φ := φ) a (q t)) := by
  intro T q hq
  let A₀ := fun u => markedPullbackAtlas (a u) A
  let c₀ := fun u => markedCurveCharts (a u) (c (φ u))
  let p := families F (X := Y) (V := fun _ => P) A₀ c₀ H e M
  let u := fun t => inclusion F (X := Y) (V := fun _ => P) A₀ c₀ H e (q t)
  let g := pull F (X := fun _ => S) (V := fun _ => P) (fun _ => A) c H e (φ := φ) a
  have hp : ParamStable p := families_stable F A₀ c₀ H e M
  have hu : Saturated p T u := hq
  have hcoarse (f : Joint F A c H e → Option ℂ) (hf : slices.Hol f) :
      PartialHol T (f ∘ g ∘ u) := by
    refine FinitePlot.saturated_descent hp (f ∘ g) ?_ hu
      (fun t => (hsource (q t)).1) (fun t => (hsource (q t)).2)
    intro Q hQ z hz
    exact (slice_pull_partial hg surface h hQ hc hφ (fun u => (a u).symm)
      z hz slices hf).1
  change Saturated r T (g ∘ u)
  refine (chartPlot_of_scalar_coordinates (r := r) (q := g ∘ u) ?_).2
  intro t
  obtain ⟨C,ht,hC⟩ := htarget (comparison F (X := fun _ => S)
    (V := fun _ => P) (fun _ => A) c H e (φ := φ) a (q t))
  exact ⟨C,ht,fun l => hcoarse _ (hC l)⟩

theorem presented_comparison_hol (hg : ComplexSemisimple H e) (surface : Oriented D)
    (h : Principal A D H) (hc : MarkedCoordinates N D c) (hφ : ComplexBase.Hol M N φ)
    (a : ∀ u, Y u ≃ₜ S)
    (slices : SliceAtlas (c := c) (F := F) h hg)
    (r : Plots (Joint F A c H e))
    (hsource : QuotientCover (Y := Y) (V := fun _ => P) F
      (fun u => markedPullbackAtlas (a u) A)
      (fun u => markedCurveCharts (a u) (c (φ u))) H e M)
    (htarget : slices.Presented r) :
    ∀ T q, smoothPlots F (X := Y) (V := fun _ => P)
      (fun u => markedPullbackAtlas (a u) A)
      (fun u => markedCurveCharts (a u) (c (φ u))) H e M T q →
    inducedPlots (Saturated r) (inclusion F (X := fun _ => S)
      (V := fun _ => P) (fun _ => A) c H e) T
      (fun t => comparison F (X := fun _ => S) (V := fun _ => P)
        (fun _ => A) c H e (φ := φ) a (q t)) :=
  slice_comparison_hol hg surface h hc hφ a slices r hsource
    (SliceAtlas.Presented.covered slices r htarget)

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.JointReal
end
