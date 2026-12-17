import ComplexFiberBundle.Geometry.HodgeVariation.JointPartialTests
import ComplexFiberBundle.Geometry.HodgeVariation.SmoothQuotientAtlas

noncomputable section
open Set Filter
open scoped Topology ContDiff
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.JointReal
open TensorJet Marked BundleTypes ProductChart

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {P S E G ι α η κ : Type*} [TopologicalSpace P] [TopologicalSpace S]
    [Group G] [TopologicalSpace G] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {B Z F : Type*}
    [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {A : Atlas P E S G ι} {c : B → α → OpenPartialHomeomorph S ℂ}
    {H : Charts G Z η} {e : η}
    {D : Charts S (Fin 2 → ℝ) κ}
    {T : Parameter}
    {m : ℕ} {U : Set (Coord m)}
    {J : ι → Coord m × E → E →L[ℝ] E} {Φ : ι → Coord m × E → E →L[ℝ] Z}

variable [IsTopologicalGroup G] [FiniteDimensional ℂ Z] [CompleteSpace F]
    [FiniteDimensional ℝ E] [T2Space S] [CompactSpace S] [SecondCountableTopology S]
    [T2Space G] [SecondCountableTopology G] [T2Space P] [SecondCountableTopology P]
    (hg : ComplexSemisimple H e) (surface : Oriented D) (h : Principal A D H)
    (hT : IsOpen T.region) {q : T.Pts → Joint F A c H e}
    (hc : Marking T D (fun t => c (q t).1))
    (hs : ChartsJoint T D (fun t => c (q t).1))
    (hol : CurveHol T (fun t => c (q t).1))
    (L : α → Curve (Coord T.dim) D)
    (hl : Realizes (T := T) L (fun t => c (q t).1))
    (hq : Marked.represents (D := T) (X := fun _ => S) F (fun _ => A)
      (fun t => c (q t).1) H e (fun t => (q t).2.val))

include hg surface h hT hc hs hol hl hq

/-- A coordinate readout matching the real differential on the joint
quotient gives a chart plot. Thus every invariant test, with any
reduced auxiliary parameter, is holomorphic after parameter pullback.
No common chart for all parameters is required. -/
theorem classifying_chart_plot {M : Type*} {r : Plots M}
    (j : Joint F A c H e → M)
    (charts : ∀ t : T.Pts, ∃ (W : Set (Joint F A c H e)) (C : GeometricChart r)
        (f : Joint F A c H e → Coord C.D.dim), q t ∈ W ∧ ComplexFunction W f ∧
        ∀ y ∈ W, ∃ z : C.D.Pts, z.val = f y ∧ C.c z = j y) :
    ChartPlot r T (j ∘ q) ∧ Saturated r T (j ∘ q) := by
  classical
  suffices hp : ChartPlot r T (j ∘ q) from ⟨hp,hp.saturated⟩
  intro x
  obtain ⟨W,C,f,hw,hf,he⟩ := charts x
  let U := q ⁻¹' W
  have hu : IsOpen U := classifying_open hg surface h hT hc hs hol L hl hq hf.1
  let B := paramPart T U hu
  let p : B.Pts → T.Pts := pin T U hu
  have hp (y : B.Pts) : q (p y) ∈ W := by
    obtain ⟨t,ht,hy⟩ := y.property
    have hpy : p y = t := Subtype.ext hy.symm
    rw [hpy]
    exact ht
  have ph : ParamHol B T p := by
    constructor
    · have hc' : Continuous (fun y : B.Pts => y.val) := continuous_subtype_val
      exact hc'.subtype_mk (fun y => (p y).property)
    · intro y
      exact ⟨id,Eventually.of_forall (fun _ => differentiableAt_id),
        Eventually.of_forall (fun _ => rfl)⟩
  choose a ea ha using fun y : B.Pts => he _ (hp y)
  refine ⟨U,hu,hw,C,a,?_,ha⟩
  let u := fun y => if y ∈ W then some (f y) else none
  have he' : PartialHol T (u ∘ q) := by
    apply classifying_partial hg surface h hT hc hs hol L hl hq
    intro y d hy
    have hy' : y ∈ W := by
      by_contra hn
      simp [u,hn] at hy
    exact ⟨W,f,hy',hf,fun z hz => ite_eq_left hz⟩
  have hd (y : B.Pts) : ParamAt B (fun z => (a z).val) y := by
    have ey : (u ∘ q) (p y) = some (f (q (p y))) := ite_eq_left (hp y)
    obtain ⟨g,dg,eg⟩ := he'.precomp ph y _ ey
    refine ⟨g,dg,?_⟩
    filter_upwards [eg] with z hz
    have ez : (u ∘ q) (p z) = some (f (q (p z))) := ite_eq_left (hp z)
    exact (Option.some.inj (hz.symm.trans ez)).trans (ea z).symm
  have hcont : Continuous (fun z : B.Pts => (a z).val) := by
    apply continuous_iff_continuousAt.mpr
    intro y
    obtain ⟨g,dg,eg⟩ := hd y
    have cg : ContinuousAt (fun z : B.Pts => g z.val) y :=
      dg.self_of_nhds.continuousAt.comp continuous_subtype_val.continuousAt
    exact cg.congr eg
  exact ⟨hcont.subtype_mk (fun z => (a z).property),hd⟩

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.JointReal
end
