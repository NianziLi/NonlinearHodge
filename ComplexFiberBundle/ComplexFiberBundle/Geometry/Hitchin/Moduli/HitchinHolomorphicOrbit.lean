import ComplexFiberBundle.Geometry.Hitchin.Moduli.HitchinManifoldOrbit

/-! # Holomorphic transitions for regular gauge slices -/

noncomputable section

set_option quotPrecheck false

open Filter Set
open scoped Manifold Topology ContDiff

namespace NonlinearHodge.PaperGeometry.HitchinSlice

variable {Q E U V : Type*} [Group Q]
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup U] [NormedSpace ℂ U]
  [NormedAddCommGroup V] [NormedSpace ℂ V]
  {solution : E → Prop} [MulAction Q (Subtype solution)]

local notation "Orbit" => MulAction.orbitRel.Quotient Q (Subtype solution)
local notation "mk" => orbitMk (G := Q) (X := Subtype solution)

/-- A quotient chart with a slice representative and a label on ambient
configurations. The label represents the chart on solutions near the
slice. -/
structure RegularOrbitChart (n : WithTop ℕ∞) (Q : Type*) [Group Q]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (solution : E → Prop) [MulAction Q (Subtype solution)]
    (U : Type*) [NormedAddCommGroup U] [NormedSpace ℂ U] where
  chart : OpenPartialHomeomorph (MulAction.orbitRel.Quotient Q (Subtype solution)) U
  lift : U → Subtype solution
  label : E → U
  represents (u : U) : u ∈ chart.target → orbitMk (G := Q) (lift u) = chart.symm u
  lift_smooth (u : U) : u ∈ chart.target → ContDiffAt ℂ n (Subtype.val ∘ lift) u
  label_smooth (u : U) : u ∈ chart.target → ContDiffAt ℂ n label (lift u : E)
  label_germ (u : U) : u ∈ chart.target →
    ∀ᶠ z in 𝓝 (lift u), chart (orbitMk (G := Q) z) = label (z : E)

variable {n : WithTop ℕ∞}

/-- Regard a chart in a normed space as a chart on its standard
configuration manifold. -/
def RegularOrbitChart.toManifold (P : RegularOrbitChart n Q solution U) :
    ManifoldOrbitChart (E := E) n Q solution U where
  chart := P.chart
  lift := P.lift
  label := P.label
  represents := P.represents
  lift_smooth u hu := (P.lift_smooth u hu).contMDiffAt
  label_smooth u hu := (P.label_smooth u hu).contMDiffAt
  label_germ := P.label_germ

/-- Specialize a configuration-manifold chart to a normed space. -/
def ManifoldOrbitChart.toNormed (P : ManifoldOrbitChart (E := E) n Q solution U) :
    RegularOrbitChart n Q solution U where
  chart := P.chart
  lift := P.lift
  label := P.label
  represents := P.represents
  lift_smooth u hu := (P.lift_smooth u hu).contDiffAt
  label_smooth u hu := (P.label_smooth u hu).contDiffAt
  label_germ := P.label_germ

variable
  (P : RegularOrbitChart n Q solution U) (P' : RegularOrbitChart n Q solution V)
  (act : Q → E → E)
  (acts : ∀ g (z : Subtype solution), (g • z : Subtype solution).val = act g z)
  (hol : ∀ g x, ContDiffAt ℂ n (act g) x)

include acts hol in
/-- A single transporter at the point of overlap gives a formula on a
neighborhood. Its variation with the point is unnecessary. -/
theorem RegularOrbitChart.transition_contDiffAt {u : U} (hu : u ∈ P.chart.target)
    (hov : P.chart.symm u ∈ P'.chart.source) :
    ContDiffAt ℂ n (P'.chart ∘ P.chart.symm) u :=
  P.toManifold.transition_contDiffAt P'.toManifold act acts
    (fun g x => (hol g x).contMDiffAt) hu hov

/-- The charts of a covering family use the quotient topology. -/
def regularOrbitChartedSpace
    (charts : Orbit → RegularOrbitChart n Q solution U)
    (cover : ∀ q, q ∈ (charts q).chart.source) :
    ChartedSpace U Orbit :=
  manifoldOrbitChartedSpace (fun q => (charts q).toManifold) cover

include acts hol in
/-- A covering family of regular slices gives the complex structure on
the orbit quotient. -/
theorem regularOrbit_isManifold
    (charts : Orbit → RegularOrbitChart n Q solution U)
    (cover : ∀ q, q ∈ (charts q).chart.source) :
    letI := regularOrbitChartedSpace charts cover
    IsManifold 𝓘(ℂ,U) n Orbit :=
  manifoldOrbit_isManifold act acts (fun g x => (hol g x).contMDiffAt)
    (fun q => (charts q).toManifold) cover

section OfSolutionProduct

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
  [TopologicalSpace Q] [ProperSMul Q (Subtype solution)]

/-- Shrink the topological orbit chart to a slice window on which both
maps are holomorphic and the ambient label describes the quotient on a
neighborhood of every point of the slice. -/
theorem SolutionProduct.exists_holomorphic_orbit_chart
    {act₀ : G × E → E} {x : E} {tangent : U →L[ℂ] E}
    (P : SolutionProduct n act₀ solution x tangent) (hx : solution x)
    (hn : 2 ≤ n) (hne : n ≠ ∞)
    (groupChart : OpenPartialHomeomorph Q G) (one_mem : (1 : Q) ∈ groupChart.source)
    (chart_one : groupChart 1 = 0)
    (identity : ∀ z, act₀ (0,z) = z)
    (compatible : ∀ a ∈ groupChart.target, ∀ z : Subtype solution,
      (groupChart.symm a • z : Subtype solution).val = act₀ (a,(z : E)))
    (freeAt : ∀ g : Q, g • (⟨x,hx⟩ : Subtype solution) = ⟨x,hx⟩ → g = 1) :
    ∃ C : RegularOrbitChart n Q solution U, mk ⟨x,hx⟩ ∈ C.chart.source := by
  let x₀ : Subtype solution := ⟨x,hx⟩
  let P₂ : SolutionProduct 2 act₀ solution x tangent :=
    { P with coordinates_smooth := P.coordinates_smooth.of_le hn
             section_smooth := P.section_smooth.of_le hn }
  obtain ⟨chart,hchart⟩ := (P₂.toTopologicalGerm (by norm_num)).exists_manifold_orbit_chart hx
    ((P.section_smooth.eventually hne).mono fun _ hu => hu.contMDiffAt)
    ((P.coordinates_smooth.eventually hne).mono fun _ hz => hz.snd.contMDiffAt)
    groupChart one_mem chart_one identity compatible freeAt
  exact ⟨chart.toNormed,hchart⟩

include acts hol in
/-- A proper free action with holomorphic local solution products has a
complex atlas on its orbit quotient in the existing quotient topology. -/
theorem exists_regularOrbit_isManifold
    (act₀ : G × E → E) (tangent : Subtype solution → U →L[ℂ] E)
    (products : ∀ x : Subtype solution, SolutionProduct n act₀ solution x.val (tangent x))
    (hn : 2 ≤ n) (hne : n ≠ ∞)
    (groupChart : OpenPartialHomeomorph Q G) (one_mem : (1 : Q) ∈ groupChart.source)
    (chart_one : groupChart 1 = 0)
    (identity : ∀ z, act₀ (0,z) = z)
    (compatible : ∀ a ∈ groupChart.target, ∀ z : Subtype solution,
      (groupChart.symm a • z : Subtype solution).val = act₀ (a,(z : E)))
    (free : ∀ (x : Subtype solution) (g : Q), g • x = x → g = 1) :
    ∃ charts : Orbit → RegularOrbitChart n Q solution U,
      ∃ cover : ∀ q, q ∈ (charts q).chart.source,
        letI := regularOrbitChartedSpace charts cover
        IsManifold 𝓘(ℂ,U) n Orbit := by
  have locally : ∀ q : Orbit, ∃ C : RegularOrbitChart n Q solution U, q ∈ C.chart.source := by
    intro q
    induction q using Quotient.inductionOn with
    | _ x =>
      exact (products x).exists_holomorphic_orbit_chart x.property hn hne
        groupChart one_mem chart_one identity compatible (free x)
  choose charts cover using locally
  exact ⟨charts,cover,regularOrbit_isManifold act acts hol charts cover⟩

end OfSolutionProduct

end NonlinearHodge.PaperGeometry.HitchinSlice
