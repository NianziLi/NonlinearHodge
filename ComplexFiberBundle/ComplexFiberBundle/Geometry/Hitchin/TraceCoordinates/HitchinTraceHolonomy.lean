import ComplexFiberBundle.Geometry.Hitchin.TraceCoordinates.HitchinTraceChart
import ComplexFiberBundle.Geometry.Hitchin.Variation.HitchinAnalyticHolonomy

/-! # Analytic trace coordinates of relative surface monodromy -/

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace NonlinearHodge.PaperGeometry.RelativeHolonomy

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {g : ℕ}

local notation "Mat" => Matrix ι ι ℂ
local notation "H" => determinantOneMatrixUnits ι
local notation "Rep" => RepresentedSurface g H
local notation "Gen" => Fin g × Bool
local notation "Orbit" => MulAction.orbitRel.Quotient H Rep

variable {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {x : P} {connection : P → E} (hConnection : AnalyticAt ℝ connection x)
  (family : P → RepresentedSurface g (determinantOneMatrixUnits ι))
  (loops : (Fin g × Bool) → List (E →L[ℝ] C(Time, Matrix ι ι ℂ)))
  (framing : (representedSurface_matrices ∘ family) =ᶠ[𝓝 x]
    fun t j => pathTransport ((loops j).map fun restrict => restrict (connection t)))

include hConnection framing

/-- In a fixed framing, analytic dependence of a connection gives
analytic dependence of the generator matrices of its monodromy. -/
theorem analyticAt_representedSurface_matrices_of_framedTransport :
    AnalyticAt ℝ (representedSurface_matrices ∘ family) x := by
  have h : AnalyticAt ℝ
      (fun (t : P) (j : Gen) => pathTransport ((loops j).map fun restrict => restrict (connection t))) x := by
    apply ContDiffAt.analyticAt
    apply contDiffAt_pi.mpr
    intro j
    exact (analyticAt_pathTransport_of_connection hConnection (loops j)).contDiffAt
  exact h.congr framing.symm

/-- The finite trace table of the actual monodromy orbit varies
real-analytically with an analytic family of framed flat connections. -/
theorem analyticAt_representedSurface_traceTable_of_framedTransport {K : Type*}
    [Fintype K] [DecidableEq K] (word : K → FreeMonoid Gen) :
    AnalyticAt ℝ (fun t => representedSurface_traceTable word
      (HitchinSlice.orbitMk (G := H) (family t))) x := by
  have analyticTuple := analyticAt_representedSurface_matrices_of_framedTransport
    hConnection family loops framing
  have analyticTable : AnalyticAt ℝ (wordTraceData word)
      ((representedSurface_matrices ∘ family) x) :=
    (contDiff_wordTraceData (ι := ι) word).contDiffAt.analyticAt.restrictScalars
  have h := AnalyticAt.comp (f := representedSurface_matrices ∘ family)
    (g := wordTraceData word) analyticTable analyticTuple
  simpa only [Function.comp_apply,representedSurface_traceTable_orbitMk] using! h

/-- For an orbit chart defined by projecting finitely many traces,
framed analytic transport proves analytic dependence in the chart.
The chart identity is only required on its open domain. -/
theorem analyticAt_projectedSurfaceOrbitChart_of_framedTransport
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {k : ℕ}
    (word : Fin k → FreeMonoid Gen) (project : (Fin k → ℂ) →L[ℝ] V)
    (c : OpenPartialHomeomorph Orbit V)
    (chartEq : ∀ q ∈ c.source, c q = project (fun i => representedSurface_traceWord H (word i) q))
    (atChart : HitchinSlice.orbitMk (G := H) (family x) ∈ c.source) :
    AnalyticAt ℝ (fun t => c (HitchinSlice.orbitMk (G := H) (family t))) x := by
  let orbit (t : P) := HitchinSlice.orbitMk (G := H) (family t)
  let matrices := representedSurface_matrices ∘ family
  have analyticTuple : AnalyticAt ℝ matrices x :=
    analyticAt_representedSurface_matrices_of_framedTransport hConnection family loops framing
  have analyticTrace : AnalyticAt ℝ (matrixTraceCoordinates word) (matrices x) :=
    (contDiff_complex_matrixTraceCoordinates (ι := ι) word).contDiffAt.analyticAt.restrictScalars
  have analyticCoordinates : AnalyticAt ℝ (fun t => matrixTraceCoordinates word (matrices t)) x :=
    AnalyticAt.comp (f := matrices) (g := matrixTraceCoordinates word) analyticTrace analyticTuple
  have analyticProjected : AnalyticAt ℝ (fun t => project (matrixTraceCoordinates word (matrices t))) x :=
    AnalyticAt.comp (g := project) project.contDiff.contDiffAt.analyticAt analyticCoordinates
  have near : ∀ᶠ t in 𝓝 x, orbit t ∈ c.source := by
    have cont : ContinuousAt orbit x := HitchinSlice.continuous_orbitMk.continuousAt.comp
      (continuousAt_of_representedSurface_matrices family analyticTuple.continuousAt)
    exact cont.eventually (c.open_source.mem_nhds atChart)
  apply analyticProjected.congr
  filter_upwards [near] with t ht
  exact (chartEq (orbit t) ht).symm

omit framing

section Irreducible

variable [Nonempty ι]



/-- The relative holonomy of an analytic family of connections is
real-analytic in an actual orbit chart at an irreducible base point.
The only framing input identifies translation along the generators
with the matrix entries of the monodromy. -/
theorem exists_analytic_surfaceOrbitChart_of_framedTransport
    (ρ : P → Weil.SurfaceGroup g →* H)
    (irreducible : ∀ S : Submodule ℂ (ι → ℂ),
      (∀ j v, v ∈ S → (((ρ x) (PresentedGroup.of j)).val : Mat).mulVec v ∈ S) →
      S = ⊥ ∨ S = ⊤)
    (frame : (fun t => representedSurface_matrices (representedSurfacePoint (ρ t))) =ᶠ[𝓝 x]
      fun t j => pathTransport ((loops j).map fun A => A (connection t))) :
    let K := (surfaceRelationCLM H (tracelessMatrixLie (ι := ι)) matrixAdjoint_mem_traceless (ρ x)).ker
    let orbit (t : P) := HitchinSlice.orbitMk (G := H) (representedSurfacePoint (ρ t))
    ∃ S : Submodule ℝ K, ∃ c : OpenPartialHomeomorph Orbit S,
      orbit x ∈ c.source ∧ AnalyticAt ℝ (c ∘ orbit) x := by
  obtain ⟨S,k,word,project,c,atChart,chartEq,_,_⟩ :=
    irreducibleDeterminantOne_exists_traceOrbitChart (ρ x) irreducible
  exact ⟨S,c,atChart,analyticAt_projectedSurfaceOrbitChart_of_framedTransport
    hConnection (fun t => representedSurfacePoint (ρ t)) loops frame word project c chartEq atChart⟩

end Irreducible

end NonlinearHodge.PaperGeometry.RelativeHolonomy
