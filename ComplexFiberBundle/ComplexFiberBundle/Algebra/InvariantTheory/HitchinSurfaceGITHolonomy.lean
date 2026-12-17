import ComplexFiberBundle.Algebra.InvariantTheory.HitchinSurfaceGITTopology
import ComplexFiberBundle.Geometry.Hitchin.TraceCoordinates.HitchinTraceHolonomy

/-! # Real-analytic monodromy in the determinant-one GIT coordinates -/

noncomputable section

open Filter
open scoped ContDiff Topology

namespace NonlinearHodge.PaperGeometry.RelativeHolonomy

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [Fintype K] [DecidableEq K] [Nonempty K] {g : ℕ}

local notation "Mat" => Matrix ι ι ℂ
local notation "Gen" => Fin g × Bool
local notation "H" => determinantOneMatrixUnits ι
local notation "Rep" => RepresentedSurface g H

variable {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {x : P} {connection : P → E}

set_option maxHeartbeats 2400000 in
/-- Framed analytic transport gives real-analytic dependence in the
finite coordinates of the complex GIT spectrum on a word-frame open. -/
theorem analyticAt_surfaceInvariantPointValues_of_framedTransport
    (traceGeneration : MatrixTraceGenerationInput ι Gen)
    (restriction : SurfaceInvariantRestrictionInput ι g)
    (b : Module.Basis K ℂ Mat) (frame : K → FreeMonoid Gen)
    (family : P → FunctionPrincipalOpen (surfaceInvariantFrameDenominator ι g traceGeneration restriction frame))
    (loops : Gen → List (E →L[ℝ] C(Time, Mat)))
    (hConnection : AnalyticAt ℝ connection x)
    (framing : (fun t => representedSurface_matrices (family t).val) =ᶠ[𝓝 x]
      fun t j => pathTransport ((loops j).map fun restrict => restrict (connection t))) :
    AnalyticAt ℝ (fun t => surfaceTraceAlgebraPointValues b frame
      ((surfaceInvariantOpenPoint traceGeneration restriction frame (family t)).comp
        (surfaceLocalizedTraceInvariantAlgEquiv traceGeneration restriction frame).toAlgHom)) x := by
  let tuple (t : P) := representedSurface_matrices (family t).val
  have analyticTuple : AnalyticAt ℝ tuple x :=
    analyticAt_representedSurface_matrices_of_framedTransport
      hConnection (fun t => (family t).val) loops framing
  have tableEq (t : P) :
      surfaceTraceAlgebraPointValues b frame
        ((surfaceInvariantOpenPoint traceGeneration restriction frame (family t)).comp
          (surfaceLocalizedTraceInvariantAlgEquiv traceGeneration restriction frame).toAlgHom) =
        localizedTraceVariableValue (wordTraceData frame (tuple t)) := by
    rw [surfaceInvariantOpenPoint_comp_traceEquiv,surfaceTraceAlgebraPointValues_of_evaluation]
    exact congrArg localizedTraceVariableValue (representedSurface_traceTable_orbitMk frame _)
  simp only [tableEq]
  have nz : (wordTraceData frame (tuple x)).1.1.det ≠ 0 := by
    have h := (family x).property
    rwa [surfaceInvariantFrameDenominator_apply,representedSurface_traceTable_orbitMk] at h
  apply AnalyticAt.pi
  intro i
  simp only [localizedTraceVariableValue_eq_wordTrace]
  cases localizedTraceVariableWord frame i with
  | none =>
    have smooth : ContDiff ℂ ω (fun u : Gen → Mat => (wordTraceData frame u).1.1.det) :=
      (contDiff_complex_matrixDet (ι := K)).comp (contDiff_wordTraceData (ι := ι) frame).fst.fst
    exact ((smooth.contDiffAt.analyticAt.restrictScalars (𝕜 := ℝ)).comp analyticTuple).fun_inv nz
  | some w =>
    exact ((contDiff_complex_matrixWordTrace (ι := ι) w).contDiffAt.analyticAt.restrictScalars
      (𝕜 := ℝ)).comp analyticTuple

/-- In the same neighborhood, every localized regular invariant of
framed monodromy depends real-analytically on the connection parameter. -/
theorem analyticAt_surfaceInvariantOpenPoint_apply_of_framedTransport
    (traceGeneration : MatrixTraceGenerationInput ι Gen)
    (restriction : SurfaceInvariantRestrictionInput ι g)
    (b : Module.Basis K ℂ Mat) (frame : K → FreeMonoid Gen)
    (family : P → FunctionPrincipalOpen (surfaceInvariantFrameDenominator ι g traceGeneration restriction frame))
    (loops : Gen → List (E →L[ℝ] C(Time, Mat)))
    (hConnection : AnalyticAt ℝ connection x)
    (framing : (fun t => representedSurface_matrices (family t).val) =ᶠ[𝓝 x]
      fun t j => pathTransport ((loops j).map fun restrict => restrict (connection t)))
    (a : principalOpenFunctionAlgebra (surfaceInvariantFrameDenominator ι g traceGeneration restriction frame)) :
    AnalyticAt ℝ (fun t => surfaceInvariantOpenPoint traceGeneration restriction frame (family t) a) x := by
  let e := surfaceLocalizedTraceInvariantAlgEquiv traceGeneration restriction frame
  let coords := surfaceTraceTableGenerator b frame
  let point t := surfaceInvariantOpenPoint traceGeneration restriction frame (family t)
  have onto : Function.Surjective (MvPolynomial.aeval (R := ℂ) coords) :=
    aeval_functionAlgebraCoordinates_surjective _ coords
      (surfaceTracePrincipalOpen_eq_adjoin_traceTable b frame).symm
  obtain ⟨p,hp⟩ := onto (e.symm a)
  have eq t : MvPolynomial.aeval (fun i => point t (e (coords i))) p = point t a := by
    change MvPolynomial.aeval (fun i => ((point t).comp e.toAlgHom) (coords i)) p = point t a
    exact (MvPolynomial.comp_aeval_apply coords ((point t).comp e.toAlgHom) p).symm.trans
      (congrArg (point t) ((congrArg e hp).trans (e.apply_symm_apply a)))
  have analytic := analyticAt_surfaceInvariantPointValues_of_framedTransport traceGeneration restriction
    b frame family loops hConnection framing
  have poly := AnalyticAt.aeval_mvPolynomial (analyticAt_pi_iff.mp analytic) p
  change AnalyticAt ℝ (fun t => MvPolynomial.aeval (fun i => point t (e (coords i))) p) x at poly
  simpa only [eq] using poly

set_option maxHeartbeats 3000000 in
/-- At an irreducible monodromy, a word-frame GIT chart and its real-analytic
monodromy germ follow from an analytic family with fixed framed transport. -/
theorem exists_analytic_surfaceInvariantPoint_of_irreducible_framedTransport
    (traceGeneration : MatrixTraceGenerationInput ι Gen)
    (restriction : SurfaceInvariantRestrictionInput ι g)
    (family : P → Rep) (loops : Gen → List (E →L[ℝ] C(Time, Mat)))
    (hConnection : AnalyticAt ℝ connection x)
    (framing : (representedSurface_matrices ∘ family) =ᶠ[𝓝 x]
      fun t j => pathTransport ((loops j).map fun restrict => restrict (connection t)))
    (irreducible : ∀ S : Submodule ℂ (ι → ℂ),
      (∀ j v, v ∈ S → ((representedSurface_matrices (family x)) j).mulVec v ∈ S) →
      S = ⊥ ∨ S = ⊤) :
    let I := Fin (Module.finrank ℂ Mat)
    letI : Nonempty I := Fin.pos_iff_nonempty.mp Module.finrank_pos
    ∃ (b : Module.Basis I ℂ Mat) (frame : I → FreeMonoid Gen),
      (∀ k, b k = matrixWordValue (representedSurface_matrices (family x)) (frame k)) ∧
      ∃ z : P → FunctionPrincipalOpen (surfaceInvariantFrameDenominator ι g traceGeneration restriction frame),
        (fun t => (z t).val) =ᶠ[𝓝 x] family ∧
        AnalyticAt ℝ (fun t => surfaceTraceAlgebraPointValues b frame
          ((surfaceInvariantOpenPoint traceGeneration restriction frame (z t)).comp
            (surfaceLocalizedTraceInvariantAlgEquiv traceGeneration restriction frame).toAlgHom)) x := by
  classical
  let I := Fin (Module.finrank ℂ Mat)
  haveI : Nonempty I := Fin.pos_iff_nonempty.mp Module.finrank_pos
  obtain ⟨b,frame,words⟩ := exists_matrixWordBasis (representedSurface_matrices (family x)) irreducible
  let d := surfaceInvariantFrameDenominator ι g traceGeneration restriction frame
  have dz : d.val (family x) ≠ 0 := by
    change (surfaceInvariantFrameDenominator ι g traceGeneration restriction frame).val (family x) ≠ 0
    rw [surfaceInvariantFrameDenominator_apply,representedSurface_traceTable_orbitMk]
    change (wordTraceGram (matrixWordValue (representedSurface_matrices (family x)) ∘ frame)).det ≠ 0
    rw [show matrixWordValue (representedSurface_matrices (family x)) ∘ frame = (b : I → Mat)
      from funext fun k => (words k).symm]
    exact wordTraceGram_det_ne_zero b
  let base : FunctionPrincipalOpen d := ⟨family x,dz⟩
  let z (t : P) : FunctionPrincipalOpen d :=
    if h : d.val (family t) ≠ 0 then ⟨family t,h⟩ else base
  have continuousTuple := (analyticAt_representedSurface_matrices_of_framedTransport
    hConnection family loops framing).continuousAt
  have continuousDet : ContinuousAt (fun t => d.val (family t)) x := by
    have eq : (fun t => d.val (family t)) =
        fun t => (wordTraceData frame (representedSurface_matrices (family t))).1.1.det := by
      funext t
      rw [show d = surfaceInvariantFrameDenominator ι g traceGeneration restriction frame from rfl,
        surfaceInvariantFrameDenominator_apply,representedSurface_traceTable_orbitMk]
    rw [eq]
    exact ((contDiff_complex_matrixDet (ι := I)).continuous.comp
      (contDiff_wordTraceData (ι := ι) frame).fst.fst.continuous).continuousAt.comp continuousTuple
  have near : ∀ᶠ t in 𝓝 x, d.val (family t) ≠ 0 :=
    continuousDet.eventually (isOpen_ne.mem_nhds dz)
  have same : (fun t => (z t).val) =ᶠ[𝓝 x] family := by
    filter_upwards [near] with t ht
    simp only [z,dif_pos ht]
  have zFraming : (fun t => representedSurface_matrices (z t).val) =ᶠ[𝓝 x]
      fun t j => pathTransport ((loops j).map fun restrict => restrict (connection t)) :=
    (same.fun_comp representedSurface_matrices).trans framing
  exact ⟨b,frame,words,z,same,analyticAt_surfaceInvariantPointValues_of_framedTransport traceGeneration
    restriction b frame z loops hConnection zFraming⟩

end NonlinearHodge.PaperGeometry.RelativeHolonomy