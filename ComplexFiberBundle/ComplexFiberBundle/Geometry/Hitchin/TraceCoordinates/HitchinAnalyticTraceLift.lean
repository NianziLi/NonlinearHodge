import ComplexFiberBundle.Geometry.Hitchin.TraceCoordinates.HitchinTraceTopology

/-! # A holomorphic local lift from a matrix character's trace table -/

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace NonlinearHodge.PaperGeometry.RelativeHolonomy

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 8
set_option backward.isDefEq.respectTransparency false

variable {ι J K : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [Fintype J] [Fintype K] [DecidableEq K] [Nonempty K]

local notation "Mat" => Matrix ι ι ℂ
local notation "Bilin" => Mat →L[ℂ] (Mat →L[ℂ] Mat)
local notation "TraceTable" =>
  (Matrix K K ℂ × (K → K → K → ℂ)) × (J → K → ℂ)

set_option maxHeartbeats 3100000 in
/-- A word basis at a reference tuple gives a holomorphic matrix-valued
lift on a neighborhood in the ambient space of trace tables. When a
nearby table comes from an actual tuple, the lift is conjugate to it. -/
theorem exists_analytic_matrixTuple_lift_of_wordBasis
    (base : J → Mat) (b : Module.Basis K ℂ Mat) (word : K → FreeMonoid J)
    (words : ∀ k, b k = matrixWordValue base (word k)) :
    ∃ lift : TraceTable → J → Mat,
      lift (wordTraceData word base) = base ∧
      AnalyticAt ℂ lift (wordTraceData word base) ∧
      ∀ᶠ d in 𝓝 (wordTraceData word base), ∀ u : J → Mat,
        wordTraceData word u = d → ∃ a : Matˣ, ∀ j, u j =
          (a : Mat) * lift d j * (↑a⁻¹ : Mat) := by
  let ref : TraceTable := wordTraceData word base
  let ordinary := ContinuousLinearMap.mul ℂ Mat
  let mult (d : TraceTable) : Bilin := reconstructBilinearMultiplication b d.1.1 d.1.2
  let delta (d : TraceTable) : Bilin := mult d - ordinary
  let gen (d : TraceTable) (j : J) : Mat := reconstructMatrixFromTraces b d.1.1 (d.2 j)
  have gramEq : ref.1.1 = wordTraceGram b := by
    change wordTraceGram (matrixWordValue base ∘ word) = _
    rw [show (matrixWordValue base ∘ word) = (b : K → Mat) from funext fun k => (words k).symm]
  have nz : ref.1.1.det ≠ 0 := by rw [gramEq]; exact wordTraceGram_det_ne_zero b
  obtain ⟨mult0,gen0⟩ := wordTraceData_reconstructs_reference b word base words
  have zero : delta ref = 0 := sub_eq_zero.mpr mult0
  let recoverProduct (q : Matrix K K ℂ × (K → K → K → ℂ)) : Bilin :=
    reconstructBilinearMultiplication b q.1 q.2
  have productAt : AnalyticAt ℂ recoverProduct ref.1 :=
    analyticAt_reconstructBilinearMultiplication b ref.1.1 ref.1.2 nz
  have smoothMult : ContDiffAt ℂ ω mult ref :=
    ContDiffAt.comp (f := Prod.fst) (g := recoverProduct) ref productAt.contDiffAt contDiffAt_fst
  have smoothDelta : ContDiffAt ℂ ω delta ref := smoothMult.sub contDiffAt_const
  have smoothGen (j : J) : ContDiffAt ℂ ω (fun d => gen d j) ref := by
    let input (d : TraceTable) : Matrix K K ℂ × (K → ℂ) := (d.1.1,d.2 j)
    have inputAt : ContDiffAt ℂ ω input ref := by
      let eval := ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : J => K → ℂ) j
      exact (contDiffAt_fst.comp ref contDiffAt_fst).prodMk
        (eval.contDiff.contDiffAt.comp ref contDiffAt_snd)
    let recover (q : Matrix K K ℂ × (K → ℂ)) : Mat :=
      reconstructMatrixFromTraces b q.1 q.2
    have recAt : AnalyticAt ℂ recover (input ref) :=
      analyticAt_reconstructMatrixFromTraces b ref.1.1 (ref.2 j) nz
    exact recAt.contDiffAt.comp ref inputAt
  obtain ⟨repr,repr0,reprAnalytic,near⟩ :=
    exists_analytic_matrix_normalization (Classical.choice ‹Nonempty ι›)
  let lift (d : TraceTable) (j : J) : Mat := repr (delta d) (gen d j)
  have atRef (j : J) : gen ref j = base j := gen0 j
  refine ⟨lift,funext fun j => ?_,?_ ,?_⟩
  · change repr (delta ref) (gen ref j) = base j
    rw [zero,repr0,atRef]
  · apply ContDiffAt.analyticAt
    apply contDiffAt_pi.mpr
    intro j
    have h : ContDiffAt ℂ ω (fun q : Bilin × Mat => repr q.1 q.2) (delta ref,gen ref j) := by
      rw [zero,atRef]
      exact (reprAnalytic (base j)).contDiffAt
    exact h.comp ref (smoothDelta.prodMk (smoothGen j))
  · have gramNear : ∀ᶠ d in 𝓝 ref, d.1.1.det ≠ 0 := by
      have cont : Continuous (fun d : TraceTable => d.1.1.det) :=
        (continuous_fst.comp continuous_fst).matrix_det
      exact cont.continuousAt.eventually (isOpen_ne.mem_nhds nz)
    have deltaNear : Tendsto delta (𝓝 ref) (𝓝 0) := by
      rw [← zero]
      exact smoothDelta.continuousAt
    filter_upwards [gramNear,deltaNear.eventually near] with d hd hnorm u hEq
    subst d
    let eval := wordFrameEvaluation b (matrixWordValue u ∘ word) hd
    obtain ⟨hm,hg⟩ := wordTraceData_reconstructs b word u hd
    have sum (d : TraceTable) : ordinary + delta d = mult d := by
      change ordinary + (mult d - ordinary) = _
      abel
    have respects (a c : Mat) :
        eval ((ordinary + delta (wordTraceData word u)) a c) = eval a * eval c := by
      rw [sum]
      exact hm a c
    obtain ⟨a,ha⟩ := hnorm eval respects
    exact ⟨a,fun j => (hg j).symm.trans (ha (gen (wordTraceData word u) j))⟩

/-- A holomorphic conjugation invariant of matrix tuples factors
holomorphically through the reference trace table. -/
theorem exists_analytic_descent_of_wordBasis
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (base : J → Mat) (b : Module.Basis K ℂ Mat) (word : K → FreeMonoid J)
    (words : ∀ k, b k = matrixWordValue base (word k))
    (invariant : (J → Mat) → E) (hAnalytic : AnalyticAt ℂ invariant base)
    (hInvariant : ∀ (a : Matˣ) (u : J → Mat),
      invariant (fun j => (a : Mat) * u j * (↑a⁻¹ : Mat)) = invariant u) :
    ∃ descend : TraceTable → E,
      descend (wordTraceData word base) = invariant base ∧
      AnalyticAt ℂ descend (wordTraceData word base) ∧
      ∀ᶠ d in 𝓝 (wordTraceData word base), ∀ u : J → Mat,
        wordTraceData word u = d → descend d = invariant u := by
  obtain ⟨lift,hBase,hLift,hConjugate⟩ :=
    exists_analytic_matrixTuple_lift_of_wordBasis base b word words
  have h : AnalyticAt ℂ invariant (lift (wordTraceData word base)) := hBase.symm ▸ hAnalytic
  refine ⟨invariant ∘ lift,congrArg invariant hBase,h.comp hLift,?_⟩
  filter_upwards [hConjugate] with d hd u hu
  obtain ⟨a,ha⟩ := hd u hu
  exact (hInvariant a (lift d)).symm.trans (congrArg invariant (funext ha)).symm

section Surface

variable {g : ℕ}

local notation "H" => determinantOneMatrixUnits ι
local notation "Gen" => Fin g × Bool
local notation "WordIndex" => Fin (Module.finrank ℂ Mat)
local notation "SurfaceTable" =>
  (Matrix WordIndex WordIndex ℂ × (WordIndex → WordIndex → WordIndex → ℂ)) × (Gen → WordIndex → ℂ)

/-- Holomorphic representatives of nearby irreducible surface
characters in finite trace coordinates. On realized trace tables the
lift satisfies the surface relation and represents the given orbit. -/
theorem exists_analytic_surfaceMatrix_lift_of_irreducible
    (base : RepresentedSurface g H)
    (irreducible : ∀ S : Submodule ℂ (ι → ℂ),
      (∀ j v, v ∈ S → ((base.val j).val : Mat).mulVec v ∈ S) → S = ⊥ ∨ S = ⊤) :
    let matrices (z : RepresentedSurface g H) (j : Gen) : Mat := (z.val j).val
    ∃ word : WordIndex → FreeMonoid Gen, ∃ lift : SurfaceTable → Gen → Mat,
      lift (wordTraceData word (matrices base)) = matrices base ∧
      AnalyticAt ℂ lift (wordTraceData word (matrices base)) ∧
      ∀ᶠ d in 𝓝 (wordTraceData word (matrices base)), ∀ u : RepresentedSurface g H,
        wordTraceData word (matrices u) = d →
        ∃ z : RepresentedSurface g H, matrices z = lift d ∧
          HitchinSlice.orbitMk (G := H) z = HitchinSlice.orbitMk u := by
  let matrices (z : RepresentedSurface g H) (j : Gen) : Mat := (z.val j).val
  obtain ⟨b,word,words⟩ := exists_matrixWordBasis (matrices base) irreducible
  haveI : Nonempty WordIndex := Fin.pos_iff_nonempty.mp Module.finrank_pos
  obtain ⟨lift,atBase,analytic,near⟩ :=
    exists_analytic_matrixTuple_lift_of_wordBasis (matrices base) b word words
  refine ⟨word,lift,atBase,analytic,?_⟩
  filter_upwards [near] with d hd u hu
  obtain ⟨a,ha⟩ := hd (matrices u) hu
  obtain ⟨z,values,sameOrbit⟩ := exists_representedSurface_of_conjugateTuple u (lift d) a ha
  exact ⟨z, funext values, sameOrbit⟩

end Surface

end NonlinearHodge.PaperGeometry.RelativeHolonomy
