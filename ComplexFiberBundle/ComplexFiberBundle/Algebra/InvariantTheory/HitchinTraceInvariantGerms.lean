import ComplexFiberBundle.Geometry.Hitchin.TraceCoordinates.HitchinTraceChart

/-! # Holomorphic germs on the finite trace models -/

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
local notation "WordIndex" => Fin (Module.finrank ℂ Mat)
local notation "SurfaceTable" => WordTraceTable WordIndex Gen

/-- The existence of a holomorphic ambient extension of the pullback
of a function on orbits is independent of the chosen representative. -/
theorem exists_analytic_representationExtension_of_sameOrbit
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (f : Orbit → V) {x y : Rep}
    (same : HitchinSlice.orbitMk (G := H) x = HitchinSlice.orbitMk (G := H) y)
    (h : ∃ F : (Gen → Mat) → V, AnalyticAt ℂ F (representedSurface_matrices x) ∧
      f ∘ HitchinSlice.orbitMk (G := H) =ᶠ[𝓝 x] F ∘ representedSurface_matrices) :
    ∃ F : (Gen → Mat) → V, AnalyticAt ℂ F (representedSurface_matrices y) ∧
      f ∘ HitchinSlice.orbitMk (G := H) =ᶠ[𝓝 y] F ∘ representedSurface_matrices := by
  obtain ⟨F,analytic,eq⟩ := h
  have related : MulAction.orbitRel H Rep x y := Quotient.exact same
  obtain ⟨a,ha⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp related)
  let conjugate (u : Gen → Mat) (j : Gen) : Mat :=
    (a.val : Mat) * u j * (↑a.val⁻¹ : Mat)
  have formula (z : Rep) : representedSurface_matrices (a • z) =
      conjugate (representedSurface_matrices z) := rfl
  have conjugateAnalytic : AnalyticAt ℂ conjugate (representedSurface_matrices y) := by
    apply ContDiffAt.analyticAt
    apply contDiffAt_pi.mpr
    intro j
    have evaluation : ContDiffAt ℂ ω (fun u : Gen → Mat => u j) (representedSurface_matrices y) :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Gen => Mat) j).contDiff.contDiffAt
    exact (contDiffAt_const.mul evaluation).mul contDiffAt_const
  have hBase : conjugate (representedSurface_matrices y) = representedSurface_matrices x :=
    (formula y).symm.trans (congrArg representedSurface_matrices ha)
  have atConjugate : AnalyticAt ℂ F (conjugate (representedSurface_matrices y)) := hBase.symm ▸ analytic
  refine ⟨F ∘ conjugate,atConjugate.comp conjugateAnalytic,?_⟩
  have lim : Tendsto (fun z : Rep => a • z) (𝓝 y) (𝓝 x) := by
    rw [← ha]
    letI : ContinuousSMul H Rep := representedSurfaceContinuousSMul g H
    exact (show Continuous (fun z : Rep => a • z) from continuous_const_smul a).tendsto y
  filter_upwards [lim.eventually eq] with z hz
  have orbit_eq := HitchinSlice.orbitMk_eq_of_smul (G := H) (g := a) (y := z) rfl
  simpa only [Function.comp_apply,formula,orbit_eq] using hz

namespace SurfaceTraceChart

set_option maxHeartbeats 2200000 in
/-- A germ of a function on the orbit quotient extends holomorphically
from the finite trace image if and only if its pullback extends
holomorphically from the representation space at the lifted point.
The pullback is taken along the actual orbit map. -/
theorem exists_analytic_traceExtension_iff_representationExtension
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (C : SurfaceTraceChart ι g) (f : Orbit → V) (q : C.source) :
    let d := C.coordinates q
    let z := C.liftedRep d
    (∃ G : SurfaceTable → V, AnalyticAt ℂ G d.val ∧
      f =ᶠ[𝓝 q.val] G ∘ representedSurface_traceTable C.word) ↔
    (∃ F : (Gen → Mat) → V, AnalyticAt ℂ F (representedSurface_matrices z) ∧
      f ∘ HitchinSlice.orbitMk (G := H) =ᶠ[𝓝 z] F ∘ representedSurface_matrices) := by
  let d := C.coordinates q
  let z := C.liftedRep d
  have orbit_z : HitchinSlice.orbitMk (G := H) z = q.val :=
    congrArg Subtype.val (C.orbitOfCoordinates_coordinates q)
  have table_z := C.trace_liftedRep d
  constructor
  · rintro ⟨G,analytic,eq⟩
    have tableBase : wordTraceData C.word (representedSurface_matrices z) = d.val := by
      simpa only [representedSurface_traceTable_orbitMk,z] using table_z
    have analytic' : AnalyticAt ℂ G (wordTraceData C.word (representedSurface_matrices z)) :=
      tableBase.symm ▸ analytic
    have comp := AnalyticAt.comp (g := G) (f := wordTraceData C.word) analytic'
      (contDiff_wordTraceData (ι := ι) C.word).contDiffAt.analyticAt
    refine ⟨G ∘ wordTraceData C.word,comp,?_⟩
    have lim : Tendsto (HitchinSlice.orbitMk (G := H)) (𝓝 z) (𝓝 q.val) := by
      rw [← orbit_z]
      exact HitchinSlice.continuous_orbitMk.continuousAt
    simpa only [Function.comp_apply,representedSurface_traceTable_orbitMk] using! lim.eventually eq
  · rintro ⟨F,analytic,eq⟩
    have atLift : AnalyticAt ℂ F (C.lift d.val) :=
      (C.matrices_liftedRep d) ▸ analytic
    have comp := AnalyticAt.comp (f := C.lift) (g := F) atLift (C.lift_analytic d.val d.property.1)
    refine ⟨F ∘ C.lift,comp,?_⟩
    have lim : Tendsto (C.liftedRep ∘ C.coordinates) (𝓝 q) (𝓝 z) :=
      (C.continuous_liftedRep.comp C.continuous_coordinates).continuousAt
    have h : ∀ᶠ p : C.source in 𝓝 q,
        f p.val = F (C.lift (representedSurface_traceTable C.word p.val)) := by
      filter_upwards [lim.eventually eq] with p hp
      have hOrbit : HitchinSlice.orbitMk (G := H) (C.liftedRep (C.coordinates p)) = p.val :=
        congrArg Subtype.val (C.orbitOfCoordinates_coordinates p)
      change f (HitchinSlice.orbitMk (G := H) (C.liftedRep (C.coordinates p))) =
        F (representedSurface_matrices (C.liftedRep (C.coordinates p))) at hp
      rw [hOrbit,C.matrices_liftedRep] at hp
      exact hp
    have h' := (eventually_nhds_subtype_iff C.source q
      (fun p => f p = F (C.lift (representedSurface_traceTable C.word p)))).mp h
    simpa only [nhdsWithin_eq_nhds.mpr (C.isOpen_source.mem_nhds q.property)] using! h'

/-- A holomorphic germ in a trace chart can be tested on the pullback
to the representation space at any representative of the orbit. -/
theorem exists_analytic_traceExtension_iff_representationExtension_at_orbit
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (C : SurfaceTraceChart ι g) (f : Orbit → V) (x : Rep)
    (hx : HitchinSlice.orbitMk (G := H) x ∈ C.source) :
    (∃ G : SurfaceTable → V,
      AnalyticAt ℂ G (representedSurface_traceTable C.word (HitchinSlice.orbitMk (G := H) x)) ∧
      f =ᶠ[𝓝 (HitchinSlice.orbitMk (G := H) x)] G ∘ representedSurface_traceTable C.word) ↔
    (∃ F : (Gen → Mat) → V, AnalyticAt ℂ F (representedSurface_matrices x) ∧
      f ∘ HitchinSlice.orbitMk (G := H) =ᶠ[𝓝 x] F ∘ representedSurface_matrices) := by
  let q : C.source := ⟨HitchinSlice.orbitMk (G := H) x,hx⟩
  have same : HitchinSlice.orbitMk (G := H) (C.liftedRep (C.coordinates q)) =
      HitchinSlice.orbitMk (G := H) x :=
    congrArg Subtype.val (C.orbitOfCoordinates_coordinates q)
  exact (C.exists_analytic_traceExtension_iff_representationExtension f q).trans
    ⟨exists_analytic_representationExtension_of_sameOrbit f same,
      exists_analytic_representationExtension_of_sameOrbit f same.symm⟩

end SurfaceTraceChart

end NonlinearHodge.PaperGeometry.RelativeHolonomy
