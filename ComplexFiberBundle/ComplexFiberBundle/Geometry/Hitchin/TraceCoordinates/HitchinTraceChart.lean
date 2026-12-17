import ComplexFiberBundle.Geometry.Hitchin.TraceCoordinates.HitchinTraceSurfaceEquations

/-! # Finite trace charts on the determinant-one surface quotient -/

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

/-- The finite table descended to the actual conjugation quotient. -/
def representedSurface_traceTable {K : Type*} (word : K → FreeMonoid Gen)
    (q : Orbit) : WordTraceTable K Gen :=
  let tr := representedSurface_traceCharacter q
  ((Matrix.of fun i j => tr (word i * word j),
    fun i j k => tr (word k * (word i * word j))),
    fun j k => tr (word k * FreeMonoid.of j))

@[simp] theorem representedSurface_traceTable_orbitMk {K : Type*}
    (word : K → FreeMonoid Gen) (x : Rep) :
    representedSurface_traceTable word (HitchinSlice.orbitMk (G := H) x) =
      wordTraceData word (representedSurface_matrices x) := by
  apply Prod.ext
  · apply Prod.ext
    · ext i j
      simp only [representedSurface_traceTable,wordTraceData,wordTraceGram,Matrix.of_apply,
        Function.comp_apply,representedSurface_traceCharacter,representedSurface_traceWord_orbitMk,map_mul]
      rfl
    · rfl
  · rfl

theorem continuous_representedSurface_traceTable {K : Type*} (word : K → FreeMonoid Gen) :
    Continuous (representedSurface_traceTable (ι := ι) word) := by
  have tr (w : FreeMonoid Gen) : Continuous (fun q : Orbit => representedSurface_traceCharacter q w) :=
    (continuous_apply w).comp continuous_representedSurface_traceCharacter
  apply Continuous.prodMk
  · apply Continuous.prodMk
    · exact continuous_pi fun i => continuous_pi fun j => tr (word i * word j)
    · exact continuous_pi fun i => continuous_pi fun j => continuous_pi fun k => tr (word k * (word i * word j))
  · exact continuous_pi fun j => continuous_pi fun k => tr (word k * FreeMonoid.of j)

theorem injective_representedSurface_matrices :
    Function.Injective (representedSurface_matrices (g := g) (ι := ι)) := by
  intro x y h
  apply Subtype.ext
  funext j
  apply Subtype.ext
  apply Units.ext
  exact congrFun h j

/-- Continuity of a family of surface representations at a point can
be checked on its generator matrices. -/
theorem continuousAt_of_representedSurface_matrices
    {X : Type*} [TopologicalSpace X] (f : X → Rep) {x : X}
    (h : ContinuousAt (representedSurface_matrices ∘ f) x) : ContinuousAt f x := by
  refine tendsto_subtype_rng.2 ?_
  apply tendsto_pi_nhds.2
  intro j
  refine tendsto_subtype_rng.2 ?_
  apply Units.isOpenEmbedding_val.isEmbedding.tendsto_nhds_iff.mpr
  exact (continuous_apply j).continuousAt.tendsto.comp h.tendsto

theorem continuous_of_representedSurface_matrices
    {X : Type*} [TopologicalSpace X] (f : X → Rep)
    (h : Continuous (representedSurface_matrices ∘ f)) : Continuous f :=
  continuous_iff_continuousAt.mpr fun _ => continuousAt_of_representedSurface_matrices f h.continuousAt

variable (ι g) in
/-- A local chart of the actual orbit quotient by finite trace coordinates.
The ambient lift gives a matrix representative on the zero set of the equations. -/
structure SurfaceTraceChart where
  word : WordIndex → FreeMonoid Gen
  ambient : Set SurfaceTable
  open_ambient : IsOpen ambient
  lift : SurfaceTable → Gen → Mat
  equations : SurfaceTable → (Gen → ℂ) × Mat × SurfaceTable
  lift_analytic : AnalyticOnNhd ℂ lift ambient
  equations_analytic : AnalyticOnNhd ℂ equations ambient
  realized : ∀ d ∈ ambient, equations d = 0 ↔
    ∃ x : Rep, representedSurface_traceTable word (HitchinSlice.orbitMk (G := H) x) = d
  irreducible_orbit : ∀ q, representedSurface_traceTable word q ∈ ambient →
    q ∈ irreducibleRepresentedSurfaceOrbits (ι := ι) g
  representatives : ∀ d ∈ ambient, ∀ x : Rep,
    representedSurface_traceTable word (HitchinSlice.orbitMk (G := H) x) = d →
    ∃ y : Rep, representedSurface_matrices y = lift d ∧
      HitchinSlice.orbitMk (G := H) y = HitchinSlice.orbitMk (G := H) x

namespace SurfaceTraceChart

variable (C : SurfaceTraceChart ι g)

/-- The open set of orbits parametrized by the chart. -/
def source : Set Orbit := representedSurface_traceTable C.word ⁻¹' C.ambient

/-- The finite-dimensional analytic set that serves as chart image. -/
def target : Set SurfaceTable := {d ∈ C.ambient | C.equations d = 0}

theorem isOpen_source : IsOpen C.source :=
  C.open_ambient.preimage (continuous_representedSurface_traceTable C.word)

theorem source_subset_irreducible : C.source ⊆ irreducibleRepresentedSurfaceOrbits (ι := ι) g :=
  C.irreducible_orbit

private theorem exists_orbit_rep (q : Orbit) :
    ∃ x : Rep, HitchinSlice.orbitMk (G := H) x = q :=
  Quotient.inductionOn q fun x => ⟨x,rfl⟩

/-- The finite trace coordinates of a point of the chart. -/
def coordinates (q : C.source) : C.target := ⟨representedSurface_traceTable C.word q.val, by
  refine ⟨q.property,(C.realized _ q.property).mpr ?_⟩
  obtain ⟨x,hx⟩ := exists_orbit_rep q.val
  exact ⟨x,congrArg (representedSurface_traceTable C.word) hx⟩⟩

private theorem exists_liftedRep (d : C.target) :
    ∃ x : Rep, representedSurface_matrices x = C.lift d.val ∧
      representedSurface_traceTable C.word (HitchinSlice.orbitMk (G := H) x) = d.val := by
  have hd : d.val ∈ C.ambient := d.property.1
  obtain ⟨x,hx⟩ := (C.realized d.val hd).mp d.property.2
  obtain ⟨y,hy,ho⟩ := C.representatives d.val hd x hx
  exact ⟨y,hy,(congrArg (representedSurface_traceTable C.word) ho).trans hx⟩

/-- The holomorphic lift realized as an actual surface representation. -/
def liftedRep (d : C.target) : Rep := (C.exists_liftedRep d).choose

@[simp] theorem matrices_liftedRep (d : C.target) :
    representedSurface_matrices (C.liftedRep d) = C.lift d.val := (C.exists_liftedRep d).choose_spec.1

@[simp] theorem trace_liftedRep (d : C.target) :
    representedSurface_traceTable C.word (HitchinSlice.orbitMk (G := H) (C.liftedRep d)) = d.val :=
  (C.exists_liftedRep d).choose_spec.2

theorem continuous_liftedRep : Continuous C.liftedRep := by
  apply continuous_of_representedSurface_matrices
  rw [show representedSurface_matrices ∘ C.liftedRep = fun d : C.target => C.lift d.val from
    funext C.matrices_liftedRep]
  apply continuous_iff_continuousAt.mpr
  intro d
  exact (C.lift_analytic d.val d.property.1).continuousAt.comp continuousAt_subtype_val

/-- The orbit represented by a point in the analytic chart image. -/
def orbitOfCoordinates (d : C.target) : C.source :=
  ⟨HitchinSlice.orbitMk (G := H) (C.liftedRep d), by
    change representedSurface_traceTable C.word (HitchinSlice.orbitMk (G := H) (C.liftedRep d)) ∈ C.ambient
    rw [C.trace_liftedRep]
    exact d.property.1⟩

@[simp] theorem orbitOfCoordinates_coordinates (q : C.source) :
    C.orbitOfCoordinates (C.coordinates q) = q := by
  apply Subtype.ext
  obtain ⟨x,hx⟩ := exists_orbit_rep q.val
  obtain ⟨y,hy,ho⟩ := C.representatives _ q.property x (congrArg (representedSurface_traceTable C.word) hx)
  have h : C.liftedRep (C.coordinates q) = y :=
    injective_representedSurface_matrices ((C.matrices_liftedRep (C.coordinates q)).trans hy.symm)
  change HitchinSlice.orbitMk (G := H) (C.liftedRep (C.coordinates q)) = q.val
  rw [h,ho,hx]

@[simp] theorem coordinates_orbitOfCoordinates (d : C.target) :
    C.coordinates (C.orbitOfCoordinates d) = d :=
  Subtype.ext (C.trace_liftedRep d)

theorem continuous_coordinates : Continuous C.coordinates := by
  have h : Continuous (fun q : C.source => representedSurface_traceTable C.word q.val) :=
    (continuous_representedSurface_traceTable C.word).comp continuous_subtype_val
  exact h.subtype_mk (fun q => (C.coordinates q).property)

theorem continuous_orbitOfCoordinates : Continuous C.orbitOfCoordinates := by
  have h : Continuous (fun d : C.target => HitchinSlice.orbitMk (G := H) (C.liftedRep d)) :=
    HitchinSlice.continuous_orbitMk.comp C.continuous_liftedRep
  exact h.subtype_mk (fun d => (C.orbitOfCoordinates d).property)

/-- The finite trace chart gives the subspace topology of its analytic zero set. -/
def homeomorph : C.source ≃ₜ C.target where
  toFun := C.coordinates
  invFun := C.orbitOfCoordinates
  left_inv := C.orbitOfCoordinates_coordinates
  right_inv := C.coordinates_orbitOfCoordinates
  continuous_toFun := C.continuous_coordinates
  continuous_invFun := C.continuous_orbitOfCoordinates

/-- The transition to another trace chart is the trace table of the
first chart's holomorphic lift. It extends holomorphically to the
ambient open set of the first chart. -/
def transition (D : SurfaceTraceChart ι g) : SurfaceTable → SurfaceTable :=
  wordTraceData D.word ∘ C.lift

theorem transition_analytic (D : SurfaceTraceChart ι g) :
    AnalyticOnNhd ℂ (C.transition D) C.ambient := by
  intro d hd
  exact AnalyticAt.comp (f := C.lift) (g := wordTraceData D.word)
    (contDiff_wordTraceData (ι := ι) D.word).contDiffAt.analyticAt (C.lift_analytic d hd)

theorem transition_coordinates (D : SurfaceTraceChart ι g) (q : C.source) (hq : q.val ∈ D.source) :
    C.transition D (C.coordinates q).val = (D.coordinates ⟨q.val,hq⟩).val := by
  obtain ⟨x,hx⟩ := exists_orbit_rep q.val
  obtain ⟨y,hy,ho⟩ := C.representatives _ q.property x (congrArg (representedSurface_traceTable C.word) hx)
  change wordTraceData D.word (C.lift (representedSurface_traceTable C.word q.val)) =
    representedSurface_traceTable D.word q.val
  rw [← hy,← representedSurface_traceTable_orbitMk,ho,hx]

end SurfaceTraceChart

/-- Any invariant subspace for matrix generators whose words span
the full matrix algebra is trivial. -/
theorem irreducible_of_matrixWordValue_span_eq_top {J : Type*} (u : J → Mat)
    (spanWords : Submodule.span ℂ (range (matrixWordValue u)) = ⊤)
    (S : Submodule ℂ (ι → ℂ))
    (invariant : ∀ j v, v ∈ S → (u j).mulVec v ∈ S) : S = ⊥ ∨ S = ⊤ := by
  classical
  by_cases isBot : S = ⊥
  · exact Or.inl isBot
  right
  obtain ⟨v,hv,nonzero⟩ := S.ne_bot_iff.mp isBot
  have words (w : FreeMonoid J) : ∀ z, z ∈ S → (matrixWordValue u w).mulVec z ∈ S := by
    induction w using FreeMonoid.inductionOn with
    | one => simpa only [map_one,Matrix.one_mulVec] using fun z hz => hz
    | of j => simpa only [matrixWordValue_of] using invariant j
    | mul a b ha hb =>
        intro z hz
        rw [map_mul,← Matrix.mulVec_mulVec]
        exact ha _ (hb _ hz)
  let ev : Mat →ₗ[ℂ] ι → ℂ :=
    { toFun := fun a => a.mulVec v
      map_add' := fun a b => Matrix.add_mulVec a b v
      map_smul' := fun c a => Matrix.smul_mulVec c a v }
  have inSub : Submodule.span ℂ (range (matrixWordValue u)) ≤ S.comap ev := by
    apply Submodule.span_le.mpr
    rintro _ ⟨w,rfl⟩
    exact words w v hv
  rw [spanWords] at inSub
  obtain ⟨j,hj⟩ : ∃ j, v j ≠ 0 := by
    by_contra! h
    exact nonzero (funext h)
  apply top_unique
  intro z _
  let a : Mat := Matrix.of fun i k => if k = j then z i / v j else 0
  have image : ev a = z := by
    funext i
    change (a.mulVec v) i = z i
    simp [a,Matrix.mulVec,dotProduct,ite_mul,div_mul_cancel₀ _ hj]
  have h : ev a ∈ S := inSub (Submodule.mem_top : a ∈ ⊤)
  simpa only [image] using h

/-- An invertible trace Gram matrix for a word frame of full size
implies irreducibility. -/
theorem irreducible_of_wordTraceGram_det_ne_zero
    {K : Type*} [Fintype K] [DecidableEq K] [Nonempty K]
    {J : Type*} (u : J → Mat) (word : K → FreeMonoid J) (reference : Module.Basis K ℂ Mat)
    (nz : (wordTraceData word u).1.1.det ≠ 0)
    (S : Submodule ℂ (ι → ℂ))
    (invariant : ∀ j v, v ∈ S → (u j).mulVec v ∈ S) : S = ⊥ ∨ S = ⊤ := by
  let frame := basisOfWordTraceGram reference (matrixWordValue u ∘ word) nz
  apply irreducible_of_matrixWordValue_span_eq_top u _ S invariant
  apply top_unique
  rw [← frame.span_eq]
  apply Submodule.span_mono
  rintro _ ⟨k,rfl⟩
  exact ⟨word k,(basisOfWordTraceGram_apply reference _ nz k).symm⟩

variable [Nonempty ι]

set_option maxHeartbeats 3400000 in
/-- Each irreducible determinant-one orbit is contained in an open
chart by finite traces with analytic defining equations. -/
theorem exists_surfaceTraceChart_of_irreducible (base : Rep)
    (irreducible : ∀ S : Submodule ℂ (ι → ℂ),
      (∀ j v, v ∈ S → ((base.val j).val : Mat).mulVec v ∈ S) → S = ⊥ ∨ S = ⊤) :
    ∃ C : SurfaceTraceChart ι g,
      HitchinSlice.orbitMk (G := H) base ∈ C.source := by
  let u0 := representedSurface_matrices base
  obtain ⟨b,word,words⟩ := exists_matrixWordBasis u0 irreducible
  haveI : Nonempty WordIndex := Fin.pos_iff_nonempty.mp Module.finrank_pos
  let d0 := wordTraceData word u0
  obtain ⟨lift,h0,hLift,hRep⟩ := exists_analytic_matrixTuple_lift_of_wordBasis u0 b word words
  obtain ⟨equations,_,hEq,hImage⟩ :=
    exists_analytic_equations_for_surface_traceImage_of_lift base word lift h0 hLift hRep
  have gramEq : d0.1.1 = wordTraceGram b := by
    change wordTraceGram (matrixWordValue u0 ∘ word) = _
    rw [show (matrixWordValue u0 ∘ word) = (b : WordIndex → Mat) from funext fun k => (words k).symm]
  have nearGram : ∀ᶠ d : SurfaceTable in 𝓝 d0, d.1.1.det ≠ 0 := by
    have nonzero : d0.1.1.det ≠ 0 := gramEq.symm ▸ wordTraceGram_det_ne_zero b
    have cont : Continuous (fun d : SurfaceTable => d.1.1.det) :=
      (continuous_fst.comp continuous_fst).matrix_det
    exact cont.continuousAt.eventually (isOpen_ne.mem_nhds nonzero)
  have both : ∀ᶠ d in 𝓝 d0,
      AnalyticAt ℂ lift d ∧ AnalyticAt ℂ equations d ∧
      (equations d = 0 ↔ ∃ x : Rep, wordTraceData word (representedSurface_matrices x) = d) ∧
      (∀ u : Gen → Mat, wordTraceData word u = d → ∃ a : Matˣ,
        ∀ j, u j = (a : Mat) * lift d j * (↑a⁻¹ : Mat)) ∧ d.1.1.det ≠ 0 := by
    filter_upwards [hLift.eventually_analyticAt,hEq.eventually_analyticAt,hImage,hRep,nearGram]
      with d a e i r nz
    exact ⟨a,e,i,r,nz⟩
  obtain ⟨W,hW,openW,atW⟩ := mem_nhds_iff.mp both
  let C : SurfaceTraceChart ι g :=
    { word := word
      ambient := W
      open_ambient := openW
      lift := lift
      equations := equations
      lift_analytic := fun d hd => (hW hd).1
      equations_analytic := fun d hd => (hW hd).2.1
      realized := by
        intro d hd
        simpa only [representedSurface_traceTable_orbitMk] using (hW hd).2.2.1
      irreducible_orbit := by
        intro q
        induction q using Quotient.inductionOn with
        | _ x =>
          intro hx
          change representedSurface_traceTable _ (HitchinSlice.orbitMk (G := H) x) ∈ W at hx
          have nz := (hW hx).2.2.2.2
          rw [representedSurface_traceTable_orbitMk] at nz
          exact ⟨x,rfl,irreducible_of_wordTraceGram_det_ne_zero _ word b nz⟩
      representatives := by
        intro d hd x hx
        rw [representedSurface_traceTable_orbitMk] at hx
        obtain ⟨a,ha⟩ := (hW hd).2.2.2.1 _ hx
        obtain ⟨y,hy,ho⟩ := exists_representedSurface_of_conjugateTuple x (lift d) a ha
        exact ⟨y,funext hy,ho⟩ }
  refine ⟨C,?_⟩
  change representedSurface_traceTable word (HitchinSlice.orbitMk (G := H) base) ∈ W
  rw [representedSurface_traceTable_orbitMk]
  exact atW

/-- The finite trace charts cover exactly the irreducible orbit locus. -/
theorem irreducibleRepresentedSurfaceOrbits_eq_iUnion_traceChart_sources :
    irreducibleRepresentedSurfaceOrbits (ι := ι) g =
      ⋃ C : SurfaceTraceChart ι g, C.source := by
  ext q
  constructor
  · rintro ⟨x,rfl,hx⟩
    obtain ⟨C,hC⟩ := exists_surfaceTraceChart_of_irreducible x hx
    exact mem_iUnion.mpr ⟨C,hC⟩
  · intro h
    obtain ⟨C,hC⟩ := mem_iUnion.mp h
    exact C.source_subset_irreducible hC

theorem isOpen_irreducibleRepresentedSurfaceOrbits :
    IsOpen (irreducibleRepresentedSurfaceOrbits (ι := ι) g) := by
  rw [irreducibleRepresentedSurfaceOrbits_eq_iUnion_traceChart_sources]
  exact isOpen_iUnion fun C => C.isOpen_source

end NonlinearHodge.PaperGeometry.RelativeHolonomy
