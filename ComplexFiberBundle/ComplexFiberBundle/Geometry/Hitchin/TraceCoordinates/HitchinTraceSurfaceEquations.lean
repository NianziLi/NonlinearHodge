import ComplexFiberBundle.Geometry.Hitchin.TraceCoordinates.HitchinAnalyticTraceLift

/-! # Local analytic equations in surface trace coordinates -/

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace NonlinearHodge.PaperGeometry.RelativeHolonomy

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

local notation "Mat" => Matrix ι ι ℂ
local notation "H" => determinantOneMatrixUnits ι

/-- Matrix evaluation of the oriented surface relator. -/
def matrixSurfaceRelator {g : ℕ} (u : Fin g × Bool → Mat) : List (Fin g) → Mat
  | [] => 1
  | i :: t => (u (i,false) * u (i,true) * (u (i,false))⁻¹ * (u (i,true))⁻¹) *
    matrixSurfaceRelator u t

private theorem matrixSurfaceRelator_eq {g : ℕ} (u : Fin g × Bool → H) (t : List (Fin g)) :
    matrixSurfaceRelator (fun j => (u j).val.val) t =
      (Weil.handleWord u t).val.val := by
  induction t with
  | nil => rfl
  | cons i t ih =>
    rw [matrixSurfaceRelator,ih]
    change _ = ((u (i,false) * u (i,true) * (u (i,false))⁻¹ * (u (i,true))⁻¹) *
      (Weil.handleWord u t)).val.val
    simp only [Subgroup.coe_mul,Subgroup.coe_inv,Units.val_mul,Matrix.nonsing_inv_eq_ringInverse,
      Ring.inverse_unit]

/-- The determinant conditions and the matrix relator characterize
the tuples coming from the actual determinant-one representation space. -/
theorem exists_representedSurface_iff_matrixEquations {g : ℕ} (u : Fin g × Bool → Mat) :
    (∃ z : RepresentedSurface g H, ∀ j, ((z.val j).val : Mat) = u j) ↔
    (∀ j, (u j).det = 1) ∧ matrixSurfaceRelator u (List.finRange g) = 1 := by
  constructor
  · rintro ⟨z,hz⟩
    have hval : u = fun j => (z.val j).val.val := funext fun j => (hz j).symm
    rw [hval,matrixSurfaceRelator_eq,z.property]
    exact ⟨fun j => congrArg Units.val (z.val j).property,rfl⟩
  · rintro ⟨det,rel⟩
    have units (j : Fin g × Bool) : IsUnit (u j) :=
      (Matrix.isUnit_iff_isUnit_det _).mpr (show IsUnit (u j).det by rw [det j]; exact isUnit_one)
    let w (j : Fin g × Bool) : H := ⟨(units j).unit,by
      apply Units.ext
      change ((units j).unit : Mat).det = 1
      rw [(units j).unit_spec,det j]⟩
    have hval : (fun j => (w j).val.val) = u := funext fun j => (units j).unit_spec
    have hRel : Weil.handleWord w (List.finRange g) = 1 := by
      apply Subtype.ext
      apply Units.ext
      rw [← matrixSurfaceRelator_eq,hval,rel]
      rfl
    exact ⟨⟨w,hRel⟩,congrFun hval⟩

private theorem analyticAt_invertibleMatrix (a : Mat) (hu : IsUnit a) :
    AnalyticAt ℂ (Inv.inv : Mat → Mat) a := by
  obtain ⟨b,rfl⟩ := hu
  rw [show (Inv.inv : Mat → Mat) = Ring.inverse from funext Matrix.nonsing_inv_eq_ringInverse]
  exact analyticAt_inverse b

set_option maxHeartbeats 1600000 in
/-- The surface relation is holomorphic at any tuple of invertible matrices. -/
theorem analyticAt_matrixSurfaceRelator {g : ℕ} (base : Fin g × Bool → Mat)
    (unit : ∀ j, IsUnit (base j)) (t : List (Fin g)) :
    AnalyticAt ℂ (fun u => matrixSurfaceRelator u t) base := by
  let U := Fin g × Bool → Mat
  let projection (j : Fin g × Bool) : U →L[ℂ] Mat := ContinuousLinearMap.proj j
  have h (j : Fin g × Bool) : AnalyticAt ℂ (fun u : U => u j) base :=
    (projection j).contDiff.contDiffAt.analyticAt
  have inverse (j : Fin g × Bool) : AnalyticAt ℂ (fun u : U => (u j)⁻¹) base :=
    AnalyticAt.comp (f := fun u : U => u j) (g := Inv.inv)
      (analyticAt_invertibleMatrix (base j) (unit j)) (h j)
  induction t with
  | nil => exact analyticAt_const
  | cons i t ih =>
    exact ((((h (i,false)).mul (h (i,true))).mul (inverse (i,false))).mul (inverse (i,true))).mul ih

section WordTraceTables

variable {J K : Type*} [Fintype J] [Fintype K] [DecidableEq K]

local notation "TraceTable" =>
  (Matrix K K ℂ × (K → K → K → ℂ)) × (J → K → ℂ)

omit [Fintype J] [Fintype K] [DecidableEq K] in
theorem wordTraceData_conj (word : K → FreeMonoid J) (a : Matˣ) (u : J → Mat) :
    wordTraceData word (fun j => (a : Mat) * u j * (↑a⁻¹ : Mat)) = wordTraceData word u := by
  have h (w : FreeMonoid J) :
      (matrixWordValue (fun j => (a : Mat) * u j * (↑a⁻¹ : Mat)) w).trace =
        (matrixWordValue u w).trace := by rw [matrixWordValue_conj,Matrix.trace_units_conj]
  apply Prod.ext
  · apply Prod.ext
    · ext i j
      simpa only [wordTraceData,wordTraceGram,Matrix.of_apply,Function.comp_apply,map_mul] using
        h (word i * word j)
    · exact funext fun i => funext fun j => funext fun k => h (word k * (word i * word j))
  · exact funext fun j => funext fun k => h (word k * FreeMonoid.of j)

omit [Fintype K] [DecidableEq K] in
/-- Taking the trace of a word is a holomorphic polynomial in the generator matrices. -/
theorem contDiff_complex_matrixWordTrace (word : FreeMonoid J) :
    ContDiff ℂ ω (fun u : J → Mat => (matrixWordValue u word).trace) := by
  let tr : Mat →L[ℂ] ℂ := (Matrix.traceLinearMap ι ℂ ℂ).toContinuousLinearMap
  have val (w : FreeMonoid J) : ContDiff ℂ ω (fun u : J → Mat => matrixWordValue u w) := by
    induction w using FreeMonoid.inductionOn with
    | one => simpa only [map_one] using (contDiff_const : ContDiff ℂ ω (fun _ : J → Mat => (1 : Mat)))
    | of j =>
        simpa only [matrixWordValue_of] using!
          (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : J => Mat) j).contDiff
    | mul a b ha hb => simpa only [map_mul] using ha.mul hb
  exact tr.contDiff.comp (val word)

omit [Fintype K] [DecidableEq K] in
theorem contDiff_complex_matrixTraceCoordinates {k : ℕ} (word : Fin k → FreeMonoid J) :
    ContDiff ℂ ω (matrixTraceCoordinates (ι := ι) word) :=
  contDiff_pi.mpr fun i => contDiff_complex_matrixWordTrace (word i)

set_option maxHeartbeats 1600000 in
/-- The finite trace table is a holomorphic polynomial map of the
generator matrices. -/
theorem contDiff_wordTraceData (word : K → FreeMonoid J) :
    ContDiff ℂ ω (wordTraceData (ι := ι) word : (J → Mat) → TraceTable) := by
  have trace (w : FreeMonoid J) : ContDiff ℂ ω (fun u : J → Mat => (matrixWordValue u w).trace) :=
    contDiff_complex_matrixWordTrace w
  have gram : ContDiff ℂ ω (fun u : J → Mat => (wordTraceData word u).1.1) := by
    let entries (u : J → Mat) (i j : K) := (matrixWordValue u (word i * word j)).trace
    have smooth : ContDiff ℂ ω entries :=
      contDiff_pi.mpr fun i => contDiff_pi.mpr fun j => trace (word i * word j)
    let assemble : (K → K → ℂ) ≃L[ℂ] Matrix K K ℂ :=
      (Matrix.ofLinearEquiv ℂ).toContinuousLinearEquiv
    simpa only [wordTraceData,wordTraceGram,entries,assemble,Function.comp_apply,map_mul,
      LinearEquiv.coe_toContinuousLinearEquiv,Matrix.coe_ofLinearEquiv] using! assemble.contDiff.comp smooth
  have triple : ContDiff ℂ ω (fun u : J → Mat => (wordTraceData word u).1.2) :=
    contDiff_pi.mpr fun i => contDiff_pi.mpr fun j => contDiff_pi.mpr fun k => trace (word k * (word i * word j))
  have generator : ContDiff ℂ ω (fun u : J → Mat => (wordTraceData word u).2) :=
    contDiff_pi.mpr fun j => contDiff_pi.mpr fun k => trace (word k * FreeMonoid.of j)
  exact (gram.prodMk triple).prodMk generator

end WordTraceTables

/-- The determinant polynomial is holomorphic in the matrix entries. -/
theorem contDiff_complex_matrixDet : ContDiff ℂ ω (Matrix.det : Mat → ℂ) := by
  let entries : Mat ≃L[ℂ] (ι → ι → ℂ) := (Matrix.ofLinearEquiv ℂ).toContinuousLinearEquiv.symm
  let entry (i j : ι) : Mat →L[ℂ] ℂ :=
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι => ℂ) j).comp
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι => ι → ℂ) i).comp entries.toContinuousLinearMap)
  rw [show (Matrix.det : Mat → ℂ) = fun a =>
    ∑ σ : Equiv.Perm ι, ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i, a (σ i) i from funext Matrix.det_apply']
  apply ContDiff.sum
  intro σ _
  exact contDiff_const.mul (contDiff_prod fun i _ => (entry (σ i) i).contDiff)

/-- Pair traces, triple traces and generator traces in a word frame. -/
abbrev WordTraceTable (K J : Type*) :=
  (Matrix K K ℂ × (K → K → K → ℂ)) × (J → K → ℂ)

section SurfaceTraceImage

variable {g : ℕ}

local notation "Gen" => Fin g × Bool
local notation "WordIndex" => Fin (Module.finrank ℂ Mat)

/-- The ordered matrix generators of a determinant-one surface representation. -/
def representedSurface_matrices (z : RepresentedSurface g H) (j : Gen) : Mat := (z.val j).val

variable [Nonempty ι]

set_option maxHeartbeats 4200000 in
/-- The determinants, surface relator and trace consistency of a holomorphic
lift yield local analytic equations in its chosen trace table. -/
theorem exists_analytic_equations_for_surface_traceImage_of_lift
    {K : Type*} [Fintype K] [DecidableEq K]
    (base : RepresentedSurface g H) (word : K → FreeMonoid Gen)
    (lift : WordTraceTable K Gen → Gen → Mat)
    (h0 : lift (wordTraceData word (representedSurface_matrices base)) = representedSurface_matrices base)
    (hAnalytic : AnalyticAt ℂ lift (wordTraceData word (representedSurface_matrices base)))
    (near : ∀ᶠ d in 𝓝 (wordTraceData word (representedSurface_matrices base)), ∀ u : Gen → Mat,
      wordTraceData word u = d → ∃ a : Matˣ, ∀ j, u j = (a : Mat) * lift d j * (↑a⁻¹ : Mat)) :
    ∃ residual : WordTraceTable K Gen → (Gen → ℂ) × Mat × WordTraceTable K Gen,
      residual (wordTraceData word (representedSurface_matrices base)) = 0 ∧
      AnalyticAt ℂ residual (wordTraceData word (representedSurface_matrices base)) ∧
      ∀ᶠ d in 𝓝 (wordTraceData word (representedSurface_matrices base)),
        residual d = 0 ↔ ∃ x : RepresentedSurface g H,
          wordTraceData word (representedSurface_matrices x) = d := by
  let matrices := representedSurface_matrices (g := g) (ι := ι)
  let u0 := matrices base
  let ref : WordTraceTable K Gen := wordTraceData word u0
  let dets (u : Gen → Mat) (j : Gen) := (u j).det - 1
  let rel (u : Gen → Mat) := matrixSurfaceRelator u (List.finRange g) - 1
  let residual (d : WordTraceTable K Gen) : (Gen → ℂ) × Mat × WordTraceTable K Gen :=
    (dets (lift d),rel (lift d),wordTraceData word (lift d) - d)
  have zeroEquations (d : WordTraceTable K Gen) : residual d = 0 ↔
      ((∀ j, (lift d j).det = 1) ∧ matrixSurfaceRelator (lift d) (List.finRange g) = 1) ∧
        wordTraceData word (lift d) = d := by
    change (dets (lift d),rel (lift d),wordTraceData word (lift d)-d) = (0,0,0) ↔ _
    simp [Prod.mk.injEq, Pi.zero_def,funext_iff,dets,rel,sub_eq_zero,and_assoc]
  have atBase : residual ref = 0 := by
    apply (zeroEquations ref).mpr
    rw [h0]
    exact ⟨(exists_representedSurface_iff_matrixEquations u0).mp ⟨base,fun _ => rfl⟩,rfl⟩
  have hdets : ContDiff ℂ ω dets := by
    apply contDiff_pi.mpr
    intro j
    exact (contDiff_complex_matrixDet.comp (ContinuousLinearMap.proj
      (R := ℂ) (φ := fun _ : Gen => Mat) j).contDiff).sub contDiff_const
  have hrel : ContDiffAt ℂ ω rel u0 := (analyticAt_matrixSurfaceRelator u0
    (fun j => ((base.val j).val).isUnit) (List.finRange g)).contDiffAt.sub contDiffAt_const
  have liftSmooth : ContDiffAt ℂ ω lift ref := hAnalytic.contDiffAt
  have detSmooth : ContDiffAt ℂ ω (fun d => dets (lift d)) ref :=
    ContDiffAt.comp (f := lift) (g := dets) ref hdets.contDiffAt liftSmooth
  have relSmooth : ContDiffAt ℂ ω (fun d => rel (lift d)) ref :=
    ContDiffAt.comp (f := lift) (g := rel) ref (h0.symm ▸ hrel) liftSmooth
  have trSmooth : ContDiffAt ℂ ω (fun d => wordTraceData word (lift d) - d) ref :=
    (ContDiffAt.comp (f := lift) (g := wordTraceData word) ref
      (contDiff_wordTraceData word).contDiffAt liftSmooth).sub contDiffAt_id
  refine ⟨residual,atBase,(detSmooth.prodMk (relSmooth.prodMk trSmooth)).analyticAt,?_⟩
  filter_upwards [near] with d hd
  rw [zeroEquations]
  constructor
  · rintro ⟨hMat,hTrace⟩
    obtain ⟨x,hx⟩ := (exists_representedSurface_iff_matrixEquations (lift d)).mpr hMat
    refine ⟨x,?_⟩
    change wordTraceData word (matrices x) = d
    rw [show matrices x = lift d from funext hx,hTrace]
  · rintro ⟨x,hx⟩
    obtain ⟨a,ha⟩ := hd (matrices x) hx
    obtain ⟨z,hz,_⟩ := exists_representedSurface_of_conjugateTuple x (lift d) a ha
    refine ⟨(exists_representedSurface_iff_matrixEquations (lift d)).mp ⟨z,hz⟩,?_⟩
    have hTrace := congrArg (wordTraceData word) (funext ha)
    exact (wordTraceData_conj word a (lift d)).symm.trans (hTrace.symm.trans hx)

/-- Realized trace tables near an irreducible determinant-one surface
character are the common zeros of holomorphic equations. -/
theorem exists_analytic_equations_for_surface_traceImage
    (base : RepresentedSurface g H)
    (irreducible : ∀ S : Submodule ℂ (ι → ℂ),
      (∀ j v, v ∈ S → ((base.val j).val : Mat).mulVec v ∈ S) → S = ⊥ ∨ S = ⊤) :
    let matrices (z : RepresentedSurface g H) (j : Gen) : Mat := (z.val j).val
    ∃ word : WordIndex → FreeMonoid Gen,
      ∃ residual : WordTraceTable WordIndex Gen → (Gen → ℂ) × Mat × WordTraceTable WordIndex Gen,
        residual (wordTraceData word (matrices base)) = 0 ∧
        AnalyticAt ℂ residual (wordTraceData word (matrices base)) ∧
        ∀ᶠ d in 𝓝 (wordTraceData word (matrices base)),
          residual d = 0 ↔ ∃ x : RepresentedSurface g H, wordTraceData word (matrices x) = d := by
  let u0 := representedSurface_matrices base
  obtain ⟨b,word,words⟩ := exists_matrixWordBasis u0 irreducible
  haveI : Nonempty WordIndex := Fin.pos_iff_nonempty.mp Module.finrank_pos
  obtain ⟨lift,h0,hAnalytic,near⟩ := exists_analytic_matrixTuple_lift_of_wordBasis u0 b word words
  exact ⟨word,exists_analytic_equations_for_surface_traceImage_of_lift base word lift h0 hAnalytic near⟩

end SurfaceTraceImage

end NonlinearHodge.PaperGeometry.RelativeHolonomy
