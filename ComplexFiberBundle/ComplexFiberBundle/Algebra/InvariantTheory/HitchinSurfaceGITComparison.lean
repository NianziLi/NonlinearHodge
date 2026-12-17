import ComplexFiberBundle.Geometry.Hitchin.TraceCoordinates.HitchinSurfaceCoordinateEquations
import Mathlib.RingTheory.FiniteType

/-! # Transport of the local trace realization to the reduced GIT invariant ring -/

noncomputable section

namespace NonlinearHodge.PaperGeometry.RelativeHolonomy

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

open Set
open scoped Topology

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [Fintype K] [DecidableEq K] {g : ℕ}

local notation "Mat" => Matrix ι ι ℂ
local notation "Gen" => Fin g × Bool
local notation "H" => determinantOneMatrixUnits ι
local notation "Rep" => RepresentedSurface g H
local notation "Values" => LocalizedTraceVariable K Gen → ℂ

omit [Nonempty ι] in
private theorem surfaceOrbitMap_surjective :
    Function.Surjective (HitchinSlice.orbitMk (G := H) (X := Rep)) := by
  intro q
  exact Quotient.inductionOn q fun u => ⟨u,rfl⟩

variable (ι g) in
/-- The invariant polynomial defining the word-frame principal open
of the reduced GIT quotient. -/
def surfaceInvariantFrameDenominator
    (traceGeneration : MatrixTraceGenerationInput ι Gen)
    (restriction : SurfaceInvariantRestrictionInput ι g) (frame : K → FreeMonoid Gen) :
    surfaceInvariantCoordinateAlgebra ι g :=
  surfaceTraceInvariantAlgEquiv traceGeneration restriction (surfaceTraceFrameDenominator frame)

omit [Nonempty ι] in
@[simp] theorem surfaceInvariantFrameDenominator_apply
    (traceGeneration : MatrixTraceGenerationInput ι Gen)
    (restriction : SurfaceInvariantRestrictionInput ι g) (frame : K → FreeMonoid Gen) (u : Rep) :
    (surfaceInvariantFrameDenominator ι g traceGeneration restriction frame).val u =
      (representedSurface_traceTable frame (HitchinSlice.orbitMk (G := H) u)).1.1.det := by
  rw [surfaceInvariantFrameDenominator,surfaceTraceInvariantAlgEquiv_apply,
    surfaceTraceFrameDenominator_apply]

/-- Localization of the GIT invariant ring at the word-frame
denominator agrees with localization of the trace algebra. -/
def surfaceLocalizedTraceInvariantAlgEquiv
    (traceGeneration : MatrixTraceGenerationInput ι Gen)
    (restriction : SurfaceInvariantRestrictionInput ι g) (frame : K → FreeMonoid Gen) :
    principalOpenFunctionAlgebra (surfaceTraceFrameDenominator (ι := ι) frame) ≃ₐ[ℂ]
      principalOpenFunctionAlgebra (surfaceInvariantFrameDenominator ι g traceGeneration restriction frame) :=
  principalOpenFunctionAlgebraEquiv (HitchinSlice.orbitMk (G := H)) surfaceOrbitMap_surjective
    (surfaceTraceInvariantAlgEquiv traceGeneration restriction)
    (surfaceTraceInvariantAlgEquiv_apply traceGeneration restriction) (surfaceTraceFrameDenominator frame)

/-- Evaluation of the reduced GIT invariant ring on its principal open. -/
def surfaceInvariantOpenPoint
    (traceGeneration : MatrixTraceGenerationInput ι Gen)
    (restriction : SurfaceInvariantRestrictionInput ι g) (frame : K → FreeMonoid Gen)
    (z : FunctionPrincipalOpen (surfaceInvariantFrameDenominator ι g traceGeneration restriction frame)) :
    principalOpenFunctionAlgebra (surfaceInvariantFrameDenominator ι g traceGeneration restriction frame)
      →ₐ[ℂ] ℂ :=
  (Pi.evalAlgHom ℂ (fun _ => ℂ) z).comp (principalOpenFunctionAlgebra _).val

omit [Nonempty ι] in
theorem surfaceInvariantOpenPoint_comp_traceEquiv
    (traceGeneration : MatrixTraceGenerationInput ι Gen)
    (restriction : SurfaceInvariantRestrictionInput ι g) (frame : K → FreeMonoid Gen)
    (z : FunctionPrincipalOpen (surfaceInvariantFrameDenominator ι g traceGeneration restriction frame)) :
    (surfaceInvariantOpenPoint traceGeneration restriction frame z).comp
        (surfaceLocalizedTraceInvariantAlgEquiv traceGeneration restriction frame).toAlgHom =
      surfaceTracePrincipalPoint
        (principalOpenPullback (HitchinSlice.orbitMk (G := H))
          (surfaceTraceInvariantAlgEquiv traceGeneration restriction)
          (surfaceTraceInvariantAlgEquiv_apply traceGeneration restriction)
          (surfaceTraceFrameDenominator frame) z) := by
  apply AlgHom.ext
  intro a
  exact principalOpenFunctionAlgebraEquiv_apply _ surfaceOrbitMap_surjective _ _ _ a z

/-- A conjugacy orbit on the word-frame open evaluates the localized invariant ring. -/
def surfaceInvariantOrbitPoint
    (traceGeneration : MatrixTraceGenerationInput ι Gen)
    (restriction : SurfaceInvariantRestrictionInput ι g) (frame : K → FreeMonoid Gen)
    (q : FunctionPrincipalOpen (surfaceTraceFrameDenominator (ι := ι) frame)) :
    principalOpenFunctionAlgebra (surfaceInvariantFrameDenominator ι g traceGeneration restriction frame)
      →ₐ[ℂ] ℂ :=
  (surfaceTracePrincipalPoint q).comp
    (surfaceLocalizedTraceInvariantAlgEquiv traceGeneration restriction frame).symm.toAlgHom

omit [Nonempty ι] in
theorem surfaceInvariantOpenPoint_eq_orbitPoint
    (traceGeneration : MatrixTraceGenerationInput ι Gen)
    (restriction : SurfaceInvariantRestrictionInput ι g) (frame : K → FreeMonoid Gen)
    (z : FunctionPrincipalOpen (surfaceInvariantFrameDenominator ι g traceGeneration restriction frame)) :
    surfaceInvariantOpenPoint traceGeneration restriction frame z =
      surfaceInvariantOrbitPoint traceGeneration restriction frame
        (principalOpenPullback (HitchinSlice.orbitMk (G := H))
          (surfaceTraceInvariantAlgEquiv traceGeneration restriction)
          (surfaceTraceInvariantAlgEquiv_apply traceGeneration restriction)
          (surfaceTraceFrameDenominator frame) z) := by
  ext a
  let e := surfaceLocalizedTraceInvariantAlgEquiv traceGeneration restriction frame
  have h := DFunLike.congr_fun
    (surfaceInvariantOpenPoint_comp_traceEquiv traceGeneration restriction frame z) (e.symm a)
  simpa [surfaceInvariantOrbitPoint,e] using h

section LocalRealization

variable [Nonempty K]

omit [Nonempty ι] in
/-- Nonvanishing of the full word-frame determinant implies irreducibility. -/
theorem irreducible_of_surfaceTracePrincipalOpen
    (b : Module.Basis K ℂ Mat) (frame : K → FreeMonoid Gen)
    (q : FunctionPrincipalOpen (surfaceTraceFrameDenominator (ι := ι) frame)) :
    q.val ∈ irreducibleRepresentedSurfaceOrbits (ι := ι) g := by
  obtain ⟨u,hu⟩ := surfaceOrbitMap_surjective q.val
  have nz := q.property
  rw [← hu,surfaceTraceFrameDenominator_apply,representedSurface_traceTable_orbitMk] at nz
  exact ⟨u,hu,irreducible_of_wordTraceGram_det_ne_zero _ frame b nz⟩

/-- Full-size word frames separate orbits through evaluation of the localized invariant ring. -/
theorem surfaceInvariantOrbitPoint_injective
    (traceGeneration : MatrixTraceGenerationInput ι Gen)
    (restriction : SurfaceInvariantRestrictionInput ι g)
    (b : Module.Basis K ℂ Mat) (frame : K → FreeMonoid Gen) :
    Function.Injective (surfaceInvariantOrbitPoint traceGeneration restriction frame) := by
  have irreducible := irreducible_of_surfaceTracePrincipalOpen b frame
  intro q r h
  apply Subtype.ext
  apply injOn_surfaceTraceAlgebraPoint (irreducible q) (irreducible r)
  apply AlgHom.ext
  intro a
  let e := surfaceLocalizedTraceInvariantAlgEquiv traceGeneration restriction frame
  have pointEq := DFunLike.congr_fun h (e (principalOpenFunctionRestriction _ a))
  simpa [surfaceInvariantOrbitPoint,e,surfaceTracePrincipalPoint,surfaceTraceAlgebraPoint,
    principalOpenFunctionRestriction] using! pointEq

/-- The localized invariant algebra is generated by finitely many trace-table functions. -/
theorem surfaceInvariantPrincipalOpen_finiteType
    (traceGeneration : MatrixTraceGenerationInput ι Gen)
    (restriction : SurfaceInvariantRestrictionInput ι g)
    (b : Module.Basis K ℂ Mat) (frame : K → FreeMonoid Gen) :
    Algebra.FiniteType ℂ
      (principalOpenFunctionAlgebra (surfaceInvariantFrameDenominator ι g traceGeneration restriction frame)) := by
  apply Algebra.FiniteType.equiv _ (surfaceLocalizedTraceInvariantAlgEquiv traceGeneration restriction frame)
  apply (Subalgebra.fg_iff_finiteType _).mp
  rw [surfaceTracePrincipalOpen_eq_adjoin_traceTable b frame]
  classical
  let generators (v : LocalizedTraceVariable K Gen)
      (q : FunctionPrincipalOpen (surfaceTraceFrameDenominator (ι := ι) frame)) :=
    localizedTraceVariableValue (representedSurface_traceTable frame q.val) v
  exact ⟨Finset.univ.image generators,by simp [generators]⟩

set_option maxHeartbeats 2800000 in
/-- Given ambient trace generation and exact invariant restriction,
every sufficiently near complex point of the reduced GIT quotient
is evaluation at a determinant-one surface representation. The
neighborhood is measured in the finite trace coordinates. -/
theorem exists_local_surfaceInvariantPoint_realization
    (traceGeneration : MatrixTraceGenerationInput ι Gen)
    (restriction : SurfaceInvariantRestrictionInput ι g)
    (base : Rep) (b : Module.Basis K ℂ Mat) (frame : K → FreeMonoid Gen)
    (words : ∀ k, b k = matrixWordValue (representedSurface_matrices base) (frame k)) :
    let v0 := localizedTraceVariableValue (wordTraceData frame (representedSurface_matrices base))
    let d := surfaceInvariantFrameDenominator ι g traceGeneration restriction frame
    let e := surfaceLocalizedTraceInvariantAlgEquiv traceGeneration restriction frame
    ∃ W : Set Values, IsOpen W ∧ v0 ∈ W ∧
      ∀ φ : principalOpenFunctionAlgebra d →ₐ[ℂ] ℂ,
        surfaceTraceAlgebraPointValues b frame (φ.comp e.toAlgHom) ∈ W →
        ∃ z : FunctionPrincipalOpen d, surfaceInvariantOpenPoint traceGeneration restriction frame z = φ := by
  let d := surfaceInvariantFrameDenominator ι g traceGeneration restriction frame
  let e := surfaceLocalizedTraceInvariantAlgEquiv traceGeneration restriction frame
  obtain ⟨W,openW,inW,realize⟩ := exists_local_surfaceTraceAlgebraPoint_realization base b frame words
  refine ⟨W,openW,inW,fun φ hφ => ?_⟩
  obtain ⟨q,hq⟩ := realize (φ.comp e.toAlgHom) hφ
  obtain ⟨u,hu⟩ := surfaceOrbitMap_surjective q.val
  let z : FunctionPrincipalOpen d := ⟨u,by
    rw [show d = surfaceInvariantFrameDenominator ι g traceGeneration restriction frame from rfl,
      surfaceInvariantFrameDenominator_apply,hu,← surfaceTraceFrameDenominator_apply]
    exact q.property⟩
  have q_eq : principalOpenPullback (HitchinSlice.orbitMk (G := H))
      (surfaceTraceInvariantAlgEquiv traceGeneration restriction)
      (surfaceTraceInvariantAlgEquiv_apply traceGeneration restriction)
      (surfaceTraceFrameDenominator frame) z = q := Subtype.ext hu
  have eq : (surfaceInvariantOpenPoint traceGeneration restriction frame z).comp e.toAlgHom =
      φ.comp e.toAlgHom := by
    rw [show e = surfaceLocalizedTraceInvariantAlgEquiv traceGeneration restriction frame from rfl,
      surfaceInvariantOpenPoint_comp_traceEquiv,q_eq]
    exact hq
  refine ⟨z,AlgHom.ext fun a => ?_⟩
  obtain ⟨x,rfl⟩ := e.surjective a
  exact DFunLike.congr_fun eq x

set_option maxHeartbeats 2800000 in
/-- Every complex point in the finite trace neighborhood corresponds to a unique
conjugacy orbit of determinant-one surface representations. -/
theorem exists_local_unique_surfaceInvariantOrbitPoint
    (traceGeneration : MatrixTraceGenerationInput ι Gen)
    (restriction : SurfaceInvariantRestrictionInput ι g)
    (base : Rep) (b : Module.Basis K ℂ Mat) (frame : K → FreeMonoid Gen)
    (words : ∀ k, b k = matrixWordValue (representedSurface_matrices base) (frame k)) :
    let v0 := localizedTraceVariableValue (wordTraceData frame (representedSurface_matrices base))
    let d := surfaceInvariantFrameDenominator ι g traceGeneration restriction frame
    let e := surfaceLocalizedTraceInvariantAlgEquiv traceGeneration restriction frame
    ∃ W : Set Values, IsOpen W ∧ v0 ∈ W ∧
      ∀ φ : principalOpenFunctionAlgebra d →ₐ[ℂ] ℂ,
        surfaceTraceAlgebraPointValues b frame (φ.comp e.toAlgHom) ∈ W →
        ∃! q, surfaceInvariantOrbitPoint traceGeneration restriction frame q = φ := by
  obtain ⟨W,openW,inW,realize⟩ :=
    exists_local_surfaceInvariantPoint_realization traceGeneration restriction base b frame words
  refine ⟨W,openW,inW,fun φ hφ => ?_⟩
  obtain ⟨z,hz⟩ := realize φ hφ
  rw [surfaceInvariantOpenPoint_eq_orbitPoint] at hz
  exact ⟨_,hz,fun r hr => surfaceInvariantOrbitPoint_injective traceGeneration restriction b frame
    (hr.trans hz.symm)⟩

end LocalRealization

end NonlinearHodge.PaperGeometry.RelativeHolonomy
