import ComplexFiberBundle.Algebra.InvariantTheory.HitchinMatrixWordSpan
import ComplexFiberBundle.Geometry.Hitchin.TraceCoordinates.HitchinSurfaceMonodromy
import Mathlib.Analysis.Matrix.Normed

/-! # Trace differentials for represented surface monodromy -/

noncomputable section

open CategoryTheory Set

namespace NonlinearHodge.PaperGeometry.RelativeHolonomy

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

universe u
variable {ι J : Type*} [Fintype ι] [DecidableEq ι]

local notation "Mat" => Matrix ι ι ℂ

/-- The trace of a word is a well-defined function on the genuine
conjugation quotient of surface generator tuples. -/
def representedSurface_traceWord {g : ℕ} (H : Subgroup Matˣ) (w : FreeMonoid (Fin g × Bool)) :
    MulAction.orbitRel.Quotient H (RepresentedSurface g H) → ℂ :=
  Quotient.lift (fun z => Matrix.trace (matrixWordValue (fun j => (z.val j).val.val) w)) (by
    intro y z hz
    obtain ⟨a,ha⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp hz)
    rw [← ha]
    change Matrix.trace (matrixWordValue (fun j =>
        (a.val : Mat) * (z.val j).val.val * (↑a.val⁻¹ : Mat)) w) =
      Matrix.trace (matrixWordValue (fun j => (z.val j).val.val) w)
    rw [matrixWordValue_conj,Matrix.trace_units_conj])

@[simp] theorem representedSurface_traceWord_orbitMk {g : ℕ}
    (H : Subgroup Matˣ) (w : FreeMonoid (Fin g × Bool)) (z : RepresentedSurface g H) :
    representedSurface_traceWord H w (HitchinSlice.orbitMk z) =
      Matrix.trace (matrixWordValue (fun j => (z.val j).val.val) w) := rfl

/-- The square-zero variation computes the ordinary first derivative
of a matrix word in a differentiable generator family. -/
theorem hasDerivAt_matrixWordValue
    (family : ℝ → J → Mat) (v : J → Mat) (t : ℝ)
    (derivative : ∀ j, HasDerivAt (fun s => family s j) (v j) t) (w : FreeMonoid J) :
    HasDerivAt (fun s => matrixWordValue (family s) w)
      (matrixWordVariation (family t) v w) t := by
  induction w using FreeMonoid.inductionOn with
  | one => simpa only [map_one,matrixWordVariation_one] using! hasDerivAt_const t (1 : Mat)
  | of j => simpa using derivative j
  | mul x y hx hy =>
      simpa only [map_mul,matrixWordVariation_mul] using! hx.mul hy

theorem hasDerivAt_matrixWordTrace
    (family : ℝ → J → Mat) (v : J → Mat) (t : ℝ)
    (derivative : ∀ j, HasDerivAt (fun s => family s j) (v j) t) (w : FreeMonoid J) :
    HasDerivAt (fun s => Matrix.trace (matrixWordValue (family s) w))
      (Matrix.trace (matrixWordVariation (family t) v w)) t := by
  let tr : Mat →L[ℝ] ℂ := (Matrix.traceLinearMap ι ℝ ℂ).toContinuousLinearMap
  exact tr.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_matrixWordValue family v t derivative w)

/-- The actual trace derivatives vanish together exactly in the
directions of traceless infinitesimal conjugation. -/
theorem matrixWordTrace_stationary_iff [Nonempty ι]
    (family : ℝ → J → Mat) (v : J → Mat) (t : ℝ)
    (derivative : ∀ j, HasDerivAt (fun s => family s j) (v j) t)
    (spans : Submodule.span ℂ (range (matrixWordValue (family t))) = ⊤) :
    (∀ w : FreeMonoid J, HasDerivAt (fun s => Matrix.trace (matrixWordValue (family s) w)) 0 t) ↔
      ∃ z : Mat, Matrix.trace z = 0 ∧ ∀ j, v j = z * family t j - family t j * z := by
  rw [← traceWordVariation_zero_iff_traceless_commutator _ v spans]
  exact forall_congr' fun w => by
    have h := hasDerivAt_matrixWordTrace family v t derivative w
    exact ⟨h.unique,fun eq => eq ▸ h⟩

/-- For a differentiable tuple family, vanishing of the derivatives
of finitely many chosen trace-word functions implies stationarity of
all trace-word functions. The chosen words depend only on the tuple
at the point of differentiation. -/
theorem exists_finite_matrixWordTrace_stationarity_tests [Finite J] (u : J → Mat) :
    ∃ k : ℕ, ∃ word : Fin k → FreeMonoid J,
      ∀ (family : ℝ → J → Mat) (v : J → Mat) (t : ℝ), family t = u →
        (∀ j, HasDerivAt (fun s => family s j) (v j) t) →
        ((∀ i, HasDerivAt (fun s => Matrix.trace (matrixWordValue (family s) (word i))) 0 t) ↔
          ∀ w : FreeMonoid J, HasDerivAt (fun s => Matrix.trace (matrixWordValue (family s) w)) 0 t) := by
  obtain ⟨k,word,test⟩ := exists_finite_traceWordDifferentials u
  refine ⟨k,word,fun family v t ht derivative => ?_⟩
  have eq (w : FreeMonoid J) :
      HasDerivAt (fun s => Matrix.trace (matrixWordValue (family s) w)) 0 t ↔
        traceWordDifferential u w v = 0 := by
    have h := hasDerivAt_matrixWordTrace family v t derivative w
    rw [ht] at h
    exact ⟨h.unique,fun e => e ▸ h⟩
  exact (forall_congr' fun i => eq (word i)).trans ((test v).trans (forall_congr' eq).symm)

namespace MatrixConnectionAtlas.FixedFrameFamily

variable {ι I M : Type u} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [TopologicalSpace M] [PathConnectedSpace M] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {cover : TransportCover I M} {family : ℝ → MatrixConnectionAtlas E cover (Matrix ι ι ℂ)}

local notation "FG" => FundamentalGroupoid M

/-- On a flat matrix family whose base monodromy spans the full matrix
algebra, stationarity of the traces of all words in surface
generators is equivalent to a global infinitesimal gauge on the
fundamental groupoid with prescribed traceless base value. -/
theorem surfaceMonodromy_traceWord_stationary_iff
    (data : FixedFrameFamily family) {g : ℕ} {b : FG}
    (presentation : End b ≃* Weil.SurfaceGroup g)
    (spans : Submodule.span ℂ (range (matrixWordValue (fun j =>
      ((family 0).transport (surfaceLoops presentation j).asHom : Matrix ι ι ℂ)))) = ⊤) :
    let values := fun t j => ((family t).transport (surfaceLoops presentation j).asHom : Matrix ι ι ℂ)
    (∀ w : FreeMonoid (Fin g × Bool),
      HasDerivAt (fun t => Matrix.trace (matrixWordValue (values t) w)) 0 0) ↔
      ∃ q : Matrix ι ι ℂ, Matrix.trace q = 0 ∧
        ∃! z : FG → Matrix ι ι ℂ, z b = q ∧
          ∀ {x y : FG} (f : x ⟶ y), data.transportVariation.variation f =
            z y * (data.transportVariation.transport f : Matrix ι ι ℂ) -
              (data.transportVariation.transport f : Matrix ι ι ℂ) * z x := by
  let values := fun t j => ((family t).transport (surfaceLoops presentation j).asHom : Matrix ι ι ℂ)
  let d := fun j => data.transportVariation.variation (surfaceLoops presentation j).asHom
  have derivative (j : Fin g × Bool) : HasDerivAt (fun t => values t j) (d j) 0 :=
    MatrixConnectionAtlas.hasDerivAt_transportVariation family data.differentiableFrame
      data.differentiableChange (surfaceLoops presentation j).asHom
  change (∀ w : FreeMonoid (Fin g × Bool),
    HasDerivAt (fun t => Matrix.trace (matrixWordValue (values t) w)) 0 0) ↔ _
  rw [matrixWordTrace_stationary_iff values d 0 derivative spans]
  refine exists_congr fun q => and_congr_right fun _ => ?_
  rw [← data.transportVariation.existsUnique_gauge_iff_fundamentalGenerators
    b q (range (surfaceLoops presentation)) (surfaceLoops_generate presentation)]
  constructor
  · intro h ℓ hℓ
    obtain ⟨j,hj⟩ := hℓ
    rw [← hj]
    exact h j
  · intro h j
    exact h _ (mem_range_self j)

/-- For irreducible surface monodromy, the word-span hypothesis in
the trace criterion follows from Burnside's theorem. -/
theorem irreducibleSurfaceMonodromy_traceWord_stationary_iff
    (data : FixedFrameFamily family) {g : ℕ} {b : FG}
    (presentation : End b ≃* Weil.SurfaceGroup g)
    (irreducible : ∀ S : Submodule ℂ (ι → ℂ),
      (∀ j v, v ∈ S → ((family 0).transport (surfaceLoops presentation j).asHom :
        Matrix ι ι ℂ).mulVec v ∈ S) → S = ⊥ ∨ S = ⊤) :
    let values := fun t j => ((family t).transport (surfaceLoops presentation j).asHom : Matrix ι ι ℂ)
    (∀ w : FreeMonoid (Fin g × Bool),
      HasDerivAt (fun t => Matrix.trace (matrixWordValue (values t) w)) 0 0) ↔
      ∃ q : Matrix ι ι ℂ, Matrix.trace q = 0 ∧
        ∃! z : FG → Matrix ι ι ℂ, z b = q ∧
          ∀ {x y : FG} (f : x ⟶ y), data.transportVariation.variation f =
            z y * (data.transportVariation.transport f : Matrix ι ι ℂ) -
              (data.transportVariation.transport f : Matrix ι ι ℂ) * z x :=
  data.surfaceMonodromy_traceWord_stationary_iff presentation
    (matrixWordValue_span_eq_top_of_irreducible _ irreducible)

end MatrixConnectionAtlas.FixedFrameFamily

end NonlinearHodge.PaperGeometry.RelativeHolonomy
