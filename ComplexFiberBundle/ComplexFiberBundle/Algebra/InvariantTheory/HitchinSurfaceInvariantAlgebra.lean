import ComplexFiberBundle.Algebra.InvariantTheory.HitchinTracePointRealization

/-! # Polynomial invariants and the trace algebra of a surface representation space -/

noncomputable section

open Set

namespace NonlinearHodge.PaperGeometry.RelativeHolonomy

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

variable {ι J : Type*} [Fintype ι] [DecidableEq ι]

local notation "Mat" => Matrix ι ι ℂ

/-- Pullback of complex-valued functions along a map of their domains. -/
def functionPullback {X Y : Type*} (i : X → Y) : (Y → ℂ) →ₐ[ℂ] (X → ℂ) where
  toFun f x := f (i x)
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl

theorem functionPullback_injective {X Y : Type*} {i : X → Y} (surj : Function.Surjective i) :
    Function.Injective (functionPullback i) := by
  intro f g h
  funext y
  obtain ⟨x,rfl⟩ := surj y
  exact congrFun h x

/-- Complex-valued functions fixed by each of the given transformations. -/
def invariantFunctionAlgebra {G X : Type*} (act : G → X → X) : Subalgebra ℂ (X → ℂ) where
  carrier := {f | ∀ a x, f (act a x) = f x}
  mul_mem' := by
    intro f h hf hh a x
    change f (act a x) * h (act a x) = f x * h x
    rw [hf a x,hh a x]
  add_mem' := by
    intro f h hf hh a x
    change f (act a x) + h (act a x) = f x + h x
    rw [hf a x,hh a x]
  algebraMap_mem' _ := fun _ _ => rfl

/-- Coordinate functions on a family of tuples of complex matrices. -/
def matrixTupleCoordinateAlgebra {X : Type*} (u : X → J → Mat) : Subalgebra ℂ (X → ℂ) :=
  Algebra.adjoin ℂ (range fun (p : J × ι × ι) x => u x p.1 p.2.1 p.2.2)

omit [Fintype ι] [DecidableEq ι] in
theorem matrixTupleCoordinateAlgebra_map {X Y : Type*} (i : X → Y) (u : Y → J → Mat) :
    (matrixTupleCoordinateAlgebra u).map (functionPullback i) =
      matrixTupleCoordinateAlgebra (u ∘ i) := by
  unfold matrixTupleCoordinateAlgebra
  rw [AlgHom.map_adjoin,← range_comp]
  rfl

/-- Word traces are polynomial functions of the matrix entries. -/
theorem matrixTraceAlgebra_le_coordinateAlgebra {X : Type*} (u : X → J → Mat) :
    matrixTraceAlgebra u ≤ matrixTupleCoordinateAlgebra u := by
  let A := matrixTupleCoordinateAlgebra u
  have entries (w : FreeMonoid J) (i k : ι) :
      (fun x => matrixWordValue (u x) w i k) ∈ A := by
    induction w using FreeMonoid.inductionOn generalizing i k with
    | one =>
      simpa only [map_one] using! A.algebraMap_mem ((1 : Mat) i k)
    | of j =>
      simpa only [matrixWordValue_of] using!
        (Algebra.subset_adjoin (R := ℂ)
          (mem_range_self ((j,i,k) : J × ι × ι)) :
            (fun x => u x j i k) ∈ A)
    | mul a b ha hb =>
      have eq : (fun x => matrixWordValue (u x) (a*b) i k) =
          ∑ j, (fun x => matrixWordValue (u x) a i j * matrixWordValue (u x) b j k) := by
        funext x
        simp only [map_mul,Matrix.mul_apply,Finset.sum_apply]
      rw [eq]
      exact sum_mem fun j _ => mul_mem (ha i j) (hb j k)
  apply Algebra.adjoin_le
  rintro _ ⟨w,rfl⟩
  change (fun x => (matrixWordValue (u x) w).trace) ∈ A
  have eq : (fun x => (matrixWordValue (u x) w).trace) = ∑ i, (fun x => matrixWordValue (u x) w i i) := by
    funext x
    simp only [Matrix.trace,Matrix.diag,Finset.sum_apply]
  rw [eq]
  exact sum_mem fun i _ => entries w i i

theorem matrixTraceAlgebra_map {X Y : Type*} (i : X → Y) (u : Y → J → Mat) :
    (matrixTraceAlgebra u).map (functionPullback i) = matrixTraceAlgebra (u ∘ i) := by
  unfold matrixTraceAlgebra
  rw [AlgHom.map_adjoin,← range_comp]
  rfl

/-- Simultaneous conjugation by a matrix unit of the ambient algebra. -/
def conjugateMatrixTuple (a : Matˣ) (u : J → Mat) : J → Mat :=
  fun j => (a : Mat) * u j * (↑a⁻¹ : Mat)

variable (ι J) in
/-- Polynomial functions fixed by simultaneous general linear conjugation. -/
def matrixInvariantCoordinateAlgebra : Subalgebra ℂ ((J → Mat) → ℂ) :=
  matrixTupleCoordinateAlgebra id ⊓ invariantFunctionAlgebra conjugateMatrixTuple

theorem matrixTraceAlgebra_le_invariantCoordinateAlgebra :
    matrixTraceAlgebra (id : (J → Mat) → J → Mat) ≤ matrixInvariantCoordinateAlgebra ι J := by
  apply le_inf (matrixTraceAlgebra_le_coordinateAlgebra id)
  apply Algebra.adjoin_le
  rintro _ ⟨w,rfl⟩
  intro a u
  change (matrixWordValue (fun j => (a : Mat) * u j * (↑a⁻¹ : Mat)) w).trace =
    (matrixWordValue u w).trace
  rw [matrixWordValue_conj,Matrix.trace_units_conj]

variable (ι J) in
/-- External input from Procesi, The Invariant Theory of n x n Matrices,
Theorem 1.3 (doi:10.1016/0001-8708(76)90027-X), over the complex numbers
and for finitely many matrices. -/
def MatrixTraceGenerationInput : Prop :=
  matrixInvariantCoordinateAlgebra ι J ≤ matrixTraceAlgebra (id : (J → Mat) → J → Mat)

section Surface

variable [Nonempty ι] {g : ℕ}

local notation "Gen" => Fin g × Bool
local notation "H" => determinantOneMatrixUnits ι
local notation "Rep" => RepresentedSurface g H
local notation "Orbit" => MulAction.orbitRel.Quotient H Rep

variable (ι g) in
/-- The invariant coordinate algebra of the reduced determinant-one
surface representation space, realized as functions on its complex points. -/
def surfaceInvariantCoordinateAlgebra : Subalgebra ℂ (Rep → ℂ) :=
  matrixTupleCoordinateAlgebra representedSurface_matrices ⊓
    invariantFunctionAlgebra (fun (a : H) (u : Rep) => a • u)

/-- The embedding into ambient matrix tuples is stable under general
linear conjugation. Determinant-one conjugation already gives the same orbits. -/
theorem exists_surfaceRep_conjugate (a : Matˣ) (u : Rep) :
    ∃ v : Rep, representedSurface_matrices v = conjugateMatrixTuple a (representedSurface_matrices u) ∧
      HitchinSlice.orbitMk (G := H) v = HitchinSlice.orbitMk (G := H) u := by
  obtain ⟨b,hb⟩ := exists_determinantOne_conjugator a
  exact ⟨b • u,funext fun j => hb (representedSurface_matrices u j),
    HitchinSlice.orbitMk_eq_of_smul (g := b) rfl⟩

/-- Testing invariance on the surface tuples under general linear
conjugation gives precisely determinant-one invariance. -/
theorem surfaceInvariant_iff_generalLinearConjugation (f : Rep → ℂ) :
    f ∈ invariantFunctionAlgebra (fun (a : H) (u : Rep) => a • u) ↔
      ∀ (a : Matˣ) (u v : Rep),
        representedSurface_matrices v = conjugateMatrixTuple a (representedSurface_matrices u) →
        f v = f u := by
  constructor
  · intro h a u v entries
    obtain ⟨b,hb⟩ := exists_determinantOne_conjugator a
    have eq : v = b • u := injective_representedSurface_matrices
      (entries.trans (funext fun j => hb (representedSurface_matrices u j)).symm)
    rw [eq]
    exact h b u
  · intro h b u
    exact h b.val u (b • u) rfl

omit [Nonempty ι] in
/-- Restriction carries ambient invariant polynomials to invariant
polynomials on the surface representations. -/
theorem matrixInvariantCoordinateAlgebra_map_le_surfaceInvariants :
    (matrixInvariantCoordinateAlgebra ι Gen).map
        (functionPullback (representedSurface_matrices (ι := ι) (g := g))) ≤
      surfaceInvariantCoordinateAlgebra ι g := by
  apply le_inf
  · have h : matrixInvariantCoordinateAlgebra ι Gen ≤ matrixTupleCoordinateAlgebra id := inf_le_left
    exact (Subalgebra.map_mono h).trans (matrixTupleCoordinateAlgebra_map _ id).le
  · rintro _ ⟨f,hf,rfl⟩
    intro a u
    have fixed : f ∈ invariantFunctionAlgebra (conjugateMatrixTuple (ι := ι) (J := Gen)) :=
      hf.2
    exact fixed a.val (representedSurface_matrices u)

variable (ι g) in
/-- External input from exactness of invariants for a linearly reductive
group over the complex numbers (Alper, Stacks and Moduli, B.1.34–B.1.35).
An invariant polynomial function on the surface representations
lifts to a general-linear invariant polynomial on the ambient tuples.
The coordinate algebra on the surface is the ring of polynomial restrictions. -/
def SurfaceInvariantRestrictionInput : Prop :=
  surfaceInvariantCoordinateAlgebra ι g ≤
    (matrixInvariantCoordinateAlgebra ι Gen).map (functionPullback representedSurface_matrices)

omit [Nonempty ι] in
/-- Pullback of the quotient trace algebra is the restricted trace algebra. -/
theorem surfaceTraceAlgebra_map_orbitPullback :
    (surfaceTraceAlgebra ι g).map (functionPullback (HitchinSlice.orbitMk (G := H))) =
      matrixTraceAlgebra (representedSurface_matrices (ι := ι) (g := g)) := by
  rw [surfaceTraceAlgebra_eq_adjoin,AlgHom.map_adjoin,← range_comp]
  rfl

omit [Nonempty ι] in
/-- Trace functions on orbits pull back to invariant polynomial
functions on the surface representations. -/
theorem surfaceTraceAlgebra_map_le_invariants :
    (surfaceTraceAlgebra ι g).map (functionPullback (HitchinSlice.orbitMk (G := H))) ≤
      surfaceInvariantCoordinateAlgebra ι g := by
  apply le_inf
  · rw [surfaceTraceAlgebra_map_orbitPullback]
    exact matrixTraceAlgebra_le_coordinateAlgebra _
  · rintro _ ⟨f,_,rfl⟩
    intro a u
    change f (HitchinSlice.orbitMk (G := H) (a • u)) = f (HitchinSlice.orbitMk (G := H) u)
    rw [HitchinSlice.orbitMk_eq_of_smul (g := a) rfl]

omit [Nonempty ι] in
/-- Invariant trace generation on the ambient matrices and exact
invariant restriction give equality with the reduced GIT invariant ring. -/
theorem surfaceTraceAlgebra_map_eq_invariants
    (traceGeneration : MatrixTraceGenerationInput ι Gen)
    (restriction : SurfaceInvariantRestrictionInput ι g) :
    (surfaceTraceAlgebra ι g).map (functionPullback (HitchinSlice.orbitMk (G := H))) =
      surfaceInvariantCoordinateAlgebra ι g := by
  apply le_antisymm surfaceTraceAlgebra_map_le_invariants
  rw [surfaceTraceAlgebra_map_orbitPullback]
  exact restriction.trans ((Subalgebra.map_mono traceGeneration).trans
    (matrixTraceAlgebra_map representedSurface_matrices id).le)

/-- Trace functions on the orbit space as invariant polynomials on the
representation space. -/
def surfaceTraceInvariantPullback :
    surfaceTraceAlgebra ι g →ₐ[ℂ] surfaceInvariantCoordinateAlgebra ι g :=
  ((functionPullback (HitchinSlice.orbitMk (G := H))).comp (surfaceTraceAlgebra ι g).val).codRestrict _
    fun f => surfaceTraceAlgebra_map_le_invariants ⟨f.val,f.property,rfl⟩

/-- The identification of the orbit trace algebra with the reduced
GIT invariant coordinate algebra, given the two invariant-theory inputs. -/
def surfaceTraceInvariantAlgEquiv
    (traceGeneration : MatrixTraceGenerationInput ι Gen)
    (restriction : SurfaceInvariantRestrictionInput ι g) :
    surfaceTraceAlgebra ι g ≃ₐ[ℂ] surfaceInvariantCoordinateAlgebra ι g := by
  let pull := surfaceTraceInvariantPullback (ι := ι) (g := g)
  apply AlgEquiv.ofBijective pull
  constructor
  · intro f h eq
    apply Subtype.ext
    apply functionPullback_injective (i := HitchinSlice.orbitMk (G := H))
    · intro q
      exact Quotient.inductionOn q fun u => ⟨u,rfl⟩
    · exact congrArg Subtype.val eq
  · intro h
    have belongs : h.val ∈ (surfaceTraceAlgebra ι g).map
        (functionPullback (HitchinSlice.orbitMk (G := H))) :=
      (surfaceTraceAlgebra_map_eq_invariants traceGeneration restriction).symm ▸ h.property
    obtain ⟨f,hf,eq⟩ := belongs
    exact ⟨⟨f,hf⟩,Subtype.ext eq⟩

omit [Nonempty ι] in
@[simp] theorem surfaceTraceInvariantAlgEquiv_apply
    (traceGeneration : MatrixTraceGenerationInput ι Gen)
    (restriction : SurfaceInvariantRestrictionInput ι g)
    (f : surfaceTraceAlgebra ι g) (u : Rep) :
    (surfaceTraceInvariantAlgEquiv traceGeneration restriction f).val u =
      f.val (HitchinSlice.orbitMk (G := H) u) := rfl

end Surface

end NonlinearHodge.PaperGeometry.RelativeHolonomy
