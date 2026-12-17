import ComplexFiberBundle.Algebra.InvariantTheory.HitchinSurfaceInvariantAlgebra

/-! # Polynomial equations for determinant-one surface representations -/

noncomputable section

open Set

namespace NonlinearHodge.PaperGeometry.RelativeHolonomy

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 1600000

variable {ι J X : Type*} [Fintype ι] [DecidableEq ι] {g : ℕ}

local notation "Mat" => Matrix ι ι ℂ
local notation "Gen" => Fin g × Bool
local notation "H" => determinantOneMatrixUnits ι
local notation "Rep" => RepresentedSurface g H

private def matrixOverCoordinateAlgebra (u : X → J → Mat) (j : J) :
    Matrix ι ι (matrixTupleCoordinateAlgebra u) :=
  Matrix.of fun i k =>
    ⟨fun x => u x j i k,Algebra.subset_adjoin (mem_range_self ((j,i,k) : J × ι × ι))⟩

private def coordinateAlgebraEvaluation (u : X → J → Mat) (x : X) :
    matrixTupleCoordinateAlgebra u →+* ℂ :=
  ((Pi.evalAlgHom ℂ (fun _ : X => ℂ) x).comp (matrixTupleCoordinateAlgebra u).val).toRingHom

@[simp] private theorem matrixOverCoordinateAlgebra_eval (u : X → J → Mat) (x : X) (j : J) :
    (coordinateAlgebraEvaluation u x).mapMatrix (matrixOverCoordinateAlgebra u j) = u x j := rfl

private theorem matrixAdjugateRelator_eq_surfaceRelator (x : Gen → Mat)
    (det : ∀ j, (x j).det = 1) (t : List (Fin g)) :
    matrixAdjugateRelator x t = matrixSurfaceRelator x t := by
  have adj (j : Gen) : (x j).adjugate = (x j)⁻¹ := by
    symm
    apply Matrix.inv_eq_left_inv
    rw [Matrix.adjugate_mul,det j,one_smul]
  induction t with
  | nil => rfl
  | cons i tail ih => simp only [matrixAdjugateRelator,matrixSurfaceRelator,adj,ih]

/-- The image of the determinant-one surface representation space in
the ambient tuples is cut out by finitely many polynomials, using the
determinants and the entries of the surface equation with adjugates. -/
theorem exists_polynomialEquations_for_surfaceRepresentations :
    ∃ equations : Gen ⊕ (ι × ι) → matrixTupleCoordinateAlgebra (id : (Gen → Mat) → Gen → Mat),
      range (representedSurface_matrices (ι := ι) (g := g)) =
        {x | ∀ k, (equations k).val x = 0} := by
  let matrix := matrixOverCoordinateAlgebra (id : (Gen → Mat) → Gen → Mat)
  let rel := matrixAdjugateRelator matrix (List.finRange g) - 1
  let equations : Gen ⊕ (ι × ι) → matrixTupleCoordinateAlgebra (id : (Gen → Mat) → Gen → Mat) :=
    Sum.elim (fun j => (matrix j).det - 1) (fun ik => rel ik.1 ik.2)
  have detEq (x : Gen → Mat) (j : Gen) : (equations (.inl j)).val x = (x j).det - 1 := by
    let eval := coordinateAlgebraEvaluation (id : (Gen → Mat) → Gen → Mat) x
    change eval ((matrix j).det - 1) = _
    rw [eval.map_sub,RingHom.map_det,eval.map_one,matrixOverCoordinateAlgebra_eval]
    rfl
  have relEq (x : Gen → Mat) (i k : ι) :
      (equations (.inr (i,k))).val x = (matrixAdjugateRelator x (List.finRange g)-1) i k := by
    let eval := coordinateAlgebraEvaluation (id : (Gen → Mat) → Gen → Mat) x
    have eq : eval.mapMatrix (matrixAdjugateRelator matrix (List.finRange g)) =
        matrixAdjugateRelator x (List.finRange g) := by
      rw [map_matrixAdjugateRelator]
      rfl
    change eval (matrixAdjugateRelator matrix (List.finRange g) i k -
      (1 : Matrix ι ι (matrixTupleCoordinateAlgebra (id : (Gen → Mat) → Gen → Mat))) i k) = _
    rw [eval.map_sub,Matrix.sub_apply,show eval (matrixAdjugateRelator matrix (List.finRange g) i k) =
      matrixAdjugateRelator x (List.finRange g) i k from congrArg (fun m : Mat => m i k) eq]
    by_cases e : i = k <;> simp [Matrix.one_apply,e]
  refine ⟨equations,?_⟩
  ext x
  have representable : x ∈ range (representedSurface_matrices (ι := ι) (g := g)) ↔
      (∀ j, (x j).det = 1) ∧ matrixSurfaceRelator x (List.finRange g) = 1 := by
    simpa only [mem_range,funext_iff] using! exists_representedSurface_iff_matrixEquations x
  rw [representable]
  constructor
  · rintro ⟨det,rel⟩ (_ | ⟨i,k⟩)
    · rw [detEq,det,sub_self]
    · rw [relEq,matrixAdjugateRelator_eq_surfaceRelator x det,rel,sub_self]
      rfl
  · intro all
    have det (j : Gen) : (x j).det = 1 := sub_eq_zero.mp ((detEq x j).symm.trans (all (.inl j)))
    refine ⟨det,?_⟩
    rw [← matrixAdjugateRelator_eq_surfaceRelator x det]
    apply sub_eq_zero.mp
    ext i k
    exact (relEq x i k).symm.trans (all (.inr (i,k)))

end NonlinearHodge.PaperGeometry.RelativeHolonomy
