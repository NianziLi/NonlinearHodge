import ComplexFiberBundle.Algebra.InvariantTheory.HitchinTraceAlgebra

/-! # Left regular matrices of an algebra recovered from traces -/

noncomputable section

open scoped BigOperators

namespace NonlinearHodge.PaperGeometry.RelativeHolonomy

variable {ι K J : Type*} [Fintype ι] [DecidableEq ι] [Fintype K] [DecidableEq K]

local notation "Mat" => Matrix ι ι ℂ
local notation "Vec" => (K → ℂ)

section OverRing

variable {R S : Type*} [CommRing R] [CommRing S]

/-- The left regular matrix of an element of the algebra in word coordinates. -/
def traceTableLeftMatrix (invDet : R) (gram : Matrix K K R)
    (triple : K → K → K → R) (a : K → R) : Matrix K K R :=
  Matrix.of fun i j => traceTableProduct invDet gram triple a (Pi.single j 1) i

theorem map_traceTableLeftMatrix (f : R →+* S) (invDet : R) (gram : Matrix K K R)
    (triple : K → K → K → R) (a : K → R) :
    f.mapMatrix (traceTableLeftMatrix invDet gram triple a) =
      traceTableLeftMatrix (f invDet) (f.mapMatrix gram) (fun i j => f ∘ triple i j) (f ∘ a) := by
  ext i j
  change f (traceTableProduct invDet gram triple a (Pi.single j 1) i) = _
  rw [map_traceTableProduct]
  have single : f ∘ Pi.single j (1 : R) = Pi.single j (1 : S) := by
    funext k
    by_cases h : k = j <;> simp [Function.comp_apply,Pi.single_apply,h]
  rw [single]
  rfl

/-- A polynomial version of the surface relator using adjugates.
It agrees with the surface word on determinant-one matrices. -/
def matrixAdjugateRelator {g : ℕ} (u : Fin g × Bool → Matrix K K R) : List (Fin g) → Matrix K K R
  | [] => 1
  | i :: tail => (u (i,false) * u (i,true) * (u (i,false)).adjugate * (u (i,true)).adjugate) *
      matrixAdjugateRelator u tail

theorem map_matrixAdjugateRelator {g : ℕ} (f : R →+* S) (u : Fin g × Bool → Matrix K K R)
    (t : List (Fin g)) :
    f.mapMatrix (matrixAdjugateRelator u t) = matrixAdjugateRelator (fun j => f.mapMatrix (u j)) t := by
  induction t with
  | nil => exact map_one f.mapMatrix
  | cons i t ih => simp only [matrixAdjugateRelator,map_mul,ih,f.map_adjugate]

end OverRing

/-- The left regular representation, expressed in the coordinates
given by a linear isomorphism with the full matrix space. -/
def matrixLeftRegularHom (e : Vec ≃ₗ[ℂ] Mat) : Mat →+* Matrix K K ℂ :=
  LinearMap.toMatrixAlgEquiv'.toAlgHom.toRingHom.comp
    (e.symm.conjRingEquiv.toRingHom.comp (Algebra.lmul ℂ Mat).toRingHom)

theorem matrixLeftRegularHom_injective (e : Vec ≃ₗ[ℂ] Mat) :
    Function.Injective (matrixLeftRegularHom e) := by
  intro a b h
  have q := e.symm.conjRingEquiv.injective (LinearMap.toMatrixAlgEquiv'.injective h)
  have atOne := DFunLike.congr_fun q 1
  change a * 1 = b * 1 at atOne
  simpa only [mul_one] using atOne

theorem matrixLeftRegularHom_eq_traceTableLeftMatrix
    (e : Vec ≃ₗ[ℂ] Mat) (invDet : ℂ) (gram : Matrix K K ℂ) (triple : K → K → K → ℂ)
    (h : ∀ a b, e (traceTableProduct invDet gram triple a b) = e a * e b) (a : Vec) :
    matrixLeftRegularHom e (e a) = traceTableLeftMatrix invDet gram triple a := by
  ext i j
  change (LinearMap.toMatrixAlgEquiv' (e.symm.conjRingEquiv (Algebra.lmul ℂ Mat (e a)))) i j = _
  rw [LinearMap.toMatrixAlgEquiv'_apply]
  change e.symm ((e a) * e (Pi.single j 1)) i =
    traceTableProduct invDet gram triple a (Pi.single j 1) i
  rw [← h,e.symm_apply_apply]

/-- Left multiplication acts on each column by the original matrix. -/
theorem det_matrixLeftMul (a : Mat) :
    LinearMap.det (Algebra.lmul ℂ Mat a) = a.det ^ Fintype.card ι := by
  let b := Matrix.stdBasis ℂ ι ι
  rw [← LinearMap.det_toMatrix b]
  have eq : LinearMap.toMatrix b b (Algebra.lmul ℂ Mat a) =
      Matrix.blockDiagonal (fun _ : ι => a) := by
    ext ⟨i,k⟩ ⟨j,l⟩
    simp only [LinearMap.toMatrix_apply,b,matrixStdBasis_repr_apply,Algebra.coe_lmul_eq_mul,
      LinearMap.mul_apply',Matrix.stdBasis_eq_single,Matrix.blockDiagonal_apply']
    by_cases h : k = l <;>
      simp [Matrix.mul_apply,Matrix.single,mul_ite,ite_and,h,eq_comm]
  rw [eq,Matrix.det_blockDiagonal]
  simp

theorem det_matrixLeftRegularHom (e : Vec ≃ₗ[ℂ] Mat) (a : Mat) :
    (matrixLeftRegularHom e a).det = a.det ^ Fintype.card ι := by
  change (LinearMap.toMatrix' (e.symm.conj (Algebra.lmul ℂ Mat a))).det = _
  rw [LinearMap.det_toMatrix',LinearEquiv.conj_apply,LinearMap.comp_assoc,LinearMap.det_conj,
    det_matrixLeftMul]

theorem trace_matrixLeftRegularHom (e : Vec ≃ₗ[ℂ] Mat) (a : Mat) :
    (matrixLeftRegularHom e a).trace = (Fintype.card ι : ℂ) * a.trace := by
  change (LinearMap.toMatrix' (e.symm.conj (Algebra.lmul ℂ Mat a))).trace = _
  rw [← LinearMap.toMatrix_eq_toMatrix',← LinearMap.trace_eq_matrix_trace,LinearMap.trace_conj',
    trace_linearMap_matrixLeftMul]

theorem matrixLeftRegularHom_relator {g : ℕ}
    (e : Vec ≃ₗ[ℂ] Mat) (u : Fin g × Bool → Mat)
    (unit : ∀ j, IsUnit (u j)) (det : ∀ j, (matrixLeftRegularHom e (u j)).det = 1)
    (t : List (Fin g)) :
    matrixLeftRegularHom e (matrixSurfaceRelator u t) =
      matrixAdjugateRelator (fun j => matrixLeftRegularHom e (u j)) t := by
  let f := matrixLeftRegularHom e
  have inverse (j : Fin g × Bool) : f ((u j)⁻¹) = (f (u j)).adjugate := by
    have hInv : f ((u j)⁻¹) * f (u j) = 1 := by
      rw [← map_mul, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp (unit j)),map_one]
    have h : (f (u j)).adjugate * f (u j) = 1 := by
      rw [Matrix.adjugate_mul,det j,one_smul]
    exact Matrix.left_inv_eq_left_inv hInv h
  have inverse' (j : Fin g × Bool) :
      matrixLeftRegularHom e ((u j)⁻¹) = (matrixLeftRegularHom e (u j)).adjugate := inverse j
  induction t with
  | nil => exact map_one f
  | cons i t ih => simp only [matrixSurfaceRelator,matrixAdjugateRelator,map_mul,ih,inverse']

end NonlinearHodge.PaperGeometry.RelativeHolonomy
