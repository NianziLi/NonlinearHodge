import ComplexFiberBundle.Geometry.Hitchin.TraceCoordinates.HitchinTraceSurfaceEquations
import Mathlib.LinearAlgebra.Trace

/-! # Rational recovery of all word traces from a finite trace table -/

noncomputable section

open scoped BigOperators

namespace NonlinearHodge.PaperGeometry.RelativeHolonomy

variable {ι K J : Type*} [Fintype ι] [DecidableEq ι] [Fintype K] [DecidableEq K]

local notation "Mat" => Matrix ι ι ℂ

section CoordinateEvaluation

variable {R S : Type*} [CommRing R] [CommRing S]

/-- The coordinates from a vector of trace pairings, expressed using
the adjugate of the Gram matrix and its inverse determinant. -/
def traceGramSolve (invDet : R) (gram : Matrix K K R) (pairings : K → R) (k : K) : R :=
  invDet * (gram.adjugate.mulVec pairings) k

/-- The recovered multiplication on word coordinates. -/
def traceTableProduct (invDet : R) (gram : Matrix K K R)
    (triple : K → K → K → R) (x y : K → R) (k : K) : R :=
  ∑ i, ∑ j, (x i * y j) * traceGramSolve invDet gram (triple i j) k

private def nonemptyWordCoordinates (invDet : R) (gram : Matrix K K R)
    (triple : K → K → K → R) (generators : J → K → R) : J → List J → K → R
  | j, [] => traceGramSolve invDet gram (generators j)
  | j, k :: tail => traceTableProduct invDet gram triple
      (traceGramSolve invDet gram (generators j))
      (nonemptyWordCoordinates invDet gram triple generators k tail)

/-- The trace of a nonempty word is the trace of left
multiplication on the recovered algebra divided by the matrix size. -/
def wordTraceExpression (size inverseSize invDet : R) (gram : Matrix K K R)
    (triple : K → K → K → R) (generators : J → K → R) : List J → R
  | [] => size
  | j :: tail => inverseSize * ∑ k,
      traceTableProduct invDet gram triple
        (nonemptyWordCoordinates invDet gram triple generators j tail) (Pi.single k 1) k

theorem map_traceGramSolve (f : R →+* S) (invDet : R) (gram : Matrix K K R)
    (pairings : K → R) (k : K) :
    f (traceGramSolve invDet gram pairings k) =
      traceGramSolve (f invDet) (gram.map f) (f ∘ pairings) k := by
  unfold traceGramSolve
  have hm := f.map_adjugate gram
  change gram.adjugate.map f = (gram.map f).adjugate at hm
  rw [map_mul,f.map_mulVec,hm]

theorem map_traceTableProduct (f : R →+* S) (invDet : R) (gram : Matrix K K R)
    (triple : K → K → K → R) (x y : K → R) (k : K) :
    f (traceTableProduct invDet gram triple x y k) =
      traceTableProduct (f invDet) (gram.map f) (fun i j => f ∘ triple i j) (f ∘ x) (f ∘ y) k := by
  simp only [traceTableProduct,map_sum,map_mul,map_traceGramSolve,Function.comp_apply]

private theorem map_nonemptyWordCoordinates (f : R →+* S) (invDet : R) (gram : Matrix K K R)
    (triple : K → K → K → R) (generators : J → K → R) (j : J) (tail : List J) (k : K) :
    f (nonemptyWordCoordinates invDet gram triple generators j tail k) =
      nonemptyWordCoordinates (f invDet) (gram.map f) (fun i j => f ∘ triple i j)
        (fun j => f ∘ generators j) j tail k := by
  induction tail generalizing j k with
  | nil => exact map_traceGramSolve f invDet gram (generators j) k
  | cons next tail ih =>
    simp only [nonemptyWordCoordinates,map_traceTableProduct]
    rw [show f ∘ traceGramSolve invDet gram (generators j) =
      traceGramSolve (f invDet) (gram.map f) (f ∘ generators j) from
        funext (map_traceGramSolve f invDet gram (generators j))]
    rw [show f ∘ nonemptyWordCoordinates invDet gram triple generators next tail =
      nonemptyWordCoordinates (f invDet) (gram.map f) (fun i j => f ∘ triple i j)
        (fun j => f ∘ generators j) next tail from funext (ih next)]

private theorem map_wordTraceExpression (f : R →+* S)
    (size inverseSize invDet : R) (gram : Matrix K K R)
    (triple : K → K → K → R) (generators : J → K → R) (letters : List J) :
    f (wordTraceExpression size inverseSize invDet gram triple generators letters) =
      wordTraceExpression (f size) (f inverseSize) (f invDet) (gram.map f)
        (fun i j => f ∘ triple i j) (fun j => f ∘ generators j) letters := by
  cases letters with
  | nil => rfl
  | cons j tail =>
    simp only [wordTraceExpression,map_mul,map_sum,map_traceTableProduct]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    rw [show f ∘ nonemptyWordCoordinates invDet gram triple generators j tail =
      nonemptyWordCoordinates (f invDet) (gram.map f) (fun i j => f ∘ triple i j)
        (fun j => f ∘ generators j) j tail from
          funext (map_nonemptyWordCoordinates f invDet gram triple generators j tail)]
    congr 1
    funext i
    by_cases h : i = k <;> simp [Function.comp_apply,Pi.single_apply,h]

end CoordinateEvaluation

/-- The coordinates in the usual matrix-unit basis are the matrix entries. -/
theorem matrixStdBasis_repr_apply (m : Mat) (p : ι × ι) :
    (Matrix.stdBasis ℂ ι ι).repr m p = m p.1 p.2 := by
  let b := Matrix.stdBasis ℂ ι ι
  let f : Mat →ₗ[ℂ] ℂ := (Finsupp.lapply p).comp b.repr.toLinearMap
  let g : Mat →ₗ[ℂ] ℂ :=
    { toFun := fun m => m p.1 p.2, map_add' := by intros; rfl, map_smul' := by intros; rfl }
  have eq : f = g := by
    apply b.ext
    rintro ⟨i,j⟩
    change b.repr (b (i,j)) p = (b (i,j)) p.1 p.2
    rw [Module.Basis.repr_self]
    rcases p with ⟨p,q⟩
    simp [b,Matrix.stdBasis_eq_single,Matrix.single,Prod.mk.injEq,
      Finsupp.single_apply,eq_comm]
  exact DFunLike.congr_fun eq m

/-- The diagonal trace of left multiplication on the full matrix
algebra equals the matrix size times the ordinary trace. -/
theorem trace_linearMap_matrixLeftMul (a : Mat) :
    LinearMap.trace ℂ Mat (Algebra.lmul ℂ Mat a) =
      (Fintype.card ι : ℂ) * a.trace := by
  let b := Matrix.stdBasis ℂ ι ι
  rw [LinearMap.trace_eq_matrix_trace ℂ b]
  unfold Matrix.trace Matrix.diag
  simp only [LinearMap.toMatrix_apply,matrixStdBasis_repr_apply,b,Algebra.coe_lmul_eq_mul,
    LinearMap.mul_apply']
  rw [Fintype.sum_prod_type]
  have diag (i j : ι) : (a * (Matrix.stdBasis ℂ ι ι) (i,j)) i j = a i i := by
    simp [Matrix.stdBasis_eq_single,Matrix.single,Matrix.mul_apply,mul_ite]
  simp only [diag,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← Finset.mul_sum,Matrix.trace,Matrix.diag]

section Recovery

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

local notation "Vec" => (K → ℂ)

theorem traceGramSolve_eq_inverse (gram : Matrix K K ℂ) (h : gram.det ≠ 0) (v : Vec) :
    traceGramSolve gram.det⁻¹ gram v = gram⁻¹.mulVec v := by
  have hd := isUnit_iff_ne_zero.mpr h
  rw [Matrix.nonsing_inv_apply _ hd,Matrix.smul_mulVec,Units.val_inv_eq_inv_val,hd.unit_spec]
  rfl

theorem traceTableProduct_coordinates (b : Module.Basis K ℂ Mat) (gram : Matrix K K ℂ)
    (h : gram.det ≠ 0) (triple : K → K → K → ℂ) (x y : Vec) :
    b.equivFun.symm (traceTableProduct gram.det⁻¹ gram triple x y) =
      reconstructBilinearMultiplication b gram triple (b.equivFun.symm x) (b.equivFun.symm y) := by
  rw [reconstructBilinearMultiplication_apply]
  simp only [reconstructMultiplication,LinearEquiv.apply_symm_apply,reconstructMatrixFromTraces,
    ← map_smul,← map_sum]
  congr 1
  funext k
  simp only [traceTableProduct,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,traceGramSolve_eq_inverse gram h]

variable [Nonempty K] [Nonempty ι]

set_option maxHeartbeats 2900000 in
/-- The adjugate formula computes the trace of every word wherever the
trace Gram matrix of the chosen word frame is invertible. -/
theorem wordTraceExpression_of_wordTraceData (b : Module.Basis K ℂ Mat) (frame : K → FreeMonoid J)
    (u : J → Mat) (h : (wordTraceData frame u).1.1.det ≠ 0) (letters : List J) :
    let d := wordTraceData frame u
    wordTraceExpression (Fintype.card ι : ℂ) (Fintype.card ι : ℂ)⁻¹
      d.1.1.det⁻¹ d.1.1 d.1.2 d.2 letters =
      (matrixWordValue u (FreeMonoid.ofList letters)).trace := by
  let d := wordTraceData frame u
  let gram := d.1.1
  let e := wordFrameEvaluation b (matrixWordValue u ∘ frame) h
  let ev : Vec ≃ₗ[ℂ] Mat := b.equivFun.symm.trans e
  let mult := reconstructBilinearMultiplication b gram d.1.2
  let product := traceTableProduct gram.det⁻¹ gram d.1.2
  let gen j := traceGramSolve gram.det⁻¹ gram (d.2 j)
  obtain ⟨mul_e,gen_e⟩ := wordTraceData_reconstructs b frame u h
  have gen_eq (j : J) : ev (gen j) = u j := by
    change e (b.equivFun.symm (traceGramSolve gram.det⁻¹ gram (d.2 j))) = u j
    rw [traceGramSolve_eq_inverse gram h]
    exact gen_e j
  have product_eq (x y : Vec) : ev (product x y) = ev x * ev y := by
    change e (b.equivFun.symm (traceTableProduct gram.det⁻¹ gram d.1.2 x y)) =
      e (b.equivFun.symm x) * e (b.equivFun.symm y)
    rw [traceTableProduct_coordinates b gram h]
    exact mul_e _ _
  have word_eq (j : J) (tail : List J) :
      ev (nonemptyWordCoordinates gram.det⁻¹ gram d.1.2 d.2 j tail) =
        matrixWordValue u (FreeMonoid.ofList (j :: tail)) := by
    induction tail generalizing j with
    | nil =>
      simpa only [nonemptyWordCoordinates,FreeMonoid.ofList_singleton,matrixWordValue_of] using gen_eq j
    | cons k tail ih =>
      change ev (product (gen j) (nonemptyWordCoordinates gram.det⁻¹ gram d.1.2 d.2 k tail)) = _
      rw [product_eq,gen_eq,ih]
      simp only [FreeMonoid.ofList_cons,map_mul,matrixWordValue_of]
  have leftTrace (x : Vec) : (∑ k, product x (Pi.single k 1) k) =
      (Fintype.card ι : ℂ) * (ev x).trace := by
    let T : Vec →ₗ[ℂ] Vec := b.equivFun.conj (mult (b.equivFun.symm x)).toLinearMap
    have evalT (y : Vec) : T y = product x y := by
      apply b.equivFun.symm.injective
      rw [traceTableProduct_coordinates b gram h]
      change b.equivFun.symm (b.equivFun (mult (b.equivFun.symm x) (b.equivFun.symm y))) = _
      exact b.equivFun.symm_apply_apply _
    have evT : ev.conj T = Algebra.lmul ℂ Mat (ev x) := by
      apply LinearMap.ext
      intro a
      rw [LinearEquiv.conj_apply_apply,evalT,product_eq,ev.apply_symm_apply,Algebra.coe_lmul_eq_mul,
        LinearMap.mul_apply']
    rw [← trace_linearMap_matrixLeftMul,← evT,LinearMap.trace_conj',
      LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ K)]
    simp only [Matrix.trace,Matrix.diag,LinearMap.toMatrix_apply,Pi.basisFun_repr,Pi.basisFun_apply,evalT]
  change wordTraceExpression (Fintype.card ι : ℂ) (Fintype.card ι : ℂ)⁻¹
    gram.det⁻¹ gram d.1.2 d.2 letters = (matrixWordValue u (FreeMonoid.ofList letters)).trace
  cases letters with
  | nil => simp [wordTraceExpression,Matrix.trace,Matrix.diag]
  | cons j tail =>
    change (Fintype.card ι : ℂ)⁻¹ *
      (∑ k, product (nonemptyWordCoordinates gram.det⁻¹ gram d.1.2 d.2 j tail) (Pi.single k 1) k) = _
    have nz : (Fintype.card ι : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [leftTrace,word_eq,← mul_assoc,inv_mul_cancel₀ nz,one_mul]

end Recovery

/-- The entries of a finite trace table, together with a variable for the
inverse Gram determinant. The latter represents localization. -/
abbrev LocalizedTraceVariable (K J : Type*) :=
  Option ((K × K) ⊕ ((K × K × K) ⊕ (J × K)))

/-- Specialize the coordinate variables at a trace table. -/
def localizedTraceVariableValue (d : WordTraceTable K J) : LocalizedTraceVariable K J → ℂ
  | none => d.1.1.det⁻¹
  | some (.inl (i,j)) => d.1.1 i j
  | some (.inr (.inl (i,j,k))) => d.1.2 i j k
  | some (.inr (.inr (j,k))) => d.2 j k

/-- A polynomial computing a word trace from the localized table. -/
def localizedWordTracePolynomial (matrixSize : ℕ) (w : FreeMonoid J) :
    MvPolynomial (LocalizedTraceVariable K J) ℂ :=
  wordTraceExpression (MvPolynomial.C (matrixSize : ℂ)) (MvPolynomial.C ((matrixSize : ℂ)⁻¹))
    (MvPolynomial.X none)
    (Matrix.of fun i j => MvPolynomial.X (some (.inl (i,j))))
    (fun i j k => MvPolynomial.X (some (.inr (.inl (i,j,k)))))
    (fun j k => MvPolynomial.X (some (.inr (.inr (j,k))))) w.toList

private theorem eval_localizedWordTracePolynomial (matrixSize : ℕ) (w : FreeMonoid J)
    (d : WordTraceTable K J) :
    MvPolynomial.aeval (localizedTraceVariableValue d) (localizedWordTracePolynomial matrixSize w) =
      wordTraceExpression (matrixSize : ℂ) (matrixSize : ℂ)⁻¹
        d.1.1.det⁻¹ d.1.1 d.1.2 d.2 w.toList := by
  let eval : MvPolynomial (LocalizedTraceVariable K J) ℂ →+* ℂ :=
    (MvPolynomial.aeval (localizedTraceVariableValue d)).toRingHom
  change eval (localizedWordTracePolynomial matrixSize w) = _
  rw [localizedWordTracePolynomial,map_wordTraceExpression]
  have coefficients (z : ℂ) : eval (MvPolynomial.C z) = z := by
    simp [eval,MvPolynomial.aeval_C]
  have entries : (Matrix.of fun i j => MvPolynomial.X (some (.inl (i,j)))).map eval = d.1.1 := by
    ext i j
    simp [eval,localizedTraceVariableValue]
  simp only [coefficients,entries,Function.comp_apply]
  have var (v : LocalizedTraceVariable K J) :
      eval (MvPolynomial.X v) = localizedTraceVariableValue d v := MvPolynomial.aeval_X _ _
  simp only [Function.comp_def,var,localizedTraceVariableValue]

variable [Nonempty K] [Nonempty ι]

/-- Every word trace is a polynomial in the finite table entries and the
inverse Gram determinant on the full-rank word-frame locus. -/
theorem localizedWordTracePolynomial_eval (b : Module.Basis K ℂ Mat) (frame : K → FreeMonoid J)
    (u : J → Mat) (h : (wordTraceData frame u).1.1.det ≠ 0) (w : FreeMonoid J) :
    MvPolynomial.aeval (localizedTraceVariableValue (wordTraceData frame u))
      (localizedWordTracePolynomial (K := K) (Fintype.card ι) w) = (matrixWordValue u w).trace := by
  rw [eval_localizedWordTracePolynomial]
  simpa only [FreeMonoid.ofList_toList] using wordTraceExpression_of_wordTraceData b frame u h w.toList

/-- The inverse Gram determinant and the full family of trace functions. -/
def localizedWordTraceValue (frame : K → FreeMonoid J) (u : J → Mat) : Option (FreeMonoid J) → ℂ
  | none => (wordTraceData frame u).1.1.det⁻¹
  | some w => (matrixWordValue u w).trace

def localizedTraceVariableWord (frame : K → FreeMonoid J) :
    LocalizedTraceVariable K J → Option (FreeMonoid J)
  | none => none
  | some (.inl (i,j)) => some (frame i * frame j)
  | some (.inr (.inl (i,j,k))) => some (frame k * (frame i * frame j))
  | some (.inr (.inr (j,k))) => some (frame k * FreeMonoid.of j)

omit [Nonempty K] [Nonempty ι] in
theorem localizedTraceVariableValue_eq_wordTrace (frame : K → FreeMonoid J)
    (u : J → Mat) (v : LocalizedTraceVariable K J) :
    localizedTraceVariableValue (wordTraceData frame u) v =
      localizedWordTraceValue frame u (localizedTraceVariableWord frame v) := by
  rcases v with _ | (⟨i,j⟩ | ⟨i,j,k⟩ | ⟨j,k⟩)
  · rfl
  · simp [localizedTraceVariableValue,localizedTraceVariableWord,localizedWordTraceValue,
      wordTraceData,wordTraceGram,Function.comp_apply,map_mul]
  · rfl
  · rfl

/-- On any family of matrix tuples with an invertible trace Gram
matrix, the finite table generates the localized trace algebra. -/
theorem adjoin_localizedWordTrace_eq_adjoin_traceTable {X : Type*}
    (b : Module.Basis K ℂ Mat) (frame : K → FreeMonoid J) (tuple : X → J → Mat)
    (h : ∀ x, (wordTraceData frame (tuple x)).1.1.det ≠ 0) :
    Algebra.adjoin ℂ (Set.range fun w x => localizedWordTraceValue frame (tuple x) w) =
      Algebra.adjoin ℂ (Set.range fun v x => localizedTraceVariableValue (wordTraceData frame (tuple x)) v) := by
  apply le_antisymm
  · apply Algebra.adjoin_le
    rintro _ ⟨w,rfl⟩
    cases w with
    | none => exact Algebra.subset_adjoin ⟨none,rfl⟩
    | some w =>
      rw [Algebra.adjoin_range_eq_range_aeval]
      refine ⟨localizedWordTracePolynomial (K := K) (Fintype.card ι) w,?_⟩
      funext x
      let get : (X → ℂ) →ₐ[ℂ] ℂ := Pi.evalAlgHom ℂ (fun _ : X => ℂ) x
      change get (MvPolynomial.aeval _ _) = _
      rw [MvPolynomial.comp_aeval_apply]
      exact localizedWordTracePolynomial_eval b frame (tuple x) (h x) w
  · apply Algebra.adjoin_mono
    rintro _ ⟨v,rfl⟩
    exact ⟨localizedTraceVariableWord frame v,funext fun x =>
      (localizedTraceVariableValue_eq_wordTrace frame (tuple x) v).symm⟩

end NonlinearHodge.PaperGeometry.RelativeHolonomy
