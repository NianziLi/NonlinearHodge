import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.FreeMonoid.Basic
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Matrix.PEquiv

/-! # Trace differentials and infinitesimal conjugation -/

noncomputable section

open scoped BigOperators

namespace NonlinearHodge.PaperGeometry.RelativeHolonomy

variable {ι J : Type*} [Fintype ι] [DecidableEq ι]

local notation "Mat" => Matrix ι ι ℂ

private theorem trace_mul_single (a : Mat) (i j : ι) :
    Matrix.trace (a * Matrix.single j i 1) = a i j := by
  simp [Matrix.trace_mul_single]

/-- A derivation of the full matrix algebra is a commutator. -/
theorem matrixDerivation_is_commutator [Nonempty ι]
    (D : Mat →ₗ[ℂ] Mat) (product : ∀ a b, D (a * b) = D a * b + a * D b) :
    ∃ z : Mat, ∀ a, D a = z * a - a * z := by
  let p : ι := Classical.choice ‹Nonempty ι›
  let E (j : ι) : Mat := Matrix.single j p 1
  let z : Mat := fun i j => D (E j) i p
  have split (a : Mat) (j : ι) : a * E j = ∑ k, a k j • E k := by
    ext i l
    by_cases hl : p = l
    · subst l
      simp [E, Matrix.mul_apply, Matrix.single, mul_ite, ite_and, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    · simp [E, Matrix.mul_apply, Matrix.single, mul_ite, ite_and, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, hl, Ne.symm hl]
  have eval (a : Mat) (j i : ι) : (a * E j) i p = a i j := by
    simp [E, Matrix.mul_apply, Matrix.single, mul_ite, ite_and, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  refine ⟨z,fun a => ?_⟩
  ext i j
  have first : D (a * E j) i p = (z * a) i j := by
    rw [split,map_sum]
    simp only [map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun k _ => mul_comm (a k j) (D (E k) i p)
  have last : (a * D (E j)) i p = (a * z) i j := rfl
  have eq := congrArg (fun m : Mat => m i p) (product a (E j))
  change D (a * E j) i p = (D a * E j) i p + (a * D (E j)) i p at eq
  rw [first,eval,last] at eq
  change D a i j = (z * a) i j - (a * z) i j
  exact eq.symm ▸ (add_sub_cancel_right (D a i j) ((a * z) i j)).symm

/-- The matrix represented by a word in the chosen generators. -/
def matrixWordValue (u : J → Mat) : FreeMonoid J →* Mat :=
  FreeMonoid.lift u

private def matrixWordJet (u v : J → Mat) : FreeMonoid J →* TrivSqZeroExt Mat Mat :=
  FreeMonoid.lift fun j => ⟨u j,v j⟩

/-- The first-order variation of a word. The square-zero extension
implements the product rule for noncommuting matrix factors. -/
def matrixWordVariation (u v : J → Mat) (w : FreeMonoid J) : Mat :=
  (matrixWordJet u v w).snd

private theorem matrixWordJet_fst (u v : J → Mat) (w : FreeMonoid J) :
    (matrixWordJet u v w).fst = matrixWordValue u w := by
  induction w using FreeMonoid.inductionOn with
  | one => simp [matrixWordJet,matrixWordValue]
  | of j => rfl
  | mul a b ihA ihB =>
      rw [map_mul,map_mul,TrivSqZeroExt.fst_mul,ihA,ihB]

@[simp] theorem matrixWordVariation_one (u v : J → Mat) :
    matrixWordVariation u v 1 = 0 := by simp [matrixWordVariation,matrixWordJet]

@[simp] theorem matrixWordVariation_of (u v : J → Mat) (j : J) :
    matrixWordVariation u v (FreeMonoid.of j) = v j := by rfl

@[simp] theorem matrixWordValue_of (u : J → Mat) (j : J) :
    matrixWordValue u (FreeMonoid.of j) = u j := by simp [matrixWordValue]

theorem matrixWordVariation_mul (u v : J → Mat) (a b : FreeMonoid J) :
    matrixWordVariation u v (a * b) =
      matrixWordVariation u v a * matrixWordValue u b + matrixWordValue u a * matrixWordVariation u v b := by
  unfold matrixWordVariation
  rw [map_mul,TrivSqZeroExt.snd_mul,matrixWordJet_fst,matrixWordJet_fst,add_comm]
  rfl

/-- Conjugating the generators conjugates the matrix of every word. -/
theorem matrixWordValue_conj (u : J → Mat) (a : Matˣ) (w : FreeMonoid J) :
    matrixWordValue (fun j => (a : Mat) * u j * (↑a⁻¹ : Mat)) w =
      (a : Mat) * matrixWordValue u w * (↑a⁻¹ : Mat) := by
  induction w using FreeMonoid.inductionOn with
  | one => simp only [map_one,mul_one,← Units.val_mul,mul_inv_cancel,Units.val_one]
  | of j => simp
  | mul x y hx hy =>
      rw [map_mul,map_mul,hx,hy]
      simp only [mul_assoc]
      rw [← mul_assoc (↑a⁻¹ : Mat) (a : Mat),← Units.val_mul,inv_mul_cancel,Units.val_one,one_mul]

private theorem trace_conjugation_variation (u : J → Mat) (z : Mat) (w : FreeMonoid J) :
    matrixWordVariation u (fun j => z * u j - u j * z) w =
      z * matrixWordValue u w - matrixWordValue u w * z := by
  induction w using FreeMonoid.inductionOn with
  | one => simp [matrixWordVariation,matrixWordJet,matrixWordValue]
  | of j => simp
  | mul a b ihA ihB =>
      unfold matrixWordVariation at *
      rw [map_mul,TrivSqZeroExt.snd_mul,matrixWordJet_fst,matrixWordJet_fst,map_mul]
      change matrixWordValue u a * (matrixWordJet u _ b).snd +
        (matrixWordJet u _ a).snd * matrixWordValue u b = _
      rw [ihA,ihB]
      noncomm_ring

/-- For a tuple whose words span the full complex matrix algebra,
the common kernel of the trace-word differentials is precisely the
space of infinitesimal simultaneous conjugations. -/
theorem traceWordVariation_zero_iff_conjugation [Nonempty ι]
    (u v : J → Mat)
    (spans : Submodule.span ℂ (Set.range (matrixWordValue u)) = ⊤) :
    (∀ w : FreeMonoid J, Matrix.trace (matrixWordVariation u v w) = 0) ↔
      ∃ z : Mat, ∀ j, v j = z * u j - u j * z := by
  constructor
  · intro stationary
    let lift := MonoidAlgebra.lift ℂ (TrivSqZeroExt Mat Mat) (FreeMonoid J) (matrixWordJet u v)
    let eval : MonoidAlgebra ℂ (FreeMonoid J) →ₗ[ℂ] Mat :=
      ((TrivSqZeroExt.fstHom ℂ Mat Mat).comp lift).toLinearMap
    let var : MonoidAlgebra ℂ (FreeMonoid J) →ₗ[ℂ] Mat :=
      ((TrivSqZeroExt.sndHom Mat Mat).restrictScalars ℂ).comp lift.toLinearMap
    have evalOf (w : FreeMonoid J) :
        eval (MonoidAlgebra.of ℂ (FreeMonoid J) w) = matrixWordValue u w := by
      change (lift (MonoidAlgebra.of ℂ (FreeMonoid J) w)).fst = _
      rw [MonoidAlgebra.lift_of,matrixWordJet_fst]
    have varOf (w : FreeMonoid J) :
        var (MonoidAlgebra.of ℂ (FreeMonoid J) w) = matrixWordVariation u v w := by
      change (lift (MonoidAlgebra.of ℂ (FreeMonoid J) w)).snd = _
      rw [MonoidAlgebra.lift_of]
      rfl
    have surj : Function.Surjective eval := by
      apply LinearMap.range_eq_top.mp
      apply top_unique
      rw [← spans]
      exact Submodule.span_le.mpr (by rintro _ ⟨w,rfl⟩; exact ⟨_,evalOf w⟩)
    have evalMul (a b : MonoidAlgebra ℂ (FreeMonoid J)) : eval (a * b) = eval a * eval b :=
      map_mul ((TrivSqZeroExt.fstHom ℂ Mat Mat).comp lift) a b
    have varMul (a b : MonoidAlgebra ℂ (FreeMonoid J)) :
        var (a * b) = eval a * var b + var a * eval b := by
      change (lift (a * b)).snd = (lift a).fst * (lift b).snd + (lift a).snd * (lift b).fst
      rw [map_mul]
      rfl
    have allTraces (a : MonoidAlgebra ℂ (FreeMonoid J)) : Matrix.trace (var a) = 0 := by
      classical
      induction a using MonoidAlgebra.induction_linear with
      | zero => rw [map_zero,Matrix.trace_zero]
      | add a b ha hb => rw [map_add,Matrix.trace_add,ha,hb,add_zero]
      | single w c =>
          change Matrix.trace (var (MonoidAlgebra.single w c)) = 0
          rw [show MonoidAlgebra.single w c = c • MonoidAlgebra.of ℂ (FreeMonoid J) w by
            simp [MonoidAlgebra.of,MonoidAlgebra.smul_single]]
          rw [map_smul,varOf,Matrix.trace_smul,stationary,smul_zero]
    have ker : LinearMap.ker eval ≤ LinearMap.ker var := by
      intro a ha
      change eval a = 0 at ha
      change var a = 0
      ext i j
      obtain ⟨b,hb⟩ := surj (Matrix.single j i 1)
      have ht := allTraces (a * b)
      change var a i j = 0
      rwa [varMul,ha,zero_mul,zero_add,hb,trace_mul_single] at ht
    let e := eval.quotKerEquivOfSurjective surj
    let D : Mat →ₗ[ℂ] Mat := ((LinearMap.ker eval).liftQ var ker).comp e.symm.toLinearMap
    have desc (a : MonoidAlgebra ℂ (FreeMonoid J)) : D (eval a) = var a := by
      change (LinearMap.ker eval).liftQ var ker (e.symm (eval a)) = _
      rw [show eval a = e ((LinearMap.ker eval).mkQ a) from rfl,e.symm_apply_apply]
      rfl
    have dMul (a b : Mat) : D (a * b) = D a * b + a * D b := by
      obtain ⟨x,rfl⟩ := surj a
      obtain ⟨y,rfl⟩ := surj b
      rw [← evalMul,desc,desc,desc,varMul,add_comm]
    obtain ⟨z,hz⟩ := matrixDerivation_is_commutator D dMul
    refine ⟨z,fun j => ?_⟩
    have h := hz (eval (MonoidAlgebra.of ℂ (FreeMonoid J) (FreeMonoid.of j)))
    rw [desc,varOf,evalOf] at h
    simpa only [matrixWordValue_of,matrixWordVariation_of] using h
  · rintro ⟨z,hz⟩ w
    have hv : v = fun j => z * u j - u j * z := funext hz
    rw [hv,trace_conjugation_variation,Matrix.trace_sub,Matrix.trace_mul_comm,sub_self]

/-- Scalar shifts of the infinitesimal conjugator preserve its
commutator, so it can be chosen traceless. -/
theorem traceWordVariation_zero_iff_traceless_commutator [Nonempty ι]
    (u v : J → Mat)
    (spans : Submodule.span ℂ (Set.range (matrixWordValue u)) = ⊤) :
    (∀ w : FreeMonoid J, Matrix.trace (matrixWordVariation u v w) = 0) ↔
      ∃ z : Mat, Matrix.trace z = 0 ∧ ∀ j, v j = z * u j - u j * z := by
  rw [traceWordVariation_zero_iff_conjugation u v spans]
  constructor
  · rintro ⟨z,hz⟩
    let c := Matrix.trace z / (Fintype.card ι : ℂ)
    let z₀ : Mat := z - c • 1
    have nonzero : (Fintype.card ι : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    refine ⟨z₀, ?_, fun j => ?_⟩
    · change Matrix.trace (z - c • 1) = 0
      rw [Matrix.trace_sub,Matrix.trace_smul,Matrix.trace_one,smul_eq_mul,
        show c * (Fintype.card ι : ℂ) = Matrix.trace z from div_mul_cancel₀ _ nonzero,sub_self]
    · rw [hz]
      change _ = (z - c • 1) * u j - u j * (z - c • 1)
      rw [sub_mul,mul_sub,smul_mul_assoc,mul_smul_comm,one_mul,mul_one]
      abel
  · rintro ⟨z,_,hz⟩
    exact ⟨z,hz⟩

/-- The differential of a trace-word function, linear in the tuple
of generator derivatives. -/
def traceWordDifferential (u : J → Mat) (w : FreeMonoid J) : (J → Mat) →ₗ[ℂ] ℂ where
  toFun v := Matrix.trace (matrixWordVariation u v w)
  map_add' v z := by
    have add : matrixWordVariation u (v + z) w =
        matrixWordVariation u v w + matrixWordVariation u z w := by
      induction w using FreeMonoid.inductionOn with
      | one => simp
      | of j => simp
      | mul a b ha hb =>
          simp only [matrixWordVariation_mul,ha,hb]
          noncomm_ring
    rw [add,Matrix.trace_add]
  map_smul' c v := by
    have smul : matrixWordVariation u (c • v) w = c • matrixWordVariation u v w := by
      induction w using FreeMonoid.inductionOn with
      | one => simp
      | of j => simp
      | mul a b ha hb =>
          simp only [matrixWordVariation_mul,ha,hb,smul_mul_assoc,mul_smul_comm,smul_add]
    rw [smul,Matrix.trace_smul]
    rfl

/-- Finitely many trace words suffice to test stationarity. The same
finite family works for every tangent vector at the given tuple. -/
theorem exists_finite_traceWordDifferentials [Finite J] (u : J → Mat) :
    ∃ k : ℕ, ∃ word : Fin k → FreeMonoid J, ∀ v : J → Mat,
      (∀ j, traceWordDifferential u (word j) v = 0) ↔
        ∀ w : FreeMonoid J, traceWordDifferential u w v = 0 := by
  classical
  letI := Fintype.ofFinite J
  let test := traceWordDifferential u
  let S := Set.range test
  obtain ⟨f,hf,spans,_⟩ := Submodule.exists_fun_fin_finrank_span_eq ℂ S
  choose word eq using hf
  refine ⟨_,word,fun v => ⟨?_,fun h j => h (word j)⟩⟩
  intro finite w
  let K := LinearMap.ker (LinearMap.applyₗ (R := ℂ) (M₂ := ℂ) v)
  have sub : Submodule.span ℂ (Set.range f) ≤ K :=
    Submodule.span_le.mpr (by
      rintro _ ⟨i,rfl⟩
      change f i v = 0
      rw [← eq i]
      exact finite i)
  have mem : test w ∈ Submodule.span ℂ (Set.range f) := by
    rw [spans]
    exact Submodule.subset_span (Set.mem_range_self w)
  exact sub mem

private theorem matrixWordEval_surjective (u : J → Mat)
    (spans : Submodule.span ℂ (Set.range (matrixWordValue u)) = ⊤) :
    Function.Surjective (MonoidAlgebra.lift ℂ Mat (FreeMonoid J) (matrixWordValue u)) := by
  let a := MonoidAlgebra.lift ℂ Mat (FreeMonoid J) (matrixWordValue u)
  change Function.Surjective a.toLinearMap
  apply LinearMap.range_eq_top.mp
  apply top_unique
  rw [← spans]
  apply Submodule.span_le.mpr
  rintro _ ⟨w,rfl⟩
  refine ⟨MonoidAlgebra.of ℂ (FreeMonoid J) w,?_⟩
  exact MonoidAlgebra.lift_of _ _

/-- Equality of all trace words for two matrix-generating tuples
induces an algebra automorphism carrying one tuple to the other. -/
theorem exists_matrixAlgEquiv_of_traceWords_eq (u v : J → Mat)
    (spanU : Submodule.span ℂ (Set.range (matrixWordValue u)) = ⊤)
    (spanV : Submodule.span ℂ (Set.range (matrixWordValue v)) = ⊤)
    (traceEq : ∀ w, Matrix.trace (matrixWordValue u w) = Matrix.trace (matrixWordValue v w)) :
    ∃ f : Mat ≃ₐ[ℂ] Mat, ∀ j, f (u j) = v j := by
  let P := MonoidAlgebra ℂ (FreeMonoid J)
  let ev (x : J → Mat) : P →ₐ[ℂ] Mat := MonoidAlgebra.lift ℂ Mat (FreeMonoid J) (matrixWordValue x)
  have agree (p : P) : Matrix.trace (ev u p) = Matrix.trace (ev v p) := by
    classical
    induction p using MonoidAlgebra.induction_linear with
    | zero => rw [map_zero,map_zero]
    | add a b ha hb => rw [map_add,map_add,Matrix.trace_add,Matrix.trace_add,ha,hb]
    | single w c =>
        change Matrix.trace (ev u (MonoidAlgebra.single w c)) = Matrix.trace (ev v (MonoidAlgebra.single w c))
        have value (x : J → Mat) : ev x (MonoidAlgebra.single w c) = c • matrixWordValue x w :=
          MonoidAlgebra.lift_single _ _ _
        rw [value,value,Matrix.trace_smul,Matrix.trace_smul,traceEq]
  have kerLe (a b : P →ₐ[ℂ] Mat) (ontoB : Function.Surjective b)
      (eq : ∀ p, Matrix.trace (a p) = Matrix.trace (b p)) :
      LinearMap.ker a.toLinearMap ≤ LinearMap.ker b.toLinearMap := by
    intro p hp
    change a p = 0 at hp
    change b p = 0
    ext i j
    obtain ⟨q,hq⟩ := ontoB (Matrix.single j i 1)
    have h := (eq (p * q)).symm
    rw [map_mul,map_mul,hp,zero_mul,Matrix.trace_zero,hq,trace_mul_single] at h
    exact h
  have ontoU : Function.Surjective (ev u) := matrixWordEval_surjective u spanU
  have ontoV : Function.Surjective (ev v) := matrixWordEval_surjective v spanV
  let a := (ev u).toLinearMap
  let b := (ev v).toLinearMap
  have kerEq : LinearMap.ker a = LinearMap.ker b :=
    le_antisymm (kerLe _ _ ontoV agree) (kerLe _ _ ontoU (fun p => (agree p).symm))
  let eu := a.quotKerEquivOfSurjective ontoU
  let ev' := b.quotKerEquivOfSurjective ontoV
  let mid := Submodule.quotEquivOfEq _ _ kerEq
  let e := eu.symm.trans (mid.trans ev')
  have desc (p : P) : e (ev u p) = ev v p := by
    change ev' (mid (eu.symm (eu ((LinearMap.ker a).mkQ p)))) = _
    rw [eu.symm_apply_apply]
    change ev' ((Submodule.quotEquivOfEq _ _ kerEq) (Submodule.Quotient.mk p)) = _
    rw [Submodule.quotEquivOfEq_mk]
    rfl
  let F : Mat →ₐ[ℂ] Mat :=
    { toFun := e
      map_zero' := e.map_zero
      map_one' := by simpa only [map_one] using desc (1 : P)
      map_add' := e.map_add
      map_mul' := by
        intro x y
        obtain ⟨p,rfl⟩ := ontoU x
        obtain ⟨q,rfl⟩ := ontoU y
        rw [← map_mul,desc,map_mul,desc,desc]
      commutes' := by
        intro c
        simpa only [AlgHom.commutes] using desc (algebraMap ℂ P c) }
  refine ⟨AlgEquiv.ofBijective F e.bijective,fun j => ?_⟩
  have h := desc (MonoidAlgebra.of ℂ (FreeMonoid J) (FreeMonoid.of j))
  have value (x : J → Mat) : ev x (MonoidAlgebra.of ℂ (FreeMonoid J) (FreeMonoid.of j)) = x j := by
    change (MonoidAlgebra.lift ℂ Mat (FreeMonoid J) (matrixWordValue x)) _ = _
    rw [MonoidAlgebra.lift_of,matrixWordValue_of]
  change e (u j) = v j
  exact (congrArg e (value u).symm).trans (h.trans (value v))

end NonlinearHodge.PaperGeometry.RelativeHolonomy
