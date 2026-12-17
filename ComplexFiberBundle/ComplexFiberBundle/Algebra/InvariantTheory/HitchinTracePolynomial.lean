import ComplexFiberBundle.Algebra.InvariantTheory.HitchinTraceOrbitSeparation
import Mathlib.RingTheory.Polynomial.Basic

/-! # Finite polynomial coordinates from traces of words -/

noncomputable section

open Set

namespace NonlinearHodge.PaperGeometry.RelativeHolonomy

variable {ι J : Type*} [Fintype ι] [DecidableEq ι]

local notation "Mat" => Matrix ι ι ℂ

/-- Finitely many word traces distinguish all trace characters of
matrix tuples with a fixed finite generator set and matrix size.
The words are independent of the tuples. -/
theorem exists_finite_traceWords_eq_iff [Finite J] :
    ∃ W : Finset (FreeMonoid J), ∀ u v : J → Mat,
      (∀ w ∈ W, Matrix.trace (matrixWordValue u w) = Matrix.trace (matrixWordValue v w)) ↔
        ∀ w, Matrix.trace (matrixWordValue u w) = Matrix.trace (matrixWordValue v w) := by
  classical
  let R := MvPolynomial (Bool × J × ι × ι) ℂ
  let universal (b : Bool) (j : J) : Matrix ι ι R := Matrix.of fun i k =>
    MvPolynomial.X (b,j,i,k)
  let word (b : Bool) : FreeMonoid J →* Matrix ι ι R := FreeMonoid.lift (universal b)
  let diff (w : FreeMonoid J) := Matrix.trace (word true w) - Matrix.trace (word false w)
  let gen (w : FreeMonoid J) : Ideal R := Ideal.span {diff w}
  have compact : IsCompactElement (⨆ w, gen w) :=
    (Submodule.fg_iff_compact _).mp (IsNoetherian.noetherian _)
  obtain ⟨W,hW⟩ := compact.exists_finset_of_le_iSup gen le_rfl
  refine ⟨W,fun u v => ⟨?_,fun h w _ => h w⟩⟩
  intro small
  let values : Bool → J → Mat := fun b => if b then u else v
  let ev : R →+* ℂ := MvPolynomial.eval (fun p : Bool × J × ι × ι =>
    values p.1 p.2.1 p.2.2.1 p.2.2.2)
  have evalWord (b : Bool) (w : FreeMonoid J) :
      (word b w).map ev = matrixWordValue (values b) w := by
    induction w using FreeMonoid.inductionOn with
    | one => rw [map_one,map_one,Matrix.map_one ev ev.map_zero ev.map_one]
    | of j =>
        change (FreeMonoid.lift (universal b) (FreeMonoid.of j)).map ev = _
        rw [FreeMonoid.lift_eval_of,matrixWordValue_of]
        ext i k
        exact MvPolynomial.eval_X _
    | mul a c ha hc =>
        rw [map_mul,map_mul,Matrix.map_mul,ha,hc]
  have evalDiff (w : FreeMonoid J) :
      ev (diff w) = Matrix.trace (matrixWordValue u w) - Matrix.trace (matrixWordValue v w) := by
    change ev (Matrix.trace (word true w) - Matrix.trace (word false w)) = _
    rw [map_sub,AddMonoidHom.map_trace ev,AddMonoidHom.map_trace ev]
    change Matrix.trace ((word true w).map ev) - Matrix.trace ((word false w).map ev) = _
    rw [evalWord,evalWord]
    simp [values]
  have contained : (⨆ w ∈ W, gen w) ≤ RingHom.ker ev := by
    apply iSup_le
    intro w
    apply iSup_le
    intro hw
    apply Ideal.span_le.2
    intro p hp
    have he : p = diff w := hp
    change ev p = 0
    rw [he,evalDiff,small w hw,sub_self]
  intro w
  have belongs : diff w ∈ ⨆ a, gen a :=
    (le_iSup gen w) (Ideal.subset_span (Set.mem_singleton (diff w)))
  have vanishes : ev (diff w) = 0 := contained (hW belongs)
  rw [evalDiff] at vanishes
  exact sub_eq_zero.mp vanishes

section Surface

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- A fixed finite family of polynomial trace functions separates
the orbit classes of irreducible determinant-one surface tuples. -/
theorem exists_finite_traceWords_separate_irreducible_surfaces [Nonempty ι] (g : ℕ) :
    ∃ W : Finset (FreeMonoid (Fin g × Bool)),
      ∀ x y : RepresentedSurface g (determinantOneMatrixUnits ι),
        (∀ S : Submodule ℂ (ι → ℂ),
          (∀ j v, v ∈ S → ((x.val j).val : Mat).mulVec v ∈ S) → S = ⊥ ∨ S = ⊤) →
        (∀ S : Submodule ℂ (ι → ℂ),
          (∀ j v, v ∈ S → ((y.val j).val : Mat).mulVec v ∈ S) → S = ⊥ ∨ S = ⊤) →
        ((∀ w ∈ W,
          representedSurface_traceWord (determinantOneMatrixUnits ι) w (HitchinSlice.orbitMk x) =
          representedSurface_traceWord (determinantOneMatrixUnits ι) w (HitchinSlice.orbitMk y)) ↔
            HitchinSlice.orbitMk (G := determinantOneMatrixUnits ι) x = HitchinSlice.orbitMk y) := by
  obtain ⟨W,hW⟩ := exists_finite_traceWords_eq_iff (ι := ι) (J := Fin g × Bool)
  refine ⟨W,fun x y hx hy => ?_⟩
  exact (hW (fun j => (x.val j).val.val) (fun j => (y.val j).val.val)).trans
    (representedSurface_traceWords_eq_iff_orbit_eq_of_irreducible x y hx hy)

end Surface

end NonlinearHodge.PaperGeometry.RelativeHolonomy
