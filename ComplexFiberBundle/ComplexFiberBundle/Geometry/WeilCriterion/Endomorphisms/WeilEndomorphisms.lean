import ComplexFiberBundle.Geometry.WeilCriterion.Endomorphisms.WeilLocalAlgebra
import ComplexFiberBundle.Geometry.WeilCriterion.Endomorphisms.WeilRemak
import Mathlib.Algebra.Algebra.Pi

/-! # Global holomorphic endomorphisms of a bundle on the curve

Endomorphisms are recorded only on the chart domains. Auxiliary extensions
of the matrices outside those opens do not affect equality, idempotence or
nilpotence in the endomorphism algebra.
-/

noncomputable section

open TopologicalSpace Topology
open scoped Manifold

namespace NonlinearHodge.PaperGeometry.Weil.Remak

variable {S ι V : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
  {O : ι → Opens S} [NormedAddCommGroup V] [NormedSpace ℂ V]
  (A : Bundle O V)

/-- The subalgebra of local matrix families realized by global
holomorphic bundle endomorphisms. -/
def endSections : Subalgebra ℂ (∀ i : ι, ↥(O i : Set S) → V →L[ℂ] V) where
  carrier := {f | ∃ L : Hom A A, ∀ i (s : (O i : Set S)), L.matrix i s.val = f i s}
  add_mem' := by
    rintro _ _ ⟨L,hL⟩ ⟨M,hM⟩
    refine ⟨⟨fun i s => L.matrix i s + M.matrix i s, ?_, ?_⟩, ?_⟩
    · intro i s hi
      have hn := (O i).isOpen.mem_nhds hi
      exact (((L.hol i).mdifferentiableAt hn).add
        ((M.hol i).mdifferentiableAt hn)).mdifferentiableWithinAt
    · intro i j s hi hj w
      rw [ContinuousLinearMap.add_apply, ContinuousLinearMap.add_apply, map_add,
        L.comm i j s hi hj, M.comm i j s hi hj]
    · exact fun i s => congrArg₂ (· + ·) (hL i s) (hM i s)
  mul_mem' := by
    rintro _ _ ⟨L,hL⟩ ⟨M,hM⟩
    refine ⟨⟨fun i s => (L.matrix i s).comp (M.matrix i s), ?_, ?_⟩, ?_⟩
    · intro i s hi
      have hn := (O i).isOpen.mem_nhds hi
      exact (((L.hol i).mdifferentiableAt hn).clm_comp
        ((M.hol i).mdifferentiableAt hn)).mdifferentiableWithinAt
    · intro i j s hi hj w
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        M.comm i j s hi hj, L.comm i j s hi hj]
    · exact fun i s => congrArg₂ (· * ·) (hL i s) (hM i s)
  algebraMap_mem' c := by
    refine ⟨⟨fun _ _ => c • ContinuousLinearMap.id ℂ V, fun _ => mdifferentiableOn_const,
      ?_⟩, fun _ _ => rfl⟩
    intro i j s _ _ w
    exact (map_smul (A.T i j s) c w).symm

@[implicit_reducible] def EndAlgebra := ↥(endSections A)

instance : Ring (EndAlgebra A) := (endSections A).toRing

instance : Algebra ℂ (EndAlgebra A) := (endSections A).algebra

/-- Indecomposability in the idempotent formulation. -/
def Indecomposable : Prop :=
  ∀ e : EndAlgebra A, e * e = e → e = 0 ∨ e = 1

/-- Evaluation in an individual frame preserves the full algebra structure. -/
def endEvaluation (i : ι) (s : (O i : Set S)) : EndAlgebra A →ₐ[ℂ] (V →L[ℂ] V) where
  toFun f := f.val i s
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl

/-- A single scalar works in every frame and on every fiber. The
nilpotent part is itself a global holomorphic endomorphism. -/
theorem scalar_remainder [FiniteDimensional ℂ (EndAlgebra A)]
    (ind : Indecomposable A) (L : Hom A A) :
    ∃ (c : ℂ) (N : Hom A A), (∀ i s, s ∈ O i → IsNilpotent (N.matrix i s)) ∧
      ∀ i s, s ∈ O i → L.matrix i s = c • ContinuousLinearMap.id ℂ V + N.matrix i s := by
  let l : EndAlgebra A := ⟨fun i s => L.matrix i s.val, L, fun _ _ => rfl⟩
  obtain ⟨c,hc⟩ := scalar_plus_nilpotent ind l
  let n := l - algebraMap ℂ (EndAlgebra A) c
  obtain ⟨N,hN⟩ := n.property
  refine ⟨c,N,?_,?_⟩
  · intro i s hi
    have eq : N.matrix i s = n.val i ⟨s,hi⟩ := hN i ⟨s,hi⟩
    rw [eq]
    exact hc.map (endEvaluation A i ⟨s,hi⟩)
  · intro i s hi
    have eq : N.matrix i s = n.val i ⟨s,hi⟩ := hN i ⟨s,hi⟩
    rw [eq]
    change L.matrix i s = c • ContinuousLinearMap.id ℂ V +
      (L.matrix i s - c • ContinuousLinearMap.id ℂ V)
    exact (add_sub_cancel _ _).symm

end NonlinearHodge.PaperGeometry.Weil.Remak
