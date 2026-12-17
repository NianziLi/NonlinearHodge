import ComplexFiberBundle.Geometry.WeilCriterion.Endomorphisms.WeilIndecomposable

/-! # Independence of the chosen Remak decomposition

A connection on a bundle induces one on every holomorphic retract. Thus
testing the degrees on one Remak decomposition also tests every summand
in every other decomposition. There is no need to compare the summands
by a permutation or use uniqueness of a Remak decomposition.
-/

noncomputable section

open TopologicalSpace

namespace NonlinearHodge.PaperGeometry.Weil.Remak

variable {S ι V : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [Fintype ι]
  {O : ι → Opens S} {J : ι → ι → S → ℂ →L[ℂ] ℂ}
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  (F : CurveCover O J) {A : Bundle O V}

/-- Test all holomorphic direct summands represented on the given cover,
including the whole bundle. -/
def AllSummandsZero (A : Bundle O V) : Prop :=
  ∀ {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
    (B : Bundle O W) (incl : Hom B A) (proj : Hom A B),
    (∀ i s, s ∈ O i → ∀ w, proj.matrix i s (incl.matrix i s w) = w) → B.degree F = 0

theorem allSummandsZero_of_forms (b : Forms F.frames A) : AllSummandsZero F A := by
  intro W _ _ _ B incl proj left
  apply degree_zero_of_forms F B
  refine ⟨b.sandwich proj incl, ?_, ?_⟩
  · exact fun i s hi => (b.sandwich_hol proj incl i s hi).mdifferentiableWithinAt
  · intro i j s hi hj v w
    rw [Forms.sandwich_overlap _ _ _ i j s hi hj, left j s hj]

variable {I : Type} [Fintype I] {V' : I → Type}
  [∀ a, NormedAddCommGroup (V' a)] [∀ a, NormedSpace ℂ (V' a)]
  [∀ a, FiniteDimensional ℂ (V' a)] {factors : ∀ a, Bundle O (V' a)}
  (split : Decomposition A factors)

include split in
omit [FiniteDimensional ℂ V] in
theorem AllSummandsZero.on_decomposition (h : AllSummandsZero F A) :
    ∀ a, (factors a).degree F = 0 :=
  fun a => h (factors a) (split.incl a) (split.proj a) (split.left a)

variable [CompactSpace S] [ConnectedSpace S]
  (ind : ∀ a, Indecomposable (factors a))
  (duality : ∀ a, SerreSeparation F.frames (factors a))
  (hodge : HodgeProjectionSurjective O)

include split ind duality hodge

theorem Decomposition.forms_iff_degree_zero :
    Nonempty (Forms F.frames A) ↔ ∀ a, (factors a).degree F = 0 :=
  split.nonempty_iff.trans (forall_congr' fun a =>
    atiyah_weil F (factors a) (ind a) (duality a) hodge)

/-- A single decomposed presentation suffices for the criterion in
terms of all holomorphic summands. -/
theorem forms_iff_allSummandsZero :
    Nonempty (Forms F.frames A) ↔ AllSummandsZero F A := by
  constructor
  · rintro ⟨b⟩
    exact allSummandsZero_of_forms F b
  · intro h
    exact (split.forms_iff_degree_zero F ind duality hodge).mpr
      (h.on_decomposition F split)

theorem Decomposition.degree_zero_iff_allSummandsZero :
    (∀ a, (factors a).degree F = 0) ↔ AllSummandsZero F A :=
  (split.forms_iff_degree_zero F ind duality hodge).symm.trans
    (forms_iff_allSummandsZero F split ind duality hodge)

end NonlinearHodge.PaperGeometry.Weil.Remak
