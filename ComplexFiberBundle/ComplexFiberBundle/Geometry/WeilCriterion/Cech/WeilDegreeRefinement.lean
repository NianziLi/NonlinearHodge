import ComplexFiberBundle.Geometry.WeilCriterion.Endomorphisms.WeilIndecomposable
import ComplexFiberBundle.Geometry.WeilCriterion.Cech.WeilRefinedLogs

/-! # Vanishing of the degree under refinement

Restrict the logarithms of the determinant transitions. Exactness of the
resulting Chern cocycle descends by splitting these logarithms, so the
two covers may use independently chosen cycles.
-/

noncomputable section

open TopologicalSpace
open scoped Manifold

namespace NonlinearHodge.PaperGeometry.Weil.Remak

variable {S ι κ V : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [Fintype ι] [Fintype κ]
  {O : ι → Opens S} {U : κ → Opens S}
  {J : ι → ι → S → ℂ →L[ℂ] ℂ} {J' : κ → κ → S → ℂ →L[ℂ] ℂ}
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]

/-- The determinant degree vanishes on the original cover exactly when
it vanishes on a refinement with surjective Hodge projection. -/
theorem Bundle.degree_zero_iff_refinement (F : CurveCover O J) (F' : CurveCover U J')
    (A : Bundle O V) (r : κ → ι) (sub : ∀ a, U a ≤ O (r a))
    (hodge : HodgeProjectionSurjective U) :
    A.degree F = 0 ↔ (A.restrict r sub).degree F' = 0 := by
  let Z := A.detLogs F
  let Z' : LineTransitionLogs (E := ℂ) U := {
    transition i j := Z.transition (r i) (r j)
    cocycle i j k s hi hj hk := Z.cocycle _ _ _ s (sub i hi) (sub j hj) (sub k hk)
    log i j := Z.log (r i) (r j)
    holomorphic i j := (Z.holomorphic _ _).mono (Set.inter_subset_inter (sub i) (sub j))
    exp_log i j s hi hj := Z.exp_log _ _ s (sub i hi) (sub j hj) }
  rw [A.degree_eq_of_logs F Z (A.exists_detLogs F.doubles).choose_spec,
    (A.restrict r sub).degree_eq_of_logs F' Z' (fun i j s hi hj =>
      (A.exists_detLogs F.doubles).choose_spec _ _ s (sub i hi) (sub j hj)),
    LineTransitionLogs.degree_eq_zero_iff _ _ F.triples,
    LineTransitionLogs.degree_eq_zero_iff _ _ F'.triples]
  constructor
  · rintro ⟨c,hc⟩
    refine ⟨fun i j => c (r i) (r j),fun i j k s hi hj hk => ?_⟩
    rw [← hc _ _ _ s (sub i hi) (sub j hj) (sub k hk)]
    apply mul_left_injective₀ LineTransitionLogs.period_ne_zero
    exact (Z'.period_mul_chernCocycle i j k s hi hj hk).trans
      (Z.period_mul_chernCocycle _ _ _ s (sub i hi) (sub j hj) (sub k hk)).symm
  · intro exact'
    exact Z.chernExact_of_refinement F r sub F'.covers (Z'.splitLogs_of_chernExact hodge exact')

end NonlinearHodge.PaperGeometry.Weil.Remak
