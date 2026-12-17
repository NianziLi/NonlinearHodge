import ComplexFiberBundle.Geometry.WeilCriterion.Endomorphisms.WeilIndecomposable

/-! # The connection criterion in rank one

The trace determines an endomorphism of a one-dimensional vector space.
Thus a scalar splitting of the determinant obstruction gives the connection
itself, with no duality or filtration hypothesis.
-/

noncomputable section

open TopologicalSpace Topology
open scoped Manifold

namespace NonlinearHodge.PaperGeometry.Weil.Remak

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]

/-- In one dimension the trace recovers the action on every vector. -/
theorem rank_one_trace_smul (rank : Module.finrank ℂ V = 1) (T : V →L[ℂ] V) (w : V) :
    (LinearMap.trace ℂ V T.toLinearMap) • w = T w := by
  obtain ⟨u, _, hu⟩ := finrank_eq_one_iff'.mp rank
  obtain ⟨c, hc⟩ := hu (T u)
  have eq : T.toLinearMap = c • (LinearMap.id : V →ₗ[ℂ] V) := by
    apply LinearMap.ext
    intro x
    obtain ⟨d, rfl⟩ := hu x
    change T (d • u) = c • d • u
    rw [map_smul, ← hc, smul_comm]
  change (LinearMap.trace ℂ V T.toLinearMap) • w = T.toLinearMap w
  rw [eq, map_smul, LinearMap.trace_id, rank, Nat.cast_one, smul_eq_mul, mul_one]
  rfl

variable {S ι : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
  {O : ι → Opens S} {J : ι → ι → S → ℂ →L[ℂ] ℂ}

/-- Multiplication by a scalar splitting gives connection matrices
satisfying the horizontal change law. -/
theorem rank_one_forms_of_trace_exact (e : CurveFrames O J) (A : Bundle O V)
    (rank : Module.finrank ℂ V = 1) (h : ScalarExact O J (traceShift e A)) :
    Nonempty (Forms e A) := by
  obtain ⟨b, hb, he⟩ := h
  let m : ℂ →L[ℂ] V →L[ℂ] V :=
    ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (ContinuousLinearMap.id ℂ V)
  refine ⟨⟨fun i s => m.comp (b i s), ?_, ?_⟩⟩
  · intro i s hs
    exact (mdifferentiableWithinAt_const (c := m)).clm_comp (hb i s hs)
  intro i j s hi hj v w
  have act : traceShift e A i j s v • A.T i j s w = e.D i (A.T i j) s v w := by
    rw [traceShift, rank_one_trace_smul rank, ContinuousLinearMap.comp_apply,
      A.cocycle i j i s hi hj hi, A.refl i s hi]
  change b j s (J i j s v) • A.T i j s w =
    A.T i j s (b i s v • w) + e.D i (A.T i j) s v w
  rw [map_smul, ← act, he i j s hi hj v, sub_smul, add_sub_cancel]

/-- The Atiyah–Weil test for any one-dimensional complex fiber. -/
theorem finrank_one_iff_degree_zero [Fintype ι] (F : CurveCover O J) (A : Bundle O V)
    (rank : Module.finrank ℂ V = 1) (hodge : HodgeProjectionSurjective O) :
    Nonempty (Forms F.frames A) ↔ A.degree F = 0 := by
  refine ⟨fun ⟨a⟩ => degree_zero_of_forms F A a, fun h => ?_⟩
  exact rank_one_forms_of_trace_exact F.frames A rank
    ((trace_exact_iff_degree_zero F A hodge).mpr h)

/-- The scalar fiber case needs no rank proof. -/
theorem rank_one_iff_degree_zero [Fintype ι] (F : CurveCover O J) (A : Bundle O ℂ)
    (hodge : HodgeProjectionSurjective O) :
    Nonempty (Forms F.frames A) ↔ A.degree F = 0 :=
  finrank_one_iff_degree_zero F A (Module.finrank_self ℂ) hodge

end NonlinearHodge.PaperGeometry.Weil.Remak
