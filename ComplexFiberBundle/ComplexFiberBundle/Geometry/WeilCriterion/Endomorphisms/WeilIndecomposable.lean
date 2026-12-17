import ComplexFiberBundle.Geometry.WeilCriterion.Cech.WeilCechCriterion
import ComplexFiberBundle.Geometry.WeilCriterion.Endomorphisms.WeilNilpotentVanishing
import ComplexFiberBundle.Geometry.WeilCriterion.Representations.WeilCharacteristicPolynomial
import ComplexFiberBundle.Geometry.WeilCriterion.Endomorphisms.WeilEndCayley
import ComplexFiberBundle.Geometry.WeilCriterion.Endomorphisms.WeilIntegralEnd

/-! # The Atiyah–Weil test on a holomorphic summand

The degree is obtained from the determinant of the given transition
matrices. Only the zero test is used, so a nonzero multiple of the
oriented fundamental cycle suffices.
-/

noncomputable section

open TopologicalSpace Topology
open scoped Manifold

namespace NonlinearHodge.PaperGeometry.Weil.Remak

attribute [local instance] characterCoefficientModule characterCoefficientTower

variable {S ι V : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [Fintype ι]
  {O : ι → Opens S} {J : ι → ι → S → ℂ →L[ℂ] ℂ}
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  (F : CurveCover O J) (A : Bundle O V)

def Bundle.detLogs : LineTransitionLogs (E := ℂ) O :=
  (A.exists_detLogs F.doubles).choose

/-- The pairing of the first Chern cocycle of det A with the chosen cycle. -/
def Bundle.degree : ℤ := F.trace.degree (A.detLogs F).chernOnTriple

theorem Bundle.degree_eq_of_logs (Z : LineTransitionLogs (E := ℂ) O)
    (h : ∀ i j s, s ∈ O i → s ∈ O j →
      (Z.transition i j s : ℂ) = LinearMap.det (A.T i j s).toLinearMap) :
    A.degree F = F.trace.degree Z.chernOnTriple := by
  apply (A.detLogs F).degree_changeLog Z F.trace F.pair
  intro i j s hi hj
  exact Units.ext (((A.exists_detLogs F.doubles).choose_spec i j s hi hj).trans
    (h i j s hi hj).symm)

/-- The trace of the transition derivative is the logarithmic derivative
of our chosen determinant transitions. -/
theorem Bundle.det_isLogShift :
    (A.detLogs F).IsLogShift F.frames (traceShift F.frames A) :=
  fun i j s hi hj v =>
    (A.dLogDet F.frames _ (A.exists_detLogs F.doubles).choose_spec i j s hi hj v).symm

theorem trace_exact_iff_det_forms :
    ScalarExact O J (traceShift F.frames A) ↔
      Nonempty (ConnectionForms O (A.detLogs F).transition J (traceShift F.frames A)) := by
  constructor
  · rintro ⟨b,hb,h⟩
    refine ⟨⟨b,hb,?_⟩⟩
    intro i j s hi hj v
    rw [characterCoefficient_of,h i j s hi hj v]
    abel
  · rintro ⟨a⟩
    refine ⟨a.coeff,a.hol,?_⟩
    intro i j s hi hj v
    rw [a.overlap i j s hi hj v,characterCoefficient_of]
    abel

/-- The determinant calculation is valid for all bundles, including
decomposable ones. -/
theorem trace_exact_iff_degree_zero (hodge : HodgeProjectionSurjective O) :
    ScalarExact O J (traceShift F.frames A) ↔ A.degree F = 0 :=
  (trace_exact_iff_det_forms F A).trans
    (((A.detLogs F).forms_iff_chernExact F.frames F.discs F.pair hodge
      (A.det_isLogShift F)).trans ((A.detLogs F).degree_eq_zero_iff F.trace F.triples).symm)

/-- Necessity uses neither the Hodge projection nor Serre duality. -/
theorem degree_zero_of_forms (a : Forms F.frames A) : A.degree F = 0 := by
  obtain ⟨b⟩ := (trace_exact_iff_det_forms F A).mp (trace_exact_of_forms F.frames A a)
  let Z := A.detLogs F
  exact (Z.degree_eq_zero_iff F.trace F.triples).mpr
    (Z.chernExact_of_splitLogs (Z.splitLogs_of_forms F.frames F.discs F.pair (A.det_isLogShift F) b))

variable [CompactSpace S] [ConnectedSpace S]

include F in
/-- Compactness and connectedness give one annihilating polynomial
on every chart. No finiteness hypothesis on the endomorphism space is used. -/
theorem end_integral (a : EndAlgebra A) : IsIntegral ℂ a :=
  integral_of_const_charpoly A a (end_charpoly F A a)

/-- Serre separation detects the Atiyah class. Indecomposability controls
the scalar part of every trace test. Holomorphic projections onto the generic
kernels of powers give a primitive for the nilpotent part. -/
theorem atiyah_weil
    (ind : Indecomposable A)
    (duality : SerreSeparation F.frames A) (hodge : HodgeProjectionSurjective O) :
    Nonempty (Forms F.frames A) ↔ A.degree F = 0 := by
  constructor
  · rintro ⟨a⟩
    exact degree_zero_of_forms F A a
  · intro h
    have trace := (trace_exact_iff_degree_zero F A hodge).mpr h
    apply (forms_iff_atiyah_exact F.frames A).mpr
    apply duality
    intro L
    obtain ⟨c,N,nil,eq⟩ := scalar_remainder_of_integral A ind (end_integral F A) L
    exact test_exact_of_scalar_remainder F.frames A trace L N c eq
      (nilpotent_trace_exact F.frames N nil)

end NonlinearHodge.PaperGeometry.Weil.Remak
