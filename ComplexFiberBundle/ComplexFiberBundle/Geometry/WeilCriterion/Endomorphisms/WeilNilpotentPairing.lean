import ComplexFiberBundle.Geometry.WeilCriterion.WeilAtiyah
import ComplexFiberBundle.Geometry.WeilCriterion.Endomorphisms.WeilFilteredTrace
import ComplexFiberBundle.Geometry.WeilCriterion.Endomorphisms.WeilTraceGauge

/-! # Nilpotent endomorphisms in the Atiyah–Weil test -/

noncomputable section

open TopologicalSpace Topology
open scoped Manifold

namespace NonlinearHodge.PaperGeometry.Weil.Remak

local notation "IC" => 𝓘(ℂ, ℂ)
variable {S ι V : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
  {O : ι → Opens S} {J : ι → ι → S → ℂ →L[ℂ] ℂ}
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  (e : CurveFrames O J) (A : Bundle O V)

/-- In a holomorphic frame the given endomorphism lowers a fixed flag,
and the transition maps preserve that flag. -/
def HasAdaptedFrame (L : Hom A A) : Prop :=
  ∃ (B : Bundle O V) (F : Hom A B) (K : Hom B A) (N : Hom B B) (fil : B.Filtration),
    (∀ i s, s ∈ O i → ∀ w, K.matrix i s (F.matrix i s w) = w) ∧
    (∀ i s, s ∈ O i → ∀ w, F.matrix i s (K.matrix i s w) = w) ∧
    (∀ i s, s ∈ O i → ∀ w, F.matrix i s (L.matrix i s w) = N.matrix i s (F.matrix i s w)) ∧
    (∀ i s, s ∈ O i → fil.Lowers (N.matrix i s))

theorem nilpotent_test_exact (L : Hom A A) (adapt : HasAdaptedFrame A L) :
    ScalarExact O J ((atiyah e A).test L) := by
  obtain ⟨B,F,K,N,fil,left,right,inter,low⟩ := adapt
  obtain ⟨b,hb,h⟩ := trace_gauge e F K L N left right inter
  refine ⟨b,hb,fun i j s hi hj v => ?_⟩
  have eq := h i j s hi hj v
  rw [fil.trace_logDerivative e i j s hi hj v _ (low j s hj), sub_zero] at eq
  exact eq

/-- The scalar part of the trace test is the trace of the
logarithmic derivative. -/
def traceShift (i j : ι) (s : S) (v : ℂ) : ℂ :=
  LinearMap.trace ℂ V ((e.D i (A.T i j) s v).comp (A.T j i s)).toLinearMap

theorem test_exact_of_scalar_remainder
    (trace : ScalarExact O J (traceShift e A)) (L N : Hom A A) (c : ℂ)
    (eq : ∀ i s, s ∈ O i → L.matrix i s = c • ContinuousLinearMap.id ℂ V + N.matrix i s)
    (hn : ScalarExact O J ((atiyah e A).test N)) :
    ScalarExact O J ((atiyah e A).test L) := by
  obtain ⟨b,hb,h⟩ := trace
  obtain ⟨d,hd,k⟩ := hn
  refine ⟨fun i s => c • b i s + d i s, ?_, ?_⟩
  · intro i s hs
    have hu := (O i).isOpen.mem_nhds hs
    exact ((((hb i).mdifferentiableAt hu).const_smul c).add
      ((hd i).mdifferentiableAt hu)).mdifferentiableWithinAt
  intro i j s hi hj v
  let T := (e.D i (A.T i j) s v).comp (A.T j i s)
  have split : ((L.matrix j s).comp T).toLinearMap =
      c • T.toLinearMap + ((N.matrix j s).comp T).toLinearMap := by
    rw [eq j s hj]
    rfl
  change LinearMap.trace ℂ V ((L.matrix j s).comp T).toLinearMap = _
  rw [split, map_add, map_smul]
  change c • traceShift e A i j s v + (atiyah e A).test N i j s v =
    (c • b j s (J i j s v) + d j s (J i j s v)) - (c • b i s v + d i s v)
  rw [h i j s hi hj v, k i j s hi hj v, smul_sub]
  abel

end NonlinearHodge.PaperGeometry.Weil.Remak
