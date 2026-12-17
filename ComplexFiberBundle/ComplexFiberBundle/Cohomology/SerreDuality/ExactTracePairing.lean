import ComplexFiberBundle.Geometry.WeilCriterion.WeilAtiyah

open TopologicalSpace Topology
open scoped Manifold
open NonlinearHodge.PaperGeometry
open NonlinearHodge.PaperGeometry.Weil
open NonlinearHodge.PaperGeometry.Weil.Remak

namespace NzLean.SerreDuality

/-- Auxiliary step for Corollary 3.24 on the nonlinear Riemann–Hilbert correspondence,
Corollary 3.24 (line 1466). The trace test carries an endomorphism-valued
Čech coboundary to the scalar coboundary of v ↦ tr(Lᵢ ∘ bᵢ(v)).
The converse is Serre separation. General separation, the Hodge bounds
and the cover and group geometry remain inputs for the full corollary. -/
lemma exactTracePairing
    {S ι V : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    {O : ι → Opens S} {J : ι → ι → S → ℂ →L[ℂ] ℂ}
    [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    {e : CurveFrames O J} {A : Remak.Bundle O V} (z : EndCocycle e A) :
    z.Exact → ∀ L : Remak.Hom A A, ScalarExact O J (z.test L) := by
  rintro ⟨b, hb, hover⟩ L
  let tr : (V →L[ℂ] V) →L[ℂ] ℂ :=
    ((LinearMap.trace ℂ V).comp (ContinuousLinearMap.coeLM ℂ)).toContinuousLinearMap
  refine ⟨fun i s => tr.comp (((L.matrix i s).postcomp V).comp (b i s)), ?_, ?_⟩
  · intro i s hs
    have hn := (O i).isOpen.mem_nhds hs
    have hL := (L.hol i).mdifferentiableAt hn
    have hB := (hb i).mdifferentiableAt hn
    have hprod := (hL.clm_postcomp (F₁ := V)).clm_comp hB
    exact (mdifferentiableWithinAt_const (c := tr)).clm_comp
      hprod.mdifferentiableWithinAt
  intro i j s hi hj v
  let T := (A.T i j s).toLinearMap
  let U := (A.T j i s).toLinearMap
  let a := ((L.matrix i s).comp (b i s v)).toLinearMap
  let c := ((L.matrix j s).comp (b j s (J i j s v))).toLinearMap
  let d := ((L.matrix j s).comp (z.form i j s v)).toLinearMap
  -- Compatibility of L transports the primitive across the overlap.
  have hmat : c * T = T * a + d := by
    apply LinearMap.ext
    intro w
    change L.matrix j s (b j s (J i j s v) (A.T i j s w)) =
      A.T i j s (L.matrix i s (b i s v w)) + L.matrix j s (z.form i j s v w)
    rw [hover i j s hi hj v w, map_add, L.comm i j s hi hj]
  have hTU : T * U = 1 := LinearMap.ext fun w =>
    (A.cocycle j i j s hj hi hj w).trans (A.refl j s hj w)
  have hUT : U * T = 1 := LinearMap.ext fun w =>
    (A.cocycle i j i s hi hj hi w).trans (A.refl i s hi w)
  have hsplit : c = T * (a * U) + d * U := by
    calc
      c = c * (T * U) := by rw [hTU, mul_one]
      _ = (c * T) * U := (mul_assoc c T U).symm
      _ = T * (a * U) + d * U := by rw [hmat, add_mul, mul_assoc]
  -- Cyclicity removes the change of frame inside the trace.
  have htrace : LinearMap.trace ℂ V (T * (a * U)) = LinearMap.trace ℂ V a := by
    rw [LinearMap.trace_mul_comm, mul_assoc, hUT, mul_one]
  change LinearMap.trace ℂ V (d * U) =
    LinearMap.trace ℂ V c - LinearMap.trace ℂ V a
  apply eq_sub_iff_add_eq'.mpr
  rw [hsplit, map_add, htrace]

end NzLean.SerreDuality
