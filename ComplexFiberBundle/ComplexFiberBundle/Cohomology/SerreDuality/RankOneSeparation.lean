import ComplexFiberBundle.Geometry.WeilCriterion.WeilAtiyah
import ComplexFiberBundle.Geometry.WeilCriterion.Endomorphisms.WeilRankOne

open TopologicalSpace Topology
open scoped Manifold
open NonlinearHodge.PaperGeometry
open NonlinearHodge.PaperGeometry.Weil
open NonlinearHodge.PaperGeometry.Weil.Remak

namespace NzLean.SerreDuality

/-- Rank-one auxiliary step for Corollary 3.24 of
*Nonlinear Riemann-Hilbert correspondence*, in the Weil criterion.
The identity endomorphism tests every cocycle. Its scalar primitive
lifts to an endomorphism-valued primitive by multiplication by the identity.
Higher-rank separation, Hodge bounds and the geometric cover and group
inputs remain to be established for the general corollary. -/
theorem rankOneSerreSeparation
    {S ι V : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    {O : ι → Opens S} {J : ι → ι → S → ℂ →L[ℂ] ℂ}
    [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    (e : CurveFrames O J) (A : Remak.Bundle O V)
    (rank : Module.finrank ℂ V = 1) : Remak.SerreSeparation e A := by
  intro z tests
  let L : Remak.Hom A A :=
    { matrix := fun _ _ => ContinuousLinearMap.id ℂ V
      hol := by
        intro i s hs
        exact mdifferentiableWithinAt_const (c := ContinuousLinearMap.id ℂ V)
      comm := by
        intro i j s hi hj w
        rfl }
  obtain ⟨b, hb, he⟩ := tests L
  let m : ℂ →L[ℂ] V →L[ℂ] V :=
    ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (ContinuousLinearMap.id ℂ V)
  refine ⟨fun i s => m.comp (b i s), ?_, ?_⟩
  · intro i s hs
    exact (mdifferentiableWithinAt_const (c := m)).clm_comp (hb i s hs)
  intro i j s hi hj v w
  -- The inverse transition in the trace test cancels on the transported vector.
  have act : z.test L i j s v • A.T i j s w = z.form i j s v w := by
    rw [EndCocycle.test, rank_one_trace_smul rank]
    change z.form i j s v (A.T j i s (A.T i j s w)) = z.form i j s v w
    rw [A.cocycle i j i s hi hj hi, A.refl i s hi]
  change b j s (J i j s v) • A.T i j s w =
    A.T i j s (b i s v • w) + z.form i j s v w
  rw [map_smul, ← act, he i j s hi hj v, sub_smul, add_sub_cancel]

end NzLean.SerreDuality
