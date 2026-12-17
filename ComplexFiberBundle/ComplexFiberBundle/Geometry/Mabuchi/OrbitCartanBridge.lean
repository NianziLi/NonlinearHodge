import ComplexFiberBundle.Geometry.Mabuchi.PolarizedGeodesicOrbit
import Batteries.Tactic.OpenPrivate

noncomputable section
open Set Filter Topology ChartedSpace
open scoped Manifold ContDiff
open NonlinearHodge.PaperGeometry
open NzLean.NonlinearHarmonicMetrics.CentralCompactImaginaryReturn
open NzLean.NonlinearHarmonicMetrics.CartanAdjointWeightFlow
open NzLean.NonlinearHarmonicMetrics.CartanProductDifferentialRank
open ComplexFiberBundle.Algebra.LieGroups
open ComplexFiberBundle.Geometry.Mabuchi
open ComplexFiberBundle.Geometry.Mabuchi.Orbit
open ComplexFiberBundle.Geometry.Mabuchi.Orbit.LieChart
open ComplexFiberBundle.Geometry.Mabuchi.InducedOrbit

namespace ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

open private equal_solutions leftSpeed from ComplexFiberBundle.Geometry.Mabuchi.InducedOrbitGeodesics

namespace OrbitCartan

variable {J E : Type} [Group J] [TopologicalSpace J] [IsTopologicalGroup J]
    [T2Space J] [ConnectedSpace J] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E] [FiniteDimensional ℂ E]
    {P : LieChart J E}

/-- A constant left velocity determines its one-parameter subgroup. -/
theorem exp_line (D : P.Exponential) {X : E} {f : ℝ → J}
    (hf : P.Curve f X) (hm : ∀ s t, f (s + t) = f s * f t) :
    D.exp X = f 1 := by
  have h := equal_solutions (P := P) (X := X)
    (c := fun t : ℝ => D.exp (t • X)) (d := f)
    (S := univ) isOpen_univ isPreconnected_univ (mem_univ 0)
    (fun s _ => by simpa only [leftSpeed,D.add_time,inv_mul_cancel_left] using D.tangent X)
    (fun s _ => by simpa only [leftSpeed,hm,inv_mul_cancel_left] using hf)
    ((D.tangent X).start.trans hf.start.symm) (mem_univ 1)
  simpa only [one_smul] using h

/-- Change from a centered orbit chart to exponential coordinates. The
complex differential respects the imaginary directions. The exponential
specified by individual one-parameter groups agrees with the group
exponential after this fixed linear change of variables. -/
theorem compare (P : LieChart J E) (c : ExpChart J E)
    (hf : DifferentiableAt ℂ (fun z => c.exp.symm (P.e.symm z)) 0)
    (hg : DifferentiableAt ℝ (fun z => P.e (c.exp z)) 0)
    (K : Subgroup J) (hK : IsCompact (K : Set J)) (D : P.Exponential) :
    ∃ A : E →L[ℂ] E, (∀ x, D.exp x = c.exp (A x)) ∧
      ∀ y : compactLie c K hK, ∃ x : P.lie K, A (x : E) = (y : E) := by
  let A := fderiv ℂ (fun z => c.exp.symm (P.e.symm z)) 0
  let B := fderiv ℝ (fun z => P.e (c.exp z)) 0
  have forth {γ : ℝ → J} {x : E} (u : P.Curve γ x) :
      HasDerivAt (fun t => c.exp.symm (γ t)) (A x) 0 := by
    have hf' : HasFDerivAt (fun z => c.exp.symm (P.e.symm z))
        (A.restrictScalars ℝ) (P.e (γ 0)) := by
      rw [u.start,P.centre]
      exact hf.hasFDerivAt.restrictScalars ℝ
    refine (hf'.comp_hasDerivAt 0 u.speed).congr_of_eventuallyEq ?_
    filter_upwards [u.inverse_chart] with t he
    exact congrArg c.exp.symm he.symm
  have curve (Y : E) : P.Curve (fun t : ℝ => c.exp (t • Y)) (B Y) := by
    have h : HasDerivAt (fun t : ℝ => t • Y) Y 0 := by
      simpa using (hasDerivAt_id' (0 : ℝ)).smul_const Y
    have he : ContinuousAt c.exp ((0 : ℝ) • Y) := by
      rw [zero_smul]
      exact c.exp.continuousAt c.zero_mem
    have hd : HasFDerivAt (fun z => P.e (c.exp z)) B ((0 : ℝ) • Y) := by
      rw [zero_smul]
      exact hg.hasFDerivAt
    have h₁ := hd.comp_hasDerivAt (0 : ℝ) h
    exact ⟨by rw [zero_smul,c.exp_zero], Filter.Tendsto.comp he h.continuousAt,h₁⟩
  have inv (x : E) : B (A x) = x := by
    have u := P.line x
    have hm : P.e.symm ((0 : ℝ) • x) ∈ c.exp.target := by
      rw [zero_smul,P.symm_zero,← c.exp_zero]
      exact c.exp.map_source c.zero_mem
    have hh : HasFDerivAt (fun z => P.e (c.exp z)) B (c.exp.symm (P.e.symm ((0 : ℝ) • x))) := by
      rw [zero_smul,P.symm_zero,← c.exp_zero,c.exp.left_inv c.zero_mem]
      exact hg.hasFDerivAt
    have hb : HasDerivAt (fun t : ℝ => P.e (P.e.symm (t • x))) (B (A x)) 0 := by
      refine (hh.comp_hasDerivAt 0 (forth u)).congr_of_eventuallyEq ?_
      filter_upwards [u.cont (c.exp.open_target.mem_nhds hm)] with t ht
      exact congrArg P.e (c.exp.right_inv ht).symm
    exact hb.unique u.speed
  refine ⟨A,?_,?_⟩
  · intro x
    have h := curve (A x)
    rw [inv] at h
    simpa only [one_smul] using exp_line D h (c.exp_add (A x))
  · intro y
    have hy : ∀ t : ℝ, c.exp (t • (y : E)) ∈ K := y.property
    refine ⟨⟨B y,fun t => c.exp (t • (y : E)),curve y,Eventually.of_forall hy⟩,?_⟩
    have hl : HasDerivAt (fun t : ℝ => t • (y : E)) (y : E) 0 := by
      simpa using (hasDerivAt_id' (0 : ℝ)).smul_const (y : E)
    apply (forth (curve y)).unique
    refine hl.congr_of_eventuallyEq ?_
    have hm : (0 : ℝ) • (y : E) ∈ c.exp.source := by
      rw [zero_smul]
      exact c.zero_mem
    filter_upwards [hl.continuousAt (c.exp.open_source.mem_nhds hm)] with t ht
    exact c.exp.left_inv ht

end OrbitCartan

end ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
end
