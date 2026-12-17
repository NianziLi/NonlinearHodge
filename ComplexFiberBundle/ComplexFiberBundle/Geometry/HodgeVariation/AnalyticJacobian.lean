import Mathlib

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace ComplexFiberBundle.Analysis.ComplexAnalysis
namespace RegularInjection

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]

/-- Express the determinant by a finite sum of products of coordinate
functions. The derivative may take values in a different vector space. -/
theorem jacobian_equation {f : E → F}
    (dim : Module.finrank ℂ E = Module.finrank ℂ F) :
    ∃ J : E → ℂ, (∀ x, AnalyticAt ℂ f x → AnalyticAt ℂ J x) ∧
      ∀ x, J x ≠ 0 ↔ Function.Injective (fderiv ℂ f x) := by
  let _ : CompleteSpace F := FiniteDimensional.completeSpace ℂ F
  let e : F ≃L[ℂ] E := ContinuousLinearEquiv.ofFinrankEq dim.symm
  let A := fun x => e.toLinearEquiv.toLinearMap.comp (fderiv ℂ f x).toLinearMap
  refine ⟨fun x => LinearMap.det (A x),?_,?_⟩
  · intro x ha
    let I := Fin (Module.finrank ℂ E)
    let b := Module.finBasis ℂ E
    let c := fun i j y => LinearMap.toMatrix b b (A y) i j
    have hc (i j : I) : AnalyticAt ℂ (c i j) x := by
      let d := (b.coord i).toContinuousLinearMap
      have h := ((ContinuousLinearMap.apply ℂ F (b j)).analyticAt _).comp ha.fderiv
      have he := (e.analyticAt _).comp h
      have hd := (d.analyticAt _).comp he
      apply hd.congr
      filter_upwards with y
      exact (LinearMap.toMatrix_apply b b (A y) i j).symm
    let B := fun σ : Equiv.Perm I =>
      (fun _ : E => (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℂ)) *
      ∏ i, c (σ i) i
    have hb (σ : Equiv.Perm I) : AnalyticAt ℂ (B σ) x :=
      analyticAt_const.mul (Finset.analyticAt_prod _ (fun i _ => hc _ i))
    have hsum := Finset.analyticAt_sum (f := B) Finset.univ (fun σ _ => hb σ)
    apply hsum.congr
    filter_upwards with y
    simp only [Finset.sum_apply, B,Pi.mul_apply,Finset.prod_apply,c,← Matrix.det_apply',
      LinearMap.det_toMatrix]
  · intro x
    change LinearMap.det (A x) ≠ 0 ↔ _
    rw [← isUnit_iff_ne_zero,← LinearMap.isUnit_iff_isUnit_det,
      LinearMap.isUnit_iff_ker_eq_bot,LinearMap.ker_eq_bot]
    constructor
    · intro h y z hyz
      exact h (congrArg e hyz)
    · intro h
      exact e.injective.comp h

end RegularInjection
end ComplexFiberBundle.Analysis.ComplexAnalysis
end
