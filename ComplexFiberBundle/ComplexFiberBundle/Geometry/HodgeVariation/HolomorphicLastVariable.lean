import ComplexFiberBundle.Geometry.HodgeVariation.ReductionParabolicDegree
import ComplexFiberBundle.Cohomology.Dolbeault.DolbeaultKernelCriterion

noncomputable section
open Filter Topology
open NonlinearHodge.PaperGeometry.LocalDolbeault
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect

variable {F Z : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z]

/-- A holomorphic dependence test for the last variable. Only a
real-differentiable local left inverse on a single slice is needed. -/
theorem holomorphic_last_variable {a : ℂ → F} {b : ℂ → Z} {x : ℂ} {f : F × Z → F}
    (ha : DifferentiableAt ℂ a x) (hb : DifferentiableAt ℝ b x)
    (hf : DifferentiableAt ℂ f (a x,b x))
    (hc : DifferentiableAt ℂ (fun z => f (a z,b z)) x)
    (p : F → Z) (hp : DifferentiableAt ℝ p (f (a x,b x)))
    (hleft : ∀ᶠ w in 𝓝 (b x), p (f (a x,w)) = w) :
    DifferentiableAt ℂ b x := by
  let i : Z → F × Z := fun w => (a x,w)
  have hi : HasFDerivAt i ((0 : Z →L[ℂ] F).prod (ContinuousLinearMap.id ℂ Z)) (b x) :=
    (hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _)
  have H := hp.hasFDerivAt.comp (b x) ((hf.hasFDerivAt.comp (b x) hi).restrictScalars ℝ)
  have he := H.unique ((hasFDerivAt_id (𝕜 := ℝ) (b x)).congr_of_eventuallyEq
    (show p ∘ (f ∘ i) =ᶠ[𝓝 (b x)] id from hleft))
  apply differentiableAt_of_dbar_eq_zero hb
  ext1 v
  have hd := dbar_holomorphic_comp (f := fun z => (a z,b z)) hf
    ((ha.restrictScalars ℝ).prodMk hb) v
  rw [dbar_prodMk (ha.restrictScalars ℝ) hb,dbar_eq_zero_of_differentiableAt ha] at hd
  have hz : fderiv ℂ f (a x,b x) (0,dbar b x v) = 0 :=
    hd.symm.trans (congrArg (fun L : ℂ →L[ℝ] F => L v) (dbar_eq_zero_of_differentiableAt hc))
  have hv : fderiv ℝ p (f (a x,b x)) (fderiv ℂ f (a x,b x) (0,dbar b x v)) = dbar b x v :=
    congrArg (fun T : Z →L[ℝ] Z => T (dbar b x v)) he
  rw [hz,map_zero] at hv
  exact hv.symm

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect
end