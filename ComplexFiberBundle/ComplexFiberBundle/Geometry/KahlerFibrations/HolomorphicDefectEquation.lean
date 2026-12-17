import ComplexFiberBundle.Geometry.HolomorphicConnections.JointHolomorphicCriterion
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

noncomputable section
open Filter Set
open scoped Topology ContDiff Manifold
open NonlinearHodge.PaperGeometry MultiComplexRegularity
open ComplexFiberBundle.Geometry.HolomorphicConnections
open ComplexFiberBundle.Geometry.HolomorphicConnections.FiniteTangent

namespace ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames.FiberCalculus

variable {B E : Type}
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
  [FiniteDimensional ℂ E]

/-- Solve the equation for the base Cauchy–Riemann defect in a fiber chart.
Only the derivative at the center of the chart is normalized. -/
theorem holomorphic_solution (F : B × E → E) (s u : B) (x : E) (w : E → E)
    (hF : ∀ᶠ p in 𝓝 (s,x), ContDiffAt ℝ ∞ F p ∧
      DifferentiableAt ℂ (fun z => F (p.1,z)) p.2)
    (h0 : ∀ v, fderiv ℂ (fun z => F (s,z)) x v = v)
    (hD : ∀ᶠ z in 𝓝 x, fderiv ℂ (fun y => F (s,y)) z (w z) =
      defect (fun t => F (t,z)) s u) :
    ContDiffAt ℂ ∞ w x := by
  let : CompleteSpace E := FiniteDimensional.completeSpace ℂ E
  let f := fun z => F (s,z)
  let D := fun z => defect (fun t => F (t,z)) s u
  have lim : ContinuousAt (fun z : E => (s,z)) x := continuousAt_const.prodMk continuousAt_id
  have df : ∀ᶠ z in 𝓝 x, DifferentiableAt ℂ f z := by
    filter_upwards [lim.tendsto.eventually hF] with z hz
    exact hz.2
  have dD : ∀ᶠ z in 𝓝 x, DifferentiableAt ℂ D z := by
    filter_upwards [lim.tendsto.eventually (eventually_eventually_nhds.mpr hF)] with z hz
    exact (ProductCoordinates.holomorphic_parameter_derivative hz (Complex.I • u)).sub
      (ProductCoordinates.hol_scale Complex.I (ProductCoordinates.holomorphic_parameter_derivative hz u))
  have reg : ContDiffAt ℂ 1 f x := by
    obtain ⟨U,hU,op,hx⟩ := mem_nhds_iff.mp df
    have hol : DifferentiableOn ℂ f U := fun z hz =>
      (show DifferentiableAt ℂ f z from hU hz).differentiableWithinAt
    exact ((differentiableOn_contDiffOn_complex op hol).of_le
      (WithTop.coe_le_coe.mpr (le_top : (1 : ℕ∞) ≤ ⊤))).contDiffAt (op.mem_nhds hx)
  let R := ContinuousLinearEquiv.refl ℂ E
  have dR : HasFDerivAt f (R : E →L[ℂ] E) x := by
    have he : fderiv ℂ f x = (R : E →L[ℂ] E) := ContinuousLinearMap.ext h0
    rw [← he]
    exact df.self_of_nhds.hasFDerivAt
  let a := ContDiffAt.toOpenPartialHomeomorph f reg dR (by simp)
  have ha : x ∈ a.source := reg.mem_toOpenPartialHomeomorph_source dR (by simp)
  have inv : ContDiffAt ℂ 1 a.symm (f x) := reg.to_localInverse dR (by simp)
  have dg : ∀ᶠ z in 𝓝 (f x), DifferentiableAt ℂ a.symm z := by
    filter_upwards [inv.eventually (by simp)] with z hz
    exact hz.differentiableAt (by simp)
  have cf := df.self_of_nhds.continuousAt
  let W := fun z => fderiv ℂ a.symm (f z) (D z)
  have hW : ∀ᶠ z in 𝓝 x, DifferentiableAt ℂ W z := by
    filter_upwards [df,dD,cf.tendsto.eventually (eventually_eventually_nhds.mpr dg)] with z hz hu hg
    exact ((differentiableAt_jacobian hg).comp z hz).clm_apply hu
  have he : w =ᶠ[𝓝 x] W := by
    filter_upwards [df,hD,cf.tendsto.eventually dg,a.open_source.mem_nhds ha] with z hz hd hg hza
    have e : a.symm ∘ f =ᶠ[𝓝 z] id := by
      filter_upwards [a.open_source.mem_nhds hza] with y hy
      exact a.left_inv hy
    have h := DFunLike.congr_fun (((hg.hasFDerivAt.comp z hz.hasFDerivAt).fderiv).symm.trans
      (e.fderiv_eq.trans fderiv_id)) (w z)
    change w z = fderiv ℂ a.symm (f z) (defect (fun t => F (t,z)) s u)
    rw [← hd]
    exact h.symm
  obtain ⟨U,hU,op,hx⟩ := mem_nhds_iff.mp hW
  have hol : DifferentiableOn ℂ W U := fun z hz =>
    (show DifferentiableAt ℂ W z from hU hz).differentiableWithinAt
  exact ((differentiableOn_contDiffOn_complex op hol).contDiffAt
    (op.mem_nhds hx)).congr_of_eventuallyEq he

end ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames.FiberCalculus
