import ComplexFiberBundle.Geometry.HodgeVariation.FrameTransitions

noncomputable section
open Set Filter Topology
open scoped ContDiff
open NonlinearHodge.PaperGeometry.LocalDolbeault
open NonlinearHodge.PaperGeometry.MultiComplexRegularity
namespace ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.LieCharts

set_option maxHeartbeats 2400000

variable {G : Type*} [Group G] [TopologicalSpace G] (L : LieCharts G)

open ComplexConjugate

def conjugationInChart (c : G) (v : Coord L.dim) :=
  L.coord 1 (c * (L.coord 1).symm v * c⁻¹)

def frameAd (c : G) := fderiv ℂ (L.conjugationInChart c) (L.coord 1 1)

theorem conjugation_analytic (c : G) :
    AnalyticAt ℂ (L.conjugationInChart c) (L.coord 1 1) := by
  let e := L.coord 1
  have h1 := L.mem 1
  have h0 : e 1 ∈ e.target := e.map_source h1
  have h : ∀ᶠ v in 𝓝 (e 1), L.HolInGroup (fun y => c * e.symm y * c⁻¹) v := by
    filter_upwards [e.open_target.mem_nhds h0] with v hv
    exact ((L.hol_const v c).mul (L.hol_chart (a := 1) (f := id) differentiableAt_id hv)).mul
      (L.hol_const v (c⁻¹))
  have hc := h.self_of_nhds.1
  have hs : c * e.symm (e 1) * c⁻¹ ∈ e.source := by
    rw [e.left_inv h1,mul_one,mul_inv_cancel]
    exact h1
  have hd : ∀ᶠ v in 𝓝 (e 1), DifferentiableAt ℂ (L.conjugationInChart c) v := by
    filter_upwards [h,hc (e.open_source.mem_nhds hs)] with v hv hw
    exact hv.in_chart (a := 1) hw
  obtain ⟨s,hs',ho,hm⟩ := _root_.mem_nhds_iff.mp hd
  exact differentiableOn_analyticOnNhd ho
    (show DifferentiableOn ℂ (L.conjugationInChart c) s from fun v hv =>
      (show DifferentiableAt ℂ _ v from hs' hv).differentiableWithinAt) _ hm

theorem dbar_reparam {u : ℂ → Coord L.dim} {φ : ℂ → ℂ} {z : ℂ}
    (hφ : DifferentiableAt ℂ φ z) (hu : DifferentiableAt ℝ u (φ z)) :
    dbar (u ∘ φ) z 1 = conj (deriv φ z) • dbar u (φ z) 1 := by
  rw [dbar_comp_holomorphic hu hφ,show fderiv ℂ φ z 1 = deriv φ z • (1:ℂ) by
    rw [smul_eq_mul,mul_one]; rfl]
  exact antiPart_smul (fderiv ℝ u (φ z)) (deriv φ z) 1

/-- Under a new curve coordinate and constant change of horizontal frame,
the equation transforms by the conjugate derivative and the adjoint action. -/
theorem BarFrameAt.transport {L : LieCharts G} {B C : ℂ → Coord L.dim}
    {g : ℂ → G} {φ : ℂ → ℂ} {z : ℂ} (hg : L.BarFrameAt B g (φ z))
    (hφ : AnalyticAt ℂ φ z) (c : G)
    (he : C z = L.frameAd c (conj (deriv φ z) • B (φ z))) :
    L.BarFrameAt C (fun w => c * g (φ w)) z := by
  let u := fun y => L.coord 1 (g y * (g (φ z))⁻¹)
  let R := fun w => L.coord 1 (c * g (φ w) * (c * g (φ z))⁻¹)
  have hr : R =ᶠ[𝓝 z] L.conjugationInChart c ∘ (u ∘ φ) := by
    filter_upwards [hφ.continuousAt.eventually hg.near_chart] with w hw
    simp only [R,conjugationInChart,Function.comp_apply,u,(L.coord 1).left_inv hw,
      mul_inv_rev,mul_assoc]
  have h0 : (u ∘ φ) z = L.coord 1 1 := by simp [u]
  have ha : AnalyticAt ℂ (L.conjugationInChart c) ((u ∘ φ) z) := by
    rw [h0]; exact L.conjugation_analytic c
  have hs : ContDiffAt ℝ ∞ (u ∘ φ) z :=
    hg.2.1.comp z (f := φ) (hφ.contDiffAt.restrict_scalars ℝ)
  refine ⟨L.contMul.continuousAt.comp (f := fun w => (c,g (φ w)))
    (continuousAt_const.prodMk (hg.1.comp hφ.continuousAt)),
    ((ha.contDiffAt.restrict_scalars ℝ).comp z hs).congr_of_eventuallyEq hr,?_⟩
  change dbar R z 1 = _
  rw [dbar_congr_germ hr,dbar_holomorphic_comp ha.differentiableAt
    (hs.differentiableAt (by simp)),h0,L.dbar_reparam (u := u) hφ.differentiableAt
    (hg.2.1.differentiableAt (by simp)),he]
  change L.frameAd c (conj (deriv φ z) • dbar u (φ z) 1) = _
  rw [show dbar u (φ z) 1 = -B (φ z) from hg.2.2,smul_neg,map_neg]

end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.LieCharts
end
