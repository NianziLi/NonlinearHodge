import ComplexFiberBundle.Geometry.HodgeVariation.HolomorphicDivision
import ComplexFiberBundle.Geometry.HodgeVariation.BarFrame

noncomputable section
open Set Filter Topology
open scoped ContDiff
open NonlinearHodge.PaperGeometry.LocalDolbeault
open NonlinearHodge.PaperGeometry.MultiComplexRegularity
namespace ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.LieCharts

set_option maxHeartbeats 2400000

variable {G : Type*} [Group G] [TopologicalSpace G] (L : LieCharts G)

private theorem divide_diff {u v : ℂ → Coord L.dim} {z : ℂ}
    (hu : DifferentiableAt ℝ u z) (hv : DifferentiableAt ℝ v z)
    (h₁ : u z = L.coord 1 1) (h₂ : v z = L.coord 1 1)
    (he : dbar u z 1 = dbar v z 1) (a b : G) :
    DifferentiableAt ℂ (fun w => L.divisionMap a b (u w,v w)) z := by
  let F := L.divisionMap a b
  have hw : DifferentiableAt ℂ F (u z,v z) := by rw [h₁,h₂]; exact L.division_hol a b
  have hdiag : DifferentiableAt ℂ F (u z,u z) := by rw [h₁]; exact L.division_hol a b
  have hd : dbar (fun w => F (u w,v w)) z 1 = dbar (fun w => F (u w,u w)) z 1 := by
    have d₁ := dbar_holomorphic_comp (f := fun w => (u w,v w)) (g := F)
      hw (hu.prodMk hv) 1
    have d₂ := dbar_holomorphic_comp (f := fun w => (u w,u w)) (g := F)
      hdiag (hu.prodMk hu) 1
    rw [dbar_prodMk hu hv,h₁,h₂,he] at d₁
    rw [dbar_prodMk hu hu,h₁,he] at d₂
    exact d₁.trans d₂.symm
  have hc : (fun w => F (u w,u w)) = (fun _ => L.coord (a⁻¹*b) (a⁻¹*b)) :=
    funext fun w => L.division_diagonal a b (u w)
  rw [hc,dbar_eq_zero_of_differentiableAt (differentiableAt_const _)] at hd
  apply differentiableAt_of_dbar_eq_zero
    ((hw.restrictScalars ℝ).comp z (f := fun w => (u w,v w)) (hu.prodMk hv))
  apply ContinuousLinearMap.ext
  intro c
  have hs := antiPart_smul (fderiv ℝ (fun w => F (u w,v w)) z) c 1
  change antiPart (fderiv ℝ (fun w => F (u w,v w)) z) 1 = 0 at hd
  rw [smul_eq_mul,mul_one,hd,smul_zero] at hs
  exact hs

variable {L} {B : ℂ → Coord L.dim} {g h : ℂ → G} {z : ℂ}

theorem BarFrameAt.near_chart (hg : L.BarFrameAt B g z) :
    ∀ᶠ w in 𝓝 z, g w * (g z)⁻¹ ∈ (L.coord 1).source := by
  have hc : ContinuousAt (fun w => g w * (g z)⁻¹) z :=
    L.contMul.continuousAt.comp (f := fun w => (g w,(g z)⁻¹)) (hg.1.prodMk continuousAt_const)
  exact hc ((L.coord 1).open_source.mem_nhds
    (by change g z * (g z)⁻¹ ∈ _; rw [mul_inv_cancel]; exact L.mem 1))

/-- Changes of two local frames solving the same (0,1) equation are
holomorphic. Both right logarithmic derivatives refer to the given atlas. -/
theorem BarFrameAt.transition (hg : L.BarFrameAt B g z) (hh : L.BarFrameAt B h z) :
    L.HolInGroup (fun w => (g w)⁻¹ * h w) z := by
  let u := fun w => L.coord 1 (g w * (g z)⁻¹)
  let v := fun w => L.coord 1 (h w * (h z)⁻¹)
  have h₁ : u z = L.coord 1 1 := by simp [u]
  have h₂ : v z = L.coord 1 1 := by simp [v]
  have hd := L.divide_diff (u := u) (v := v) (hg.2.1.differentiableAt (by simp))
    (hh.2.1.differentiableAt (by simp)) h₁ h₂ (hg.2.2.trans hh.2.2.symm) (g z) (h z)
  refine ⟨L.contMul.continuousAt.comp (f := fun w => ((g w)⁻¹,h w))
    ((L.contInv.continuousAt.comp hg.1).prodMk hh.1),hd.congr_of_eventuallyEq ?_⟩
  filter_upwards [hg.near_chart,hh.near_chart] with w hw hw'
  simp only [Function.comp_apply,divisionMap,u,v,(L.coord 1).left_inv hw,
    (L.coord 1).left_inv hw',inv_mul_cancel_right]

theorem frame_transition_analytic
    (hg : ∀ᶠ w in 𝓝 z, L.BarFrameAt B g w) (hh : ∀ᶠ w in 𝓝 z, L.BarFrameAt B h w) :
    AnalyticAt ℂ (fun w => L.coord ((g z)⁻¹ * h z) ((g w)⁻¹ * h w)) z := by
  let u := fun w => (g w)⁻¹ * h w
  have hu : ∀ᶠ w in 𝓝 z, L.HolInGroup u w := (hg.and hh).mono fun _ hw => hw.1.transition hw.2
  have hc := hu.self_of_nhds.1
  have hd : ∀ᶠ w in 𝓝 z, DifferentiableAt ℂ (L.coord (u z) ∘ u) w := by
    filter_upwards [hu,hc ((L.coord (u z)).open_source.mem_nhds (L.mem _))] with w hw hw'
    exact hw.in_chart hw'
  obtain ⟨s,hs,ho,hz⟩ := _root_.mem_nhds_iff.mp hd
  exact (show DifferentiableOn ℂ (L.coord (u z) ∘ u) s from fun w hw =>
    (show DifferentiableAt ℂ _ w from hs hw).differentiableWithinAt).analyticOnNhd ho _ hz

end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.LieCharts
end
