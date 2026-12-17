import ComplexFiberBundle.Geometry.HodgeVariation.MarkedFrameTransition

noncomputable section
open Set Filter
open scoped Topology ContDiff
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open NonlinearHodge.PaperGeometry.SemisimpleEnergy
namespace ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
variable {X S G : Type*} [TopologicalSpace X] [TopologicalSpace S]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {d : ℕ} {e : OpenPartialHomeomorph G (Coord d)}
    {f : X → S} {A : SmoothProjectiveCurves f}
    {L : ComplexLieChart e} {s t : S}
    {W V : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {I : W → W →L[ℝ] W} {J : V → V →L[ℝ] V}

namespace FiberFrame

variable (B : FiberFrame L A s I) (C : FiberFrame L A t J)

/-- Write the actual transition in the centered real coordinates and
differentiate its complex chart representation. -/
theorem transition (N : MarkedNeighborhood A s) (M : MarkedNeighborhood A t)
    (a : ↥(N.domain ∩ M.domain))
    (h0 : fiberChange N M L a (B.point 0) = C.point 0) :
    ∃ h : W → V, h 0 = 0 ∧ ContDiffAt ℝ 2 h 0 ∧
      (∀ᶠ w in 𝓝 0, ∀ v, fderiv ℝ h w (I w v) = J (h w) (fderiv ℝ h w v)) ∧
      ∀ᶠ w in 𝓝 0, C.point (h w) = fiberChange N M L a (B.point w) := by
  obtain ⟨g,hg,hga,hge⟩ := B.chart_transition C N M a h0
  let p : W → Coord B.chart.D.dim := fun w => (B.enter w).val
  let h := (C.leave ∘ g) ∘ p
  have hgp : g (p 0) = (C.enter 0).val := hg
  have hp : ContDiffAt ℝ 2 p 0 := B.enter_smooth
  have hg₂ : ContDiffAt ℂ 2 g (p 0) := hga.contDiffAt
  have hL : ContDiffAt ℝ 2 C.leave (g (p 0)) := hgp.symm ▸ C.leave_smooth
  have tg : Tendsto (g ∘ p) (𝓝 0) (𝓝 (C.enter 0).val) := by
    rw [← hgp]
    exact hg₂.continuousAt.tendsto.comp hp.continuousAt.tendsto
  have h₀ : h 0 = 0 := by
    change C.leave (g (p 0)) = 0
    rw [hgp,C.left.self_of_nhds]
  refine ⟨h,h₀,(hL.comp (p 0) (hg₂.restrict_scalars ℝ)).comp 0 hp,?_,?_⟩
  · filter_upwards [B.enter_I,tg.eventually C.leave_I,
      hp.eventually (by norm_num),hp.continuousAt.tendsto.eventually
      (hg₂.eventually (by norm_num)),tg.eventually (C.leave_smooth.eventually (by norm_num))]
      with w hw hl dp dg dl v
    have e₁ : DifferentiableAt ℝ p w := dp.differentiableAt (by norm_num)
    have e₂ : DifferentiableAt ℂ g (p w) := dg.differentiableAt (by norm_num)
    have e₃ : DifferentiableAt ℝ C.leave (g (p w)) := dl.differentiableAt (by norm_num)
    have hI (z : Coord B.chart.D.dim) :
        fderiv ℝ g (p w) (Complex.I • z) = Complex.I • fderiv ℝ g (p w) z := by
      rw [(e₂.hasFDerivAt.restrictScalars ℝ).fderiv]
      exact (fderiv ℂ g (p w)).map_smul Complex.I z
    change ∀ v, fderiv ℝ p w (I w v) = Complex.I • fderiv ℝ p w v at hw
    unfold h
    rw [fderiv_comp _ (e₃.comp _ (e₂.restrictScalars ℝ)) e₁,
        fderiv_comp _ e₃ (e₂.restrictScalars ℝ)]
    simp only [ContinuousLinearMap.comp_apply,hw,hI]
    exact hl _
  · filter_upwards [hp.continuousAt.tendsto.eventually hge,tg.eventually C.right] with w he hr
    obtain ⟨u,v,hu,hv,hc⟩ := he
    have eq : B.enter w = u := Subtype.ext hu.symm
    have e : C.enter (h w) = v := Subtype.ext (hr.trans hv.symm)
    unfold point
    rw [e,eq,hc]

end FiberFrame
end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison
end