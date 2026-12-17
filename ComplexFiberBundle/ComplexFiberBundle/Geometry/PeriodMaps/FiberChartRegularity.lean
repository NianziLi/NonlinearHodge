import ComplexFiberBundle.Geometry.PeriodMaps.MovingProjectionDisks

noncomputable section
open Filter Topology Set
open scoped ContDiff Manifold
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open NonlinearHodge.PaperGeometry NonlinearHodge.PaperGeometry.MultiComplexRegularity
namespace ComplexFiberBundle.Geometry.PeriodMaps.DirectImage.RealPeriod.Cohomology

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {X S ι : Type} [TopologicalSpace X] [TopologicalSpace S]
    {D E : Type} [NormedAddCommGroup D] [NormedSpace ℂ D]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace D X] [ChartedSpace E S]
    {f : X → S} {s : S} {U : CoverDolbeault.OpenCover X ι}
    (k : AdaptedFrames.Atlas (E := D) (B := E) f U (Coord 1))

/-- Holomorphicity into the sliced fiber follows from ambient
holomorphicity, since fiber coordinates are vertical projections
of the adapted coordinates on the total space. -/
theorem fiber_contMDiffAt (_hk : k.InverseHolomorphic)
    {t : S} (g : ℂ → CurveFiber f t) {a : ℂ}
    (h : ∀ᶠ z in 𝓝 a, ContMDiffAt 𝓘(ℂ,ℂ) 𝓘(ℂ,D) ⊤ (fun w => (g w).val) z) :
    letI : ChartedSpace (Coord 1) (CurveFiber f t) := k.fiberChartedSpace t
    ContMDiffAt 𝓘(ℂ,ℂ) 𝓘(ℂ,Coord 1) ⊤ g a := by
  let : ChartedSpace (Coord 1) (CurveFiber f t) := k.fiberChartedSpace t
  let i := Classical.choose (k.fiberChart_cover t (g a))
  let v := fun w => (g w).val
  have hv : ContinuousAt v a := h.self_of_nhds.continuousAt
  have hg : ContinuousAt g a := by
    exact (tendsto_subtype_rng (p := fun x : X => f x = t) (f := g)
      (x := g a) (l := 𝓝 a)).mpr hv
  have hi : v a ∈ U.U i := (Classical.choose_spec (k.fiberChart_cover t (g a))).1
  have hd : ∀ᶠ z in 𝓝 a, DifferentiableAt ℂ (fun w => (k.chart i (v w)).2) z := by
    filter_upwards [h, hv.eventually ((U.U i).isOpen.eventually_mem hi)] with z hz hz'
    have h₁ : MDifferentiableAt 𝓘(ℂ,ℂ) 𝓘(ℂ,D) v z := hz.mdifferentiableAt (by simp)
    have h₂ := (k.total_derivative i ⟨v z,hz'⟩).mdifferentiableAt
    exact mdifferentiableAt_iff_differentiableAt.mp ((h₂.comp z h₁).snd)
  obtain ⟨W,hW,ho,ha⟩ := mem_nhds_iff.mp hd
  have hA : AnalyticAt ℂ (fun w => (k.chart i (v w)).2) a :=
    differentiableOn_analyticOnNhd ho (fun z hz =>
      (show DifferentiableAt ℂ (fun w => (k.chart i (v w)).2) z from hW hz).differentiableWithinAt)
      a ha
  refine contMDiffAt_iff.mpr ⟨hg,?_⟩
  exact (show ContDiffAt ℂ ⊤ (fun w => (k.chart i (v w)).2) a from hA.contDiffAt).contDiffWithinAt

/-- Restrict one parameter value of a moving disk to its actual fiber.
The extension away from the closed unit disk is irrelevant to its germs. -/
theorem MovingDisk.exists_fiber_param (hk : k.InverseHolomorphic)
    (d : MovingDisk D E f s) (u : E)
    (h : ∀ z : ℂ, ‖z‖ ≤ 1 → ∀ᶠ w in 𝓝 z,
      ContMDiffAt 𝓘(ℂ,ℂ) 𝓘(ℂ,D) ⊤ (d.param u) w ∧
        f (d.param u w) = (chartAt E s).symm u) :
    let t := (chartAt E s).symm u
    letI : ChartedSpace (Coord 1) (CurveFiber f t) := k.fiberChartedSpace t
    ∃ v : ℂ → CurveFiber f t, (∀ w, f (d.param u w) = t → (v w).val = d.param u w) ∧
      ∀ z, ‖z‖ ≤ 1 →
      ContMDiffAt 𝓘(ℂ,ℂ) 𝓘(ℂ,Coord 1) ⊤ v z ∧ (v z).val = d.param u z := by
  classical
  let t := (chartAt E s).symm u
  let : ChartedSpace (Coord 1) (CurveFiber f t) := k.fiberChartedSpace t
  let x₀ : CurveFiber f t := ⟨d.param u 0,(h 0 (by simp)).self_of_nhds.2⟩
  let v := fun w => if hw : f (d.param u w) = t then (⟨d.param u w,hw⟩ : CurveFiber f t) else x₀
  have he (w : ℂ) (hw : f (d.param u w) = t) : (v w).val = d.param u w := by
    unfold v
    rw [dite_eq_left hw]
  refine ⟨v,he,fun z hz => ⟨?_,he z (h z hz).self_of_nhds.2⟩⟩
  apply fiber_contMDiffAt k hk v
  filter_upwards [(h z hz).eventually_nhds] with w hw
  exact hw.self_of_nhds.1.congr_of_eventuallyEq (hw.mono fun q hq => he q hq.2)

end ComplexFiberBundle.Geometry.PeriodMaps.DirectImage.RealPeriod.Cohomology
end
