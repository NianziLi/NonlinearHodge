import ComplexFiberBundle.Geometry.KahlerFibrations.CscKRigidity
import ComplexFiberBundle.Geometry.KahlerFibrations.CscKSmoothRealGradient
import ComplexFiberBundle.Geometry.KahlerFibrations.CscKScalarVariation
import Batteries.Tactic.OpenPrivate

noncomputable section
open Filter Set MeasureTheory
open scoped ContDiff Topology Manifold
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.Mabuchi
open ComplexFiberBundle.Geometry.Mabuchi.HolomorphicVariation
open ComplexFiberBundle.Geometry.Mabuchi.IntegralTransport
open ComplexFiberBundle.Geometry.KahlerFibrations.ComponentPrimitives
open ComplexFiberBundle.Geometry.KahlerFibrations.WeakPrimitive
open ComplexFiberBundle.Geometry.KahlerFibrations.WeakPrimitive.Distributional
namespace ComplexFiberBundle.Geometry.KahlerFibrations.CscK

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y] {om : Forms n Y}

open private currentTest currentTest_patch densityDiv densityDiv_eq from
  ComplexFiberBundle.Geometry.KahlerFibrations.CscKDivergence

variable [BorelSpace Y] [IsManifold 𝓘(ℂ,Coord n) ∞ Y] [CompactSpace Y] [T2Space Y]

/-- Integral of the divergence, for a field given by chart representatives. -/
theorem integral_wdiv (ho : Kahler om) {W : Patch n Y → Coord n → Coord n}
    (hl : PoissonFieldLaw W) (hw : ∀ c, ContDiffOn ℝ ∞ (W c) c.dom)
    {d : Y → ℝ} (hd : Continuous d)
    (he : ∀ c, ∀ x ∈ c.dom, d (c.param x) = wdiv (om c) (W c) x) :
    (∫ y, d y ∂kahlerVolume om) = 0 := by
  classical
  let V := poissonFieldOf W hl (fun c => (hw c).continuousOn)
  have hv (c : Patch n Y) (x : Coord n) (hx : x ∈ c.dom) :
      V.val c =ᶠ[𝓝 x] W c := by
    filter_upwards [c.openDom.mem_nhds hx] with z hz
    exact poissonFieldOf_apply W hl _ c z hz
  have hs (c : Patch n Y) : ContDiffOn ℝ ∞ (V.val c) c.dom := by
    intro x hx
    exact ((hw c).contDiffAt (c.openDom.mem_nhds hx)).congr_of_eventuallyEq
      (hv c x hx) |>.contDiffWithinAt
  have ht (c : Patch n Y) (x : Coord n) (hx : x ∈ c.dom) :
      densityDiv (om c) (V.val c) x = symplecticDensity (om c x) * d (c.param x) := by
    rw [densityDiv_eq ho (hs c) hx,he c x hx]
    unfold wdiv
    rw [(hv c x hx).fderiv_eq,(hv c x hx).eq_of_nhds]
  obtain ⟨A⟩ := finiteAtlasPartition n Y
  have hpatch (p : A.points) : ∃ ψ : Scalar n Y, (∀ y, ψ.val y = A.weight p y) ∧
      currentTest ho V ψ = -(∫ y, ψ.val y * d y ∂kahlerVolume om) := by
    let c := A.chart p
    have hχ : Test c (chartCut A p) := A.local_spec p
    obtain ⟨ψ,hψ,h₀,h⟩ := currentTest_patch ho V hs c hχ
    refine ⟨ψ,?_,?_⟩
    · intro y
      by_cases hy : y ∈ c.param '' c.dom
      · obtain ⟨z,hz,rfl⟩ := hy
        rw [hψ z hz]
        exact indicator_of_mem hz _
      · rw [h₀ y hy,A.supp p y hy]
    · rw [h,kahler_patch_integral ho c (g := fun y => ψ.val y * d y) (ψ.property.1.mul hd)
        (fun y hy => by rw [h₀ y hy,zero_mul])]
      congr 1
      rw [← integral_indicator c.openDom.measurableSet]
      apply integral_congr_ae
      filter_upwards with z
      by_cases hz : z ∈ c.dom
      · rw [indicator_of_mem hz,ht c z hz]
        rw [hψ z hz,smul_eq_mul]
        ring
      · rw [indicator_of_notMem hz,
          image_eq_zero_of_notMem_tsupport (fun h => hz (hχ.2.2 h)),zero_mul]
  choose ψ hψ hp using hpatch
  let C : Scalar n Y := ⟨fun _ => 1,continuous_const,fun _ _ _ => contDiffAt_const⟩
  have hc : currentTest ho V C = 0 := by
    change (∫ y, poissonMetric om (poissonGrad ho C).val V.val y ∂kahlerVolume om) = 0
    refine Eq.trans ?_ (integral_zero (μ := kahlerVolume om) Y ℝ)
    congr 1
    funext y
    obtain ⟨c,z,hz,rfl⟩ := patch_cover (n := n) y
    rw [poissonMetric_in_patch ho (poissonGrad ho C).property.1 V.property.1 c z hz,
      poissonGrad_in_patch ho C c z hz]
    refine ((kahlerGradientIn_spec ((ho.1 c).2.2 z hz).2.2.1
      (fderiv ℝ (C.val ∘ c.param) z)).2 (V.val c z)).trans ?_
    change fderiv ℝ (fun _ : Coord n => (1:ℝ)) z (V.val c z) = 0
    rw [fderiv_fun_const]
    rfl
  have heq : C = ∑ p, ψ p := by
    apply Subtype.ext
    funext y
    rw [Submodule.coe_sum, Finset.sum_apply]
    simp_rw [hψ]
    exact (A.partition y).symm
  rw [heq,map_sum] at hc
  simp_rw [hp] at hc
  rw [Finset.sum_neg_distrib,neg_eq_zero] at hc
  have hu : (fun y => d y) = fun y => ∑ p, (ψ p).val y * d y := by
    funext y
    simp_rw [hψ]
    rw [← Finset.sum_mul,A.partition,one_mul]
  conv_lhs => arg 2; rw [hu]
  rw [integral_finsetSum (f := fun p y => (ψ p).val y * d y) _ (fun p _ => poissonIntegrable ho ((ψ p).property.1.mul hd))]
  exact hc

end ComplexFiberBundle.Geometry.KahlerFibrations.CscK
end
