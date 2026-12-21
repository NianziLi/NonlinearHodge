import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatTestedEnergy
import NonlinearBKNMorphism.Analysis.HarmonicMaps.LiftedMetricAndVolume
import NonlinearBKNMorphism.Analysis.HarmonicMaps.CompactTestSummation
import NonlinearBKNMorphism.Analysis.HarmonicMaps.CompactTestInChart
import NonlinearBKNMorphism.Analysis.HarmonicMaps.VolumeIntegralTransfer

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff Manifold
open NonlinearHodge.PaperGeometry NonlinearHodge.PaperGeometry.Suspension
open NzLean.NonlinearHarmonicMetrics.SmoothHomotopyPrimitive (chartD)
open NzLean.NonlinearHarmonicMetrics.ConnectedActionPreservesKahlerClass (IsKahler)

namespace ComplexFiberBundle.Analysis.HarmonicMaps.LiftedSource
open HeatFlow.Parabolic CompactRealFormMetricDescent

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

universe u

variable {S : ComplexManifold.{u}} {D : Type u} [TopologicalSpace D] {π : D → S.carrier}
  [NormedSpace ℝ S.model] [IsScalarTower ℝ ℂ S.model] [CompactSpace S.carrier]
  [MeasurableSpace S.model] [BorelSpace S.model]
  [MeasurableSpace S.carrier] [BorelSpace S.carrier]
  {Y F : Type*} [TopologicalSpace Y] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [ChartedSpace F Y] [IsManifold 𝓘(ℝ,F) ∞ Y] [FiniteDimensional ℝ F]

local instance : FiniteDimensional ℝ S.model := FiniteDimensional.trans ℝ ℂ S.model

/-- In a lifted chart, test the evolution against a scalar function
supported downstairs. The coordinate flux couples to the derivative
of the same scalar test in the preferred frame, on every sheet. -/
theorem integrateEnergyVariation
    (hπ : IsCoveringMap π) (surj : Function.Surjective π)
    {om : S.carrier → Bil S.model} (hom : IsKahler om) {ν : Measure S.carrier}
    {h : Y → Bil F} (hh : IsSmoothRiemannianMetric F h)
    {u : D × ℝ → Y} {e q : S.carrier × ℝ → ℝ} (t : ℝ) (ht : t ∈ Ioo (-1:ℝ) 1) :
    letI : ChartedSpace S.model D := liftedChartedSpace (S := S) hπ.isLocalHomeomorph
    letI := realManifold (S := S) hπ
    letI : IsManifold 𝓘(ℝ,S.model) ∞ S.carrier := Submersion.underlyingRealManifold
    let g := metric (S := S) π om
    let k := metric (S := S) id om
    IsRiemannianVolume ν k →
    MetricHeatFlow g h u (fun p => e (π p.1,p.2)) (fun p => q (π p.1,p.2)) →
    ∀ J : S.carrier → S.model, (∀ (x : D) (y : Y) (z : S.model),
      z ∈ (chartAt S.model x).target →
      u ((chartAt S.model x).symm z,t) ∈ (chartAt F y).source →
      chartD x z (heatCurrent (metricInChart g x) (metricInChart h y)
        (chartAt F y ∘ u ∘ fun w => ((chartAt S.model x).symm w.1,w.2)) (z,t)) =
        J (π ((chartAt S.model x).symm z))) →
    Integrable (fun s => deriv (fun r => e (s,r)) t) ν ∧
    Integrable (fun s => q (s,t)) ν ∧
    (∫ s, deriv (fun r => e (s,r)) t ∂ν) = -2 * (∫ s, q (s,t) ∂ν) := by
  let : ChartedSpace S.model D := liftedChartedSpace (S := S) hπ.isLocalHomeomorph
  let : IsManifold 𝓘(ℝ,S.model) ∞ D := realManifold (S := S) hπ
  let : IsManifold 𝓘(ℝ,S.model) ∞ S.carrier := Submersion.underlyingRealManifold
  intro g k hν H J hj
  have hg := metric_smooth (S := S) hπ hom
  have hk := base_smooth (S := S) hom
  apply sumTestedVariation ν J
  intro s
  obtain ⟨x,rfl⟩ := surj s
  let b := chartAt S.model (π x)
  let c := chartAt S.model x
  let y := u (x,t)
  let a := chartAt F y
  let V := {z | z ∈ c.target ∧ u (c.symm z,t) ∈ a.source}
  have hV : V ∈ 𝓝 (b (π x)) := by
    rw [show b (π x) = c x from (chart_eq (S := S) hπ x x).symm]
    have hz := c.map_source (mem_chart_source S.model x)
    have hu : ContinuousAt u (x,t) :=
      (H.smooth.continuousOn.continuousAt
        ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨mem_univ _,ht⟩))
    have hw : ContinuousAt (fun z => u (c.symm z,t)) (c x) := by
      have he : ContinuousAt u (c.symm (c x),t) := by
        rwa [c.left_inv (mem_chart_source S.model x)]
      exact he.comp (f := fun z => (c.symm z,t))
        ((c.continuousAt_symm hz).prodMk_nhds continuousAt_const)
    have hw' : u (c.symm (c x),t) ∈ a.source := by
      rw [c.left_inv (mem_chart_source S.model x)]
      exact mem_chart_source F y
    exact inter_mem (c.open_target.mem_nhds hz) (hw (a.open_source.mem_nhds hw'))
  refine ⟨b.source ∩ b ⁻¹' V, inter_mem (chart_source_mem_nhds _ _)
    ((b.continuousAt (mem_chart_source _ _)) hV), ?_⟩
  intro f hf hs
  have hfs : tsupport f ⊆ b.source := hs.trans inter_subset_left
  obtain ⟨χ,hχ,hχk,hχs,hχe⟩ := compactTestInChart (π x) f hf hfs
  let W := b '' tsupport f
  have hw : W ⊆ V := by
    rintro z ⟨s,hs',rfl⟩
    exact (hs hs').2
  have hw' : W ⊆ b.target := by
    rintro z ⟨s,hs',rfl⟩
    exact b.map_source (hfs hs')
  have htest := H.testEnergyVariation hg hh x y t ht χ hχ hχk (hχs.trans hw)
  let μ := (Module.finBasis ℝ S.model).addHaar
  let ρ := volumeDensityInChart g x
  have transfer (f₀ : S.carrier → ℝ) (v : S.model → ℝ)
      (hf₀ : ∀ s, s ∉ tsupport f → f₀ s = 0)
      (hv : ∀ z, z ∉ tsupport χ → v z = 0)
      (he : ∀ z ∈ W, v z = ρ z * f₀ (b.symm z))
      (hi : Integrable v μ) :
      Integrable f₀ ν ∧ (∫ s, f₀ s ∂ν) = (∫ z, v z ∂μ) := by
    refine volumeIntegralTransfer hk hν (π x) f₀ v
      (fun s h => hf₀ s (fun h₁ => h (hfs h₁)))
      (fun z h => hv z (fun h₁ => h (hw' (hχs h₁)))) ?_ hi
    intro z hz
    by_cases hz' : z ∈ W
    · have hρ : ρ z = volumeDensityInChart k (π x) z :=
        congrArg chartVolumeDensity (metric_in_lifted_chart (S := S) hπ om x z (hw hz').1)
      rw [he z hz',hρ]
    · have hn : b.symm z ∉ tsupport f := fun h =>
        hz' ⟨b.symm z,h,b.right_inv hz⟩
      rw [hv z (fun h₁ => hz' (hχs h₁)),hf₀ _ hn,mul_zero]
  let P := fun w : S.model × ℝ => (c.symm w.1,w.2)
  let J' := heatCurrent (metricInChart g x) (metricInChart h y) (a ∘ u ∘ P)
  have hd := transfer (fun s => f s * deriv (fun r => e (s,r)) t)
    (fun z => ρ z * (χ z * deriv (fun r => e (π (c.symm z),r)) t))
    (fun s h => by rw [image_eq_zero_of_notMem_tsupport h,zero_mul])
    (fun z h => by rw [image_eq_zero_of_notMem_tsupport h,zero_mul,mul_zero])
    (fun z hz => by
      rw [hχe z (hw' hz),show π (c.symm z) = b.symm z from
        chart_symm (S := S) hπ x (hw hz).1]) htest.1
  have hq := transfer (fun s => f s * q (s,t))
    (fun z => ρ z * (χ z * q (π (c.symm z),t)))
    (fun s h => by rw [image_eq_zero_of_notMem_tsupport h,zero_mul])
    (fun z h => by rw [image_eq_zero_of_notMem_tsupport h,zero_mul,mul_zero])
    (fun z hz => by
      rw [hχe z (hw' hz),show π (c.symm z) = b.symm z from
        chart_symm (S := S) hπ x (hw hz).1]) htest.2.1
  have hflux := transfer (testPairing J f)
    (fun z => ρ z * fderiv ℝ χ z (J' (z,t)))
    (fun _ h => testPairing_zero J f h)
    (fun z h => by rw [fderiv_of_notMem_tsupport ℝ h]; simp)
    (fun z hz => by
      have hJ : chartD (π x) z (J' (z,t)) = J (b.symm z) := by
        rw [← chartD_sheet (S := S) hπ x (hw hz).1,
          ← show π (c.symm z) = b.symm z from chart_symm (S := S) hπ x (hw hz).1]
        exact hj x y z (hw hz).1 (hw hz).2
      rw [testPairing_inChart J f hf (π x) (hw' hz) χ hχe hJ]) htest.2.2.1
  refine ⟨hd.1,hq.1,hflux.1,?_⟩
  rw [hd.2,hq.2,hflux.2]
  exact htest.2.2.2

end ComplexFiberBundle.Analysis.HarmonicMaps.LiftedSource
end
