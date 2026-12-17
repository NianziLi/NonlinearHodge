import ComplexFiberBundle.Geometry.Mabuchi.ChartMabuchiTrace

noncomputable section
open Set Filter Topology ChartedSpace MeasureTheory
open scoped Manifold ContDiff
open NonlinearHodge.PaperGeometry
open NzLean.NonlinearHarmonicMetrics.Definition515
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Analysis.HarmonicMaps
open ComplexFiberBundle.Analysis.HarmonicMaps.CompactRealFormMetricDescent
open ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
open ComplexFiberBundle.Geometry.Mabuchi
open Orbit Orbit.LieChart GeodesicTrace InducedOrbit IntegralTransport PotentialConnection
namespace ComplexFiberBundle.Geometry.Mabuchi.HarmonicOrbit

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

open NzLean.Algebra.RealFormDifferentialExtension
open ComplexFiberBundle.Analysis.HarmonicMaps.CartanGeometry
open ComplexFiberBundle.Analysis.HarmonicMaps.CartanHorizontalCurvature

variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace E G]
  [LieGroup 𝓘(ℂ,E) ∞ G] [IsTopologicalGroup G]
  {K : Subgroup G} [ChartedSpace X K] [LieGroup 𝓘(ℝ,X) ∞ K]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [ChartedSpace V (G ⧸ K)] [IsManifold 𝓘(ℝ,V) ∞ (G ⧸ K)]
  [FiniteDimensional ℂ E] [FiniteDimensional ℝ V] [FiniteDimensional ℝ X]
  {m : (G ⧸ K) → V →L[ℝ] V →L[ℝ] ℝ}

local notation "πK" => (QuotientGroup.mk : G → G ⧸ K)

/-- Horizontal rays for the actual invariant metric of the harmonic
map, expressed as two-jets in its given quotient charts. -/
theorem cartan_jet
    (hπ : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,V) ∞ πK)
    (hs : SmoothQuotientSections E K V)
    (hm : IsSmoothRiemannianMetric V m)
    (hinv : ∀ (b : G) (q : G ⧸ K) (v w : V),
        m (b • q)
          (chartDifferential V V (fun p : G ⧸ K => b • p) q v)
          (chartDifferential V V (fun p : G ⧸ K => b • p) q w) = m q v w)
    (hi : ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,E) ∞ K.subtype)
    (hsplit : Function.Bijective (fun z : X × X =>
      differential X E K.subtype z.1 + Complex.I • differential X E K.subtype z.2))
    (g : G) (x : X) (f : ℝ → G)
    (f0 : f 0 = 1) (fa : ∀ s t : ℝ, f (s+t) = f s * f t)
    (ft : Tendsto f (𝓝 0) (𝓝 1))
    (fd : HasDerivAt (fun t => chartAt E (1 : G) (f t))
      (Complex.I • differential X E K.subtype x) 0) :
    let v := quotientFrame X E K V g x
    ChartJet V (πK g) (fun t => πK (g * f t)) v (-(connection m (πK g) v v)) := by
  intro v
  let q := πK g
  let c := fun t => g * f t
  have he : c 0 = g := by simp [c,f0]
  have hc : ContinuousAt c 0 := by
    rw [ContinuousAt,he]
    simpa only [mul_one] using (tendsto_const_nhds (x := g)).mul ft
  have hp : ContinuousAt (fun t => πK (c t)) 0 := hπ.continuous.continuousAt.comp hc
  let a := A X E K V q x
  let r := fun t => pos K V q (c t)
  have hr : ∀ᶠ t in 𝓝 (0:ℝ), HasDerivAt r (a (c t)) t := by
    have hq : πK (c 0) ∈ (chartAt V q).source := by rw [he];exact mem_chart_source _ _
    filter_upwards [hp ((chartAt V q).open_source.mem_nhds hq)] with t ht
    exact orbit_deriv E g _ f f0 fa ft fd t (pos K V q)
      ((pos_smooth E K V hπ q (c t) ht).differentiableAt (by decide))
  have hJ (b : G) : Function.Bijective (translatedFrame X E K V b) := by
    rw [← quotientFrame_eq_translatedFrame X E K V hπ hs]
    exact quotientFrame_bijective X E K V hi hsplit hπ hs b
  have ha : πK g ∈ (chartAt V q).source := mem_chart_source _ _
  have hd : HasDerivAt (deriv r) (-(connection m q v v)) 0 := by
    have ht : πK (c 0) ∈ (chartAt V q).source := he.symm ▸ ha
    have H : HasDerivAt (fun t => a (c t)) (horizontal X E K a (c 0) x) 0 :=
      orbit_deriv E g _ f f0 fa ft fd 0 a
        ((A_smooth X E K V hπ q x (c 0) ht).differentiableAt (by decide))
    rw [he,horizontal_A X E K V hπ hs m hinv hi hJ hm (metricInChart_smooth hm) q g ha x x] at H
    exact H.congr_of_eventuallyEq (hr.mono fun t h => h.deriv)
  have hv := hr.self_of_nhds.deriv
  rw [he] at hv
  exact ⟨congrArg πK he,hp,⟨hr.mono fun _ h => h.differentiableAt,hd.differentiableAt⟩,hv,hd.deriv⟩

end ComplexFiberBundle.Geometry.Mabuchi.HarmonicOrbit
end
