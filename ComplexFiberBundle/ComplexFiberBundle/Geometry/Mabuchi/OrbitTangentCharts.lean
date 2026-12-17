import ComplexFiberBundle.Geometry.Mabuchi.InvariantCartanJet
import ComplexFiberBundle.Geometry.Mabuchi.MabuchiChartJets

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

variable {P : LieChart G E}

omit [FiniteDimensional ℂ E] [FiniteDimensional ℝ X] in
/-- Relate the two real-form tangent conventions by differentiating
the inclusion in the chart of the orbit construction. -/
theorem compact_directions
    (hr : P.e ∈ IsManifold.maximalAtlas 𝓘(ℝ,E) ∞ G)
    (hc : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ P.e.symm 0)
    (hi : ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,E) ∞ K.subtype) :
    ∃ T : X →ₗ[ℝ] P.lie K, ∀ (L : P.Exponential) (x : X),
      HasDerivAt (fun t : ℝ => chartAt E (1 : G)
        (L.exp (t • P.axisMap K (T x)))) (Complex.I • differential X E K.subtype x) 0 := by
  let c := chartAt X (1 : K)
  let b := c 1
  let u := fun z => K.subtype (c.symm z)
  have hm : b ∈ c.target := c.map_source (mem_chart_source _ _)
  have he : u b = 1 := by
    unfold u b
    rw [c.left_inv (mem_chart_source _ _)]
    rfl
  have du : ContMDiffAt 𝓘(ℝ,X) 𝓘(ℝ,E) ∞ u b := by
    exact (hi (c.symm b)).comp b (contMDiffOn_chart_symm.contMDiffAt (c.open_target.mem_nhds hm))
  have dP : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ P.e (u b) := by
    rw [he]
    exact contMDiffAt_of_mem_maximalAtlas hr P.one_mem
  let A := fderiv ℝ (P.e ∘ u) b
  have dA : HasFDerivAt (P.e ∘ u) A b :=
    ((contMDiffAt_iff_contDiffAt.mp (dP.comp b du)).differentiableAt (by simp)).hasFDerivAt
  have hA (x : X) : A x ∈ P.lie K := by
    let l := fun t : ℝ => b + t • x
    have el : l 0 = b := by simp [l]
    have dl : HasDerivAt l x 0 := by
      simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const x).const_add b
    refine ⟨u ∘ l,⟨(congrArg u el).trans he,
      du.continuousAt.comp_of_eq dl.continuousAt el,?_⟩,
      Eventually.of_forall fun t => (c.symm (l t)).property⟩
    have dA' : HasFDerivAt (P.e ∘ u) A (l 0) := el.symm ▸ dA
    exact dA'.comp_hasDerivAt 0 dl
  let T := A.toLinearMap.codRestrict _ hA
  refine ⟨T,?_⟩
  let w := fun z => chartAt E (1 : G) (P.e.symm z)
  have dw : DifferentiableAt ℂ w 0 := by
    have hc' : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ (chartAt E (1 : G)) (P.e.symm 0) := by
      rw [P.symm_zero]
      exact contMDiffOn_chart.contMDiffAt ((chartAt E (1 : G)).open_source.mem_nhds (mem_chart_source E _))
    exact (contMDiffAt_iff_contDiffAt.mp (hc'.comp 0 hc)).differentiableAt (by simp)
  let B := fderiv ℂ w 0
  have dB : HasFDerivAt w (B.restrictScalars ℝ) 0 := dw.hasFDerivAt.restrictScalars ℝ
  have hB (x : X) : B (A x) = differential X E K.subtype x := by
    have hb : HasFDerivAt w (B.restrictScalars ℝ) ((P.e ∘ u) b) := by
      rw [Function.comp_apply,he,P.centre];exact dB
    have eq : coordMap X E K.subtype =ᶠ[𝓝 b] w ∘ (P.e ∘ u) := by
      have hp : u b ∈ P.e.source := he.symm ▸ P.one_mem
      filter_upwards [du.continuousAt (P.e.open_source.mem_nhds hp)] with t ht
      exact congrArg (chartAt E (1 : G)) (P.e.left_inv ht).symm
    exact (DFunLike.congr_fun ((hb.comp b dA).congr_of_eventuallyEq eq).fderiv x).symm
  intro L x
  let f := fun t : ℝ => L.exp (t • P.axisMap K (T x))
  have df : P.Curve f (P.axisMap K (T x)) := L.tangent _
  have hb : HasFDerivAt w (B.restrictScalars ℝ) (P.e (f 0)) := by
    rw [df.start,P.centre];exact dB
  have h := hb.comp_hasDerivAt 0 df.speed
  change HasDerivAt _ (B (Complex.I • A x)) _ at h
  rw [map_smul,hB] at h
  exact h.congr_of_eventuallyEq (df.inverse_chart.mono fun _ h =>
    congrArg (chartAt E (1 : G)) h.symm)

omit [IsScalarTower ℝ ℂ E] [IsTopologicalGroup G]
  [FiniteDimensional ℂ E] [FiniteDimensional ℝ V] [LieGroup 𝓘(ℂ,E) ∞ G] in
theorem test_in_chart [LieGroup 𝓘(ℝ,E) ∞ G]
    (hr : P.e ∈ IsManifold.maximalAtlas 𝓘(ℝ,E) ∞ G)
    (hs : SmoothQuotientSections E K V)
    {f : G ⧸ K → ℝ} (hf : P.SmoothTest K f) (q : G ⧸ K) :
    ContDiffAt ℝ ∞ (f ∘ (chartAt V q).symm) (chartAt V q q) := by
  obtain ⟨s,hd,he⟩ := hs q
  let c := chartAt V q
  let x := c q
  let a := s q
  let u := fun z => a⁻¹ * s (c.symm z)
  have hm : x ∈ c.target := c.map_source (mem_chart_source V q)
  have hx : c.symm x = q := c.left_inv (mem_chart_source V q)
  have hu : u x = 1 := by unfold u;rw [hx];exact inv_mul_cancel a
  have hd' : ContMDiffAt 𝓘(ℝ,V) 𝓘(ℝ,E) ∞ s (c.symm x) := by rw [hx];exact hd
  have dh : ContMDiffAt 𝓘(ℝ,V) 𝓘(ℝ,E) ∞ u x :=
    contMDiffAt_const.mul (hd'.comp x (contMDiffOn_chart_symm.contMDiffAt (c.open_target.mem_nhds hm)))
  have hm' : u x ∈ P.e.source := hu.symm ▸ P.one_mem
  have de : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ P.e (u x) := contMDiffAt_of_mem_maximalAtlas hr hm'
  have hu' := contMDiffAt_iff_contDiffAt.mp (de.comp x dh)
  have hf' : ContDiffAt ℝ ∞ (fun z => f (project K (a * P.e.symm z))) ((P.e ∘ u) x) := by
    rw [Function.comp_apply,hu,P.centre];exact hf a
  apply (hf'.comp x hu').congr_of_eventuallyEq
  have ht := (c.continuousAt_symm hm).tendsto
  rw [hx] at ht
  filter_upwards [ht he,dh.continuousAt (P.e.open_source.mem_nhds hm')] with z hz hz'
  change f (c.symm z) = f (project K (a * P.e.symm (P.e (u z))))
  rw [P.e.left_inv hz',show a * u z = s (c.symm z) from mul_inv_cancel_left _ _]
  exact congrArg f hz.symm

end ComplexFiberBundle.Geometry.Mabuchi.HarmonicOrbit
end
