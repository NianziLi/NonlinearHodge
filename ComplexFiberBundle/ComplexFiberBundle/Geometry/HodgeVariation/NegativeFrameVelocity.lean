import ComplexFiberBundle.Geometry.HodgeVariation.HorizontalFrameVelocity
import ComplexFiberBundle.Geometry.HodgeVariation.FlatCurvature
import ComplexFiberBundle.Geometry.HodgeVariation.GaugeReading

noncomputable section
open Set Filter
open scoped Topology ContDiff ComplexConjugate
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison.Isom
open ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential

namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked.FramedAtlas

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open NonlinearHodge.PaperGeometry
open NzLean.NonlinearHarmonicMetrics.Definition515
open NzLean.NonlinearHarmonicMetrics.CentralCompactImaginaryReturn

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [ConnectedSpace G] [T2Space G]
    {d : ℕ} {e : OpenPartialHomeomorph G (Coord d)}
    {L : ComplexLieChart e} {K : Subgroup G}

local notation "Λ" => LieCharts.ofComplex e L
local notation "H₀" => LieCharts.dolbeaultCharts (LieCharts.ofComplex e L)
variable {Q E S ι κ α F : Type*}
    [TopologicalSpace Q] [TopologicalSpace S]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    [CompleteSpace F]
    {A : Atlas Q E S G ι} {D : Charts S (Fin 2 → ℝ) α}
    {j : CurveAtlas S κ} {u : FixedTensor ι E (Coord d)} {R : Set Q}
    {i : κ} {z : ℂ}

/-- Negating the Higgs field leaves the holomorphic sections unchanged. -/
def oppositeHiggs (U : FramedAtlas A j H₀ u) : FramedAtlas A j H₀ (rescale (-1) u) where
  σ := U.σ
  φ i z := -U.φ i z
  frame i z hz := by
    obtain ⟨⟨ht,hp,hc,hj⟩,he⟩ := U.frame i z hz
    refine ⟨⟨ht,hp,hc,?_⟩,he⟩
    intro k hk
    obtain ⟨hd,ha⟩ := hj k hk
    refine ⟨hd,fun v => ⟨(ha v).1,?_⟩⟩
    simp only [rescale,neg_apply,(ha v).2,neg_one_smul,smul_neg]
  hol i z hz := (U.hol i z hz).neg
  glue := U.glue

/-- Read a horizontal section of the negative Higgs connection in the
original holomorphic frames. The two Higgs components both change sign. -/
theorem negative_frame_velocity (U : FramedAtlas A j H₀ u) (pr : Principal A D H₀)
    (hg : ComplexSemisimple H₀ 1) (hu : fixedPair A H₀ 1 F u)
    (hj : CurveCompatible j D) (σ : Cartan L K) (hR : Reduction A K R)
    {c : κ → ℂ → G}
    (hc : ∀ i z, z ∈ (j.e i).target → A.R (c i z) (U.σ i z) ∈ R ∧ ProductChart.Into H₀ (c i) z)
    (P : letI := hg.chartRing; letI := hg.chartAlgebra; HiggsData (U.asAdjoint pr hg))
    {i : κ} {z : ℂ} (hz : z ∈ (j.e i).target)
    (hφ : letI := hg.chartRing; letI := hg.chartAlgebra; P.H.a i z = U.φ i z)
    (hdag : letI := hg.chartRing; letI := hg.chartAlgebra
      ∀ g, A.R g (U.σ i z) ∈ R → ∀ v, P.dag i z v =
        adjointAt H₀ 1 g (σ.adjoint (adjointAt H₀ 1 g⁻¹ v)))
    {s : S → Q} (hproj : ∀ᶠ y in 𝓝 ((j.e i).symm z), A.π (s y) = y)
    (hflat : FlatAt A (rescale (-higgsFactor) u) R H₀ 1 σ.adjoint s ((j.e i).symm z)) :
    letI := hg.chartRing
    letI := hg.chartAlgebra
    let g := fun w => U.ratio pr i (s ((j.e i).symm w))
    ContinuousAt g z ∧ DifferentiableAt ℝ (fun ξ => (H₀).c 1 (g ξ * (g z)⁻¹)) z ∧
      ∀ a : ℂ, rightVelocity H₀ 1 g z a =
        -(a • (chernCoefficient P H₀ 1 c i z + -higgsPart P i z) + conj a • -adjointPart P i z) := by
  let := hg.chartRing
  let := hg.chartAlgebra
  let V := U.oppositeHiggs
  have hv := rescale_fixed (-1) hu
  let N : HiggsData (V.asAdjoint pr hg) := ⟨V.asHiggs pr hg hv,P.reduction⟩
  have he : rescale (-higgsFactor) u = rescale higgsFactor (rescale (-1) u) := by
    simp only [rescale,smul_smul,mul_neg_one]
  rw [he] at hflat
  have hn : N.H.a i z = V.φ i z := by
    change V.table i z = V.φ i z
    simp [table,hz]
  have hq : higgsPart N i z = -higgsPart P i z := by
    unfold higgsPart
    rw [hn,hφ]
    exact smul_neg _ _
  have hb : adjointPart N i z = -adjointPart P i z := by
    change N.dag i z (higgsPart N i z) = _
    rw [hq,map_neg]
    rfl
  have hh := flat_frame_velocity V pr hg hv hj σ hR hc N hz hn hdag hproj hflat
  intro g
  refine ⟨hh.1,hh.2.1,fun a => ?_⟩
  rw [← hq,← hb]
  exact hh.2.2 a

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked.FramedAtlas
end
