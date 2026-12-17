import ComplexFiberBundle.Geometry.HodgeVariation.ChernReadout
import ComplexFiberBundle.Geometry.HodgeVariation.ChernCurveLimit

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

/-- The flatness test on the total space gives the logarithmic differential
of the section along every differentiable base curve. -/
theorem flat_curve_velocity (U : FramedAtlas A j H₀ u) (pr : Principal A D H₀)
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
    (hflat : FlatAt A (rescale higgsFactor u) R H₀ 1 σ.adjoint s ((j.e i).symm z)) :
    letI := hg.chartRing
    letI := hg.chartAlgebra
    let g := fun w => U.ratio pr i (s ((j.e i).symm w))
    ∀ γ : ℝ → ℂ, γ 0 = z → ∀ a : ℂ, HasDerivAt γ a 0 →
      ContinuousAt (g ∘ γ) 0 ∧
      HasDerivAt (fun t => (H₀).c 1 (g (γ t) * (g z)⁻¹))
        (-a • (chernCoefficient P H₀ 1 c i z + higgsPart P i z) - conj a • adjointPart P i z) 0 := by
  let := hg.chartRing
  let := hg.chartAlgebra
  intro g γ hγ a ha
  let b := c i z
  let r := (g z)⁻¹ * b
  let β := fun t => A.R r (s (A.π (U.σ i (γ t))))
  obtain ⟨h₀,hβ,heq⟩ := flat_frame_velocity_input U pr hz hproj b hγ ha
  obtain ⟨j₀,hj₀,w₀,hw₀⟩ := frame_lift_velocity U hz hγ ha
  have hc₀ := (hc i z hz).1
  have hr : A.R r (s ((j.e i).symm z)) ∈ R := by rw [h₀]; exact hc₀
  have hh := hflat (U.σ i ∘ γ) (U.σ i z) (U.frame i z hz).1.2.1 j₀ hj₀ w₀ hw₀ r hr
  rw [h₀] at hh
  obtain ⟨hcont,hder⟩ := horizontal_centered_velocity U pr hg hu hj σ hR hc hz
    (P.dag i z) (hdag b hc₀) (β := β) hh hβ
  have heq' : (g ∘ γ) =ᶠ[𝓝 0] (fun t => (U.ratio pr i (β t) * b⁻¹) * g z) := by
    filter_upwards [heq] with t ht
    change U.ratio pr i (β t) * b⁻¹ = g (γ t) * (g z)⁻¹ at ht
    rw [ht,inv_mul_cancel_right,Function.comp_apply]
  refine ⟨((hcont.mul continuousAt_const).mul continuousAt_const).congr heq'.symm,?_⟩
  rw [chernCoefficient_on P H₀ 1 c i z hz]
  unfold adjointPart higgsPart
  rw [hφ]
  exact hder.congr_of_eventuallyEq (heq.symm.fun_comp ((H₀).c 1))

/-- In a holomorphic frame the right logarithmic derivative of a flat
section is the negative of the Chern form plus the two Higgs terms. -/
theorem flat_frame_velocity (U : FramedAtlas A j H₀ u) (pr : Principal A D H₀)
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
    (hflat : FlatAt A (rescale higgsFactor u) R H₀ 1 σ.adjoint s ((j.e i).symm z)) :
    letI := hg.chartRing
    letI := hg.chartAlgebra
    let g := fun w => U.ratio pr i (s ((j.e i).symm w))
    ContinuousAt g z ∧ DifferentiableAt ℝ (fun ξ => (H₀).c 1 (g ξ * (g z)⁻¹)) z ∧
      ∀ a : ℂ, rightVelocity H₀ 1 g z a =
        -(a • (chernCoefficient P H₀ 1 c i z + higgsPart P i z) + conj a • adjointPart P i z) := by
  let := hg.chartRing
  let := hg.chartAlgebra
  intro g
  exact centered_speed_of_curves H₀ 1 g z
    (chernCoefficient P H₀ 1 c i z + higgsPart P i z) (adjointPart P i z)
    (flat_curve_velocity U pr hg hu hj σ hR hc P hz hφ hdag hproj hflat)

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked.FramedAtlas
end
