import NonlinearBKNMorphism.Geometry.HarmonicMetric.ClassMetric

/-!
# Changing the metric on a line over a general complex model

The product norm on a chart need not come from an inner product. All
curvature identities use the real Levi form of the chosen potential.
-/

noncomputable section
namespace NonlinearBKNMorphism.HarmonicMetric.CompactPositive

open Filter Set Subfibrations Bochner Coupling.Global
open scoped Manifold Topology ContDiff

set_option maxHeartbeats 1000000

variable {A B X S : Type}
  [NormedAddCommGroup A] [NormedSpace ℂ A] [FiniteDimensional ℂ A]
  [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
  [TopologicalSpace X] [ChartedSpace A X] [IsManifold 𝓘(ℂ,A) 1 X]
  [TopologicalSpace S] [ChartedSpace B S] [IsManifold 𝓘(ℂ,B) 1 S]

local notation "IX" => 𝓘(ℝ,A)
local notation "IS" => 𝓘(ℝ,B)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IC" => 𝓘(ℂ,A)
local notation "IB" => 𝓘(ℂ,B)

open private chart_regular from NonlinearBKNMorphism.Geometry.Subfibrations.LeviForm
open private levi_multiple from NonlinearBKNMorphism.Geometry.HarmonicMetric.ChernPower

omit [FiniteDimensional ℂ A] in
theorem levi_sum {f g : A → ℝ} {x : A}
    (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x) (a b : A) :
    levi (f + g) x ![a,b] = levi f x ![a,b] + levi g x ![a,b] := by
  have he : fderiv ℝ (f + g) =ᶠ[𝓝 x] fderiv ℝ f + fderiv ℝ g := by
    filter_upwards [(hf.of_le (m := 1) (by simp)).eventually (by simp),
      (hg.of_le (m := 1) (by simp)).eventually (by simp)] with y h₁ h₂
    exact ((h₁.differentiableAt one_ne_zero).hasFDerivAt.add
      (h₂.differentiableAt one_ne_zero).hasFDerivAt).fderiv
  have h₁ := ((hf.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have h₂ := ((hg.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
  erw [levi_apply (hf.add hg),he.fderiv_eq,(h₁.add h₂).fderiv,levi_apply hf,levi_apply hg]
  simp only [add_apply]
  ring

variable (L : Bochner.Line.Atlas A X) (u : X → ℝ)

/-- Keep the holomorphic transition functions and rescale the metric. -/
def scale (hu : ContMDiff IX 𝓘(ℝ,ℝ) ∞ u) : Bochner.Line.Atlas A X where
  U := L.U
  opened := L.opened
  center := L.center
  g := L.g
  reg := L.reg
  diag := L.diag
  cocycle := L.cocycle
  h i y := L.h i y * Real.exp (-2 * Real.pi * u y)
  pos i y hy := mul_pos (L.pos i y hy) (Real.exp_pos _)
  smooth i y hy := by
    have h : ContDiff ℝ ∞ (fun t : ℝ => Real.exp (-2 * Real.pi * t)) :=
      (contDiff_const.mul contDiff_id).exp
    exact (L.smooth i y hy).mul ((h.contMDiff _).comp y (hu y))
  metric i j y hi hj := by rw [L.metric i j y hi hj]; ring

theorem scale_curvature (hu : ContMDiff IX IR ∞ u) (y : X) (a b : A) :
    val (scale L u hu).c₁ y ![a,b] =
      val L.c₁ y ![a,b] + val (ddc A u) y ![a,b] / 2 := by
  let _ := complexAtlasSmooth A X
  let _ := realAtlasOfComplex A X
  let c := chartAt A y
  have hy : y ∈ c.source := mem_chart_source _ _
  have hx := c.map_source hy
  have ht : c.symm (c y) ∈ L.U y := by rw [c.left_inv hy]; exact L.center _
  have hv : (scale L u hu).logWeight y ∘ c.symm =ᶠ[𝓝 (c y)]
      L.logWeight y ∘ c.symm + (-2 * Real.pi) • (u ∘ c.symm) := by
    filter_upwards [(c.symm.continuousAt hx).preimage_mem_nhds ((L.opened y).mem_nhds ht)]
      with z hz
    change Real.log (L.h y (c.symm z) * Real.exp (-2 * Real.pi * u (c.symm z))) =
      Real.log (L.h y (c.symm z)) + (-2 * Real.pi) * u (c.symm z)
    rw [Real.log_mul (L.pos _ _ hz).ne' (Real.exp_pos _).ne',Real.log_exp]
  have hf : ContDiffAt ℝ ∞ (L.logWeight y ∘ c.symm) (c y) := L.chart_log _ hx ht
  have hg : ContDiffAt ℝ ∞ (u ∘ c.symm) (c y) := chart_regular hu y y hy
  change (scale L u hu).c₁ y ![a,b] = L.c₁ y ![a,b] + _
  rw [(scale L u hu).c₁_eq_ddc ((scale L u hu).center y),L.c₁_eq_ddc (L.center y)]
  change -(4 * Real.pi)⁻¹ * levi ((scale L u hu).logWeight y ∘ c.symm) (c y) ![a,b] =
    -(4 * Real.pi)⁻¹ * levi (L.logWeight y ∘ c.symm) (c y) ![a,b] +
      levi (u ∘ c.symm) (c y) ![a,b] / 2
  have h' : ContDiffAt ℝ ∞ ((-2 * Real.pi) • (u ∘ c.symm)) (c y) := hg.const_smul (-2 * Real.pi)
  rw [levi_congr hv,levi_sum hf h',levi_multiple hg,
    ContinuousAlternatingMap.smul_apply,smul_eq_mul]
  have hπ := Real.pi_pos.ne'
  field_simp
  ring

end NonlinearBKNMorphism.HarmonicMetric.CompactPositive
