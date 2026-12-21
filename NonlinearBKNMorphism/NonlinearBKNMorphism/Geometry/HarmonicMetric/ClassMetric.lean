import NonlinearBKNMorphism.Geometry.HarmonicMetric.KahlerPotentialBridge
import NonlinearBKNMorphism.Geometry.HarmonicMetric.ChernPower
import NonlinearBKNMorphism.Geometry.HarmonicMetric.VerticalRicci

/-!
# Realization of a Kähler class by a Hermitian line metric

Changing the squared lengths by exp(−2πu) adds ddᶜu/2 to the
Chern representative. In particular, only equality of real classes
is needed on the model of an associated polarized family.
-/

noncomputable section
namespace NonlinearBKNMorphism.Polarized.Potential

open Filter Subfibrations Bochner Coupling.Global
open scoped Manifold Topology ContDiff
set_option maxHeartbeats 950000

variable {Y E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [TopologicalSpace Y] [ChartedSpace E Y]

open private chart_regular from NonlinearBKNMorphism.Geometry.Subfibrations.LeviForm
open private levi_multiple from NonlinearBKNMorphism.Geometry.HarmonicMetric.ChernPower

theorem levi_sum {f g : E → ℝ} {x : E}
    (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x) (a b : E) :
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

variable (M : Bochner.Line.Atlas E Y) (u : Y → ℝ) (hu : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ u)

def correct (hu : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ u) : Bochner.Line.Atlas E Y where
  U := M.U
  opened := M.opened
  center := M.center
  g := M.g
  reg := M.reg
  diag := M.diag
  cocycle := M.cocycle
  h i y := M.h i y * Real.exp (-2 * Real.pi * u y)
  pos i y hy := mul_pos (M.pos i y hy) (Real.exp_pos _)
  smooth i y hy := by
    have h : ContDiff ℝ ∞ (fun t : ℝ => Real.exp (-2 * Real.pi * t)) :=
      (contDiff_const.mul contDiff_id).exp
    exact (M.smooth i y hy).mul ((h.contMDiff _).comp y (hu y))
  metric i j y hi hj := by rw [M.metric i j y hi hj]; ring

variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) 1 Y]

theorem correct_curvature (y : Y) (a b : E) :
    val (correct M u hu).c₁ y ![a,b] =
      val M.c₁ y ![a,b] + val (ddc E u) y ![a,b] / 2 := by
  let _ := complexAtlasSmooth E Y
  let _ := realAtlasOfComplex E Y
  let c := chartAt E y
  have hy : y ∈ c.source := mem_chart_source _ _
  have hx := c.map_source hy
  have ht : c.symm (c y) ∈ M.U y := by rw [c.left_inv hy]; exact M.center _
  have hv : (correct M u hu).logWeight y ∘ c.symm =ᶠ[𝓝 (c y)]
      M.logWeight y ∘ c.symm + (-2 * Real.pi) • (u ∘ c.symm) := by
    filter_upwards [(c.symm.continuousAt hx).preimage_mem_nhds ((M.opened y).mem_nhds ht)]
      with z hz
    change Real.log (M.h y (c.symm z) * Real.exp (-2 * Real.pi * u (c.symm z))) =
      Real.log (M.h y (c.symm z)) + (-2 * Real.pi) * u (c.symm z)
    rw [Real.log_mul (M.pos _ _ hz).ne' (Real.exp_pos _).ne',Real.log_exp]
  have hf : ContDiffAt ℝ ∞ (M.logWeight y ∘ c.symm) (c y) := M.chart_log _ hx ht
  have hg : ContDiffAt ℝ ∞ (u ∘ c.symm) (c y) := chart_regular hu y y hy
  change (correct M u hu).c₁ y ![a,b] = M.c₁ y ![a,b] + _
  rw [(correct M u hu).c₁_eq_ddc ((correct M u hu).center y),M.c₁_eq_ddc (M.center y)]
  change -(4 * Real.pi)⁻¹ * levi ((correct M u hu).logWeight y ∘ c.symm) (c y) ![a,b] =
    -(4 * Real.pi)⁻¹ * levi (M.logWeight y ∘ c.symm) (c y) ![a,b] +
      levi (u ∘ c.symm) (c y) ![a,b] / 2
  have h' : ContDiffAt ℝ ∞ ((-2 * Real.pi) • (u ∘ c.symm)) (c y) := hg.const_smul (-2 * Real.pi)
  rw [levi_congr hv,levi_sum hf h',levi_multiple hg,
    ContinuousAlternatingMap.smul_apply,smul_eq_mul]
  have hπ := Real.pi_pos.ne'
  field_simp
  ring

variable [T2Space Y] [CompactSpace Y]

theorem realize_class {Ω : TwoForm E Y}
    (hΩ : Subfibrations.Hermitian (baseComplex E Y) Ω) (hc : ClosedTwo Ω)
    (hclass : ExactTwo (Ω - M.c₁)) :
    ∃ N : Bochner.Line.Atlas E Y, N.U = M.U ∧ N.g = M.g ∧ N.c₁ = Ω := by
  have ht : TypeEleven (baseComplex E Y) (Ω - M.c₁) := by
    intro y v w
    simp only [Pi.sub_apply,ContinuousAlternatingMap.sub_apply,hΩ.2.1 y v w,M.type_c₁ y v w]
  obtain ⟨v,hv,hd⟩ := exact_two_ddc Ω hΩ hc hclass ht
  refine ⟨correct M v hv,rfl,rfl,?_⟩
  funext y
  apply two_ext
  intro a b
  change val (correct M v hv).c₁ y ![a,b] = val Ω y ![a,b]
  rw [correct_curvature,hd]
  change val M.c₁ y ![a,b] + 2 * (val Ω y ![a,b] - val M.c₁ y ![a,b]) / 2 = _
  ring

end NonlinearBKNMorphism.Polarized.Potential

