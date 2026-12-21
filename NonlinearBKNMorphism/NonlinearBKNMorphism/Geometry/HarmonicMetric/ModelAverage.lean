import NonlinearBKNMorphism.Geometry.HarmonicMetric.ModelDeterminant
import NonlinearBKNMorphism.Geometry.Correspondence.LeviAverage
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Averaging a polarizing log metric

For a smooth action of a compact Lie group, integrate the logarithmic
correction. The calculation is local on the model manifold and applies
also when the model or the compact group is disconnected.
-/

noncomputable section
namespace NonlinearBKNMorphism.Polarized.Principal
open Filter Subfibrations Coupling.Global Bochner HarmonicMetric.DetMetric RicciGenerator
open scoped Manifold ContDiff Topology

set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 180000

variable {E Y : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] [TopologicalSpace Y] [ChartedSpace E Y]
  [IsManifold 𝓘(ℂ,E) 1 Y] (Ω : TwoForm E Y)
  (hΩ : Subfibrations.Hermitian (baseComplex E Y) Ω)

local notation "C" => 𝓘(ℂ,E)
local notation "R" => 𝓘(ℝ,E)

open MeasureTheory MeasureTheory.Measure ProjectiveMonodromy Set TopologicalSpace

variable {J W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] [TopologicalSpace J] [ChartedSpace W J]

private theorem local_parameter {t : W} {s : Set W} (hs : s ∈ 𝓝 t) :
    ∃ σ : W → W, ContDiff ℝ ∞ σ ∧ (∀ z, σ z ∈ s) ∧ σ =ᶠ[𝓝 t] id := by
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp hs
  let b : ContDiffBump t := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
  refine ⟨fun z => t + b z • (z - t),
    contDiff_const.add (b.contDiff.smul (contDiff_id.sub contDiff_const)),fun z => hr' ?_,?_⟩
  · rw [Metric.mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,
      Real.norm_eq_abs,abs_of_nonneg b.nonneg,← dist_eq_norm]
    by_cases hz : dist z t < r
    · exact (mul_le_of_le_one_left dist_nonneg b.le_one).trans_lt hz
    · rw [b.zero_of_le_dist (le_of_not_gt hz),zero_mul]
      exact hr
  · filter_upwards [Metric.closedBall_mem_nhds t b.rIn_pos] with z hz
    rw [b.one_of_mem_closedBall hz,one_smul,add_sub_cancel,id_eq]


variable (a : J → Y → Y)

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) 1 Y] in
theorem action_family [IsManifold 𝓘(ℝ,W) ∞ J]
    (ha : ContMDiff (𝓘(ℝ,W).prod 𝓘(ℝ,E)) 𝓘(ℝ,E) ∞ a.uncurry) :
    SmoothActionFamily W E a := by
  intro k
  let e := chartAt W k
  have hk : k ∈ e.source := mem_chart_source W k
  obtain ⟨σ,hσ,hm,he⟩ := local_parameter (e.open_target.mem_nhds (e.map_source hk))
  have hs : ContMDiff 𝓘(ℝ,W) 𝓘(ℝ,W) ∞ (e.symm ∘ σ) := by
    intro t
    have hd : ContMDiffAt 𝓘(ℝ,W) 𝓘(ℝ,W) ∞ e.symm (σ t) :=
      contMDiffOn_chart_symm.contMDiffAt (e.open_target.mem_nhds (hm t))
    exact hd.comp t (hσ.contMDiff t)
  refine ⟨e,fun z y => a (e.symm (σ z)) y,e.continuousAt hk,
    ha.comp ((hs.comp contMDiff_fst).prodMk contMDiff_snd),?_⟩
  filter_upwards [(e.continuousAt hk).eventually he,e.open_source.eventually_mem hk]
    with t ht ht'
  rw [ht,id_eq,e.left_inv ht']

variable [CompactSpace J] [Group J] [IsTopologicalGroup J] [T2Space J]
    (ha : SmoothActionFamily W E a)
    (hm : ∀ k l, a (k*l) = a k ∘ a l)
    (w : Y → ℝ) (hw : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ w)
    {n : ℕ} (hc : ∀ k, ModelClass Ω (w ∘ a k) n)

omit [FiniteDimensional ℝ W] [ChartedSpace W J] in
include hΩ ha hw hc hm in
theorem averaged_class :
    ∃ v : Y → ℝ, ContMDiff R 𝓘(ℝ,ℝ) ∞ v ∧
      (∀ k y, v (a k y) = v y) ∧ ModelClass Ω v n := by
  let _ : MeasurableSpace J := borel J
  let _ : BorelSpace J := ⟨rfl⟩
  let μ := haarMeasure (⊤ : PositiveCompacts J)
  let _ : IsProbabilityMeasure μ :=
    ⟨by simpa only [μ,PositiveCompacts.coe_top] using
      (haarMeasure_self (K₀ := (⊤ : PositiveCompacts J)))⟩
  let _ : IsMulRightInvariant μ := by
    constructor
    intro k
    exact isHaarMeasure_eq_of_isProbabilityMeasure (μ.map (· * k)) μ
  let _ := complexAtlasSmooth E Y
  let _ := realAtlasOfComplex E Y
  let _ : FiniteDimensional ℝ E := Module.Finite.trans («R» := ℝ) ℂ E
  let v := fun y => ∫ k, w (a k y) ∂μ
  have h₀ (y : Y) : SmoothFamily W (chartAt E y).target
      (fun x k => w (a k ((chartAt E y).symm x))) := by
    have h := ha.translated_functions hw (p := (chartAt E y).symm)
      (U := (chartAt E y).target) contMDiffOn_chart_symm (contDiffOn_const (c := (0:ℝ)))
    simpa only [zero_add] using h
  refine ⟨v,?_,?_,?_⟩
  · intro y
    let c := chartAt E y
    have hy : y ∈ c.source := mem_chart_source E y
    have hs : ContDiffAt ℝ ∞ (v ∘ c.symm) (c y) :=
      ((h₀ y).integral_smooth c.open_target μ).contDiffAt (c.open_target.mem_nhds (c.map_source hy))
    have hd : ContMDiffAt R R ∞ c y := contMDiffOn_chart.contMDiffAt (c.open_source.mem_nhds hy)
    refine ((contMDiffAt_iff_contDiffAt.mpr hs).comp y hd).congr_of_eventuallyEq ?_
    filter_upwards [c.open_source.eventually_mem hy] with t ht
    simp only [Function.comp_apply,c.left_inv ht]
  · intro k y
    refine Eq.trans ?_ (integral_mul_right_eq_self (μ := μ) (fun l => w (a l y)) k)
    apply integral_congr_ae
    filter_upwards with l
    rw [hm]
    rfl
  · intro y b c
    let e := chartAt E y
    let m := fun x k => logDensity Ω y x + w (a k (e.symm x))
    have ht : SmoothFamily W e.target m :=
      ha.translated_functions hw (p := e.symm) contMDiffOn_chart_symm (density_smooth Ω hΩ y)
    have hy : e y ∈ e.target := e.map_source (mem_chart_source E y)
    have he : modelLog v y Ω =ᶠ[𝓝 (e y)] fun x => ∫ k, m x k ∂μ := by
      filter_upwards [e.open_target.eventually_mem hy] with x hx
      unfold m
      rw [integral_add (integrable_const _) ((h₀ y).integrable e.open_target μ hx)]
      simp only [integral_const,probReal_univ,one_smul,modelLog,v,logDensity,add_zero]
    rw [levi_congr he,ht.levi_mean e.open_target μ hy,
      ← integral_const_mul,← integral_const_mul]
    have h (k : J) : (n:ℝ) * (-(4 * Real.pi)⁻¹ *
        levi (fun x => m x k) (e y) ![b,c]) = val Ω y ![b,c] := by
      have hmk : (fun x => m x k) = modelLog (w ∘ a k) y Ω := by
        funext x
        simp only [m,modelLog,logDensity,add_zero,Function.comp_apply,e]
      rw [hmk]
      exact hc k y b c
    simp only [h,integral_const,probReal_univ,one_smul]

end NonlinearBKNMorphism.Polarized.Principal
