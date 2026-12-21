import NonlinearBKNMorphism.Geometry.Correspondence.DolbeaultClosed

/-!
# Closed scalar Dolbeault range without a connectedness hypothesis

Subtract the average on each connected component and use one global
scale for the integral norm. Since components are open, the subtracted
function is locally constant and leaves every differential unchanged.
A holomorphic limit of componentwise mean zero vanishes everywhere.
-/

noncomputable section
open NonlinearHodge.PaperGeometry
open NonlinearHodge.PaperGeometry.SuspendedMetric.Kahler
open Filter Set Metric MeasureTheory
open scoped Manifold ContDiff Topology Pointwise

namespace NonlinearBKNMorphism.ProjectiveMonodromy

section Normalization

variable {X : Type*} [TopologicalSpace X] [LocallyConnectedSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    [μ.IsOpenPosMeasure]

omit [CompactSpace X] [BorelSpace X] in
private theorem component_volume_ne (μ : Measure X) [IsFiniteMeasure μ]
    [μ.IsOpenPosMeasure] (x : X) : μ.real (connectedComponent x) ≠ 0 :=
  ENNReal.toReal_ne_zero.mpr
    ⟨(isOpen_connectedComponent.measure_pos μ ⟨x, mem_connectedComponent⟩).ne',
      measure_ne_top _ _⟩

theorem component_normalization (μ : Measure X) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
    {f : X → ℂ} (hf : Continuous f) :
    ∃ (t : ℝ) (c : X → ℂ), t ∈ Ioc (0 : ℝ) 1 ∧ IsLocallyConstant c ∧
      (∀ x : X, (∫ y in connectedComponent x, t • (f y - c y) ∂μ) = 0) ∧
      (∫ y, ‖t • (f y - c y)‖ ∂μ) = 1 - t := by
  let c (x : X) := (μ.real (connectedComponent x))⁻¹ • (∫ y in connectedComponent x, f y ∂μ)
  have he (x y : X) (hy : y ∈ connectedComponent x) : c y = c x := by
    unfold c
    rw [connectedComponent_eq hy]
  have hc : IsLocallyConstant c := by
    intro s
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    filter_upwards [isOpen_connectedComponent.mem_nhds (mem_connectedComponent (x := x))]
      with y hy
    exact show c y ∈ s from (he x y hy).symm ▸ (show c x ∈ s from hx)
  let A := ∫ y, ‖f y - c y‖ ∂μ
  have ha : 0 ≤ A := integral_nonneg fun y => norm_nonneg _
  let t := (1 + A)⁻¹
  have ht : 0 < t := inv_pos.mpr (by linarith)
  refine ⟨t, c, ⟨ht, inv_le_one_of_one_le₀ (by linarith)⟩, hc, fun x => ?_, ?_⟩
  · have hi : Integrable f μ :=
      hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hcx : (∫ y in connectedComponent x, c y ∂μ) =
        μ.real (connectedComponent x) • c x := by
      rw [← setIntegral_const]
      exact setIntegral_congr_fun isOpen_connectedComponent.measurableSet
        (fun y hy => he x y hy)
    have hj : Integrable c μ :=
      hc.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [integral_smul, integral_sub hi.integrableOn hj.integrableOn, hcx]
    unfold c
    rw [smul_inv_smul₀ (component_volume_ne μ x), sub_self, smul_zero]
  · simp_rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht]
    rw [integral_const_mul]
    change t * A = 1 - t
    dsimp [t]
    field_simp
    ring

/-- Local constancy of the limit suffices, even when the space is empty. -/
theorem component_nondegenerate {l : Filter ℕ} [l.NeBot]
    {t : ℕ → ℝ} {a : ℝ} (ht : Tendsto t l (𝓝 a))
    {g : ℕ → X → ℂ} {f : X → ℂ} (hg : ∀ n, Continuous (g n)) (hf : Continuous f)
    (hm : ∀ n x, (∫ y in connectedComponent x, g n y ∂μ) = 0)
    (hn : ∀ n, (∫ y, ‖g n y‖ ∂μ) = 1 - t n)
    (hd : Tendsto (fun n => ∫ y, ‖g n y - f y‖ ∂μ) l (𝓝 0))
    (hc : a = 0 → IsLocallyConstant f) : a ≠ 0 := by
  intro ha
  have h₁ (n) : Integrable (g n) μ :=
    (hg n).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h₂ : Integrable f μ :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hz (x : X) : f x = 0 := by
    let S := connectedComponent x
    have hb (n : ℕ) : ‖∫ y in S, f y ∂μ‖ ≤ ∫ y, ‖g n y - f y‖ ∂μ := by
      have h := norm_integral_le_integral_norm (μ := μ.restrict S) (fun y => g n y - f y)
      have h₀ : (∫ y in S, g n y ∂μ) = 0 := hm n x
      rw [integral_sub (h₁ n).integrableOn h₂.integrableOn, h₀, zero_sub, norm_neg] at h
      exact h.trans (setIntegral_le_integral (((h₁ n).sub h₂).norm)
        (Eventually.of_forall fun _ => norm_nonneg _))
    have h0 := norm_le_zero_iff.mp (ge_of_tendsto hd (Eventually.of_forall hb))
    have he : EqOn f (fun _ => f x) S := fun y hy =>
      (hc ha).apply_eq_of_isPreconnected isPreconnected_connectedComponent hy mem_connectedComponent
    rw [setIntegral_congr_fun isOpen_connectedComponent.measurableSet he,
      setIntegral_const] at h0
    exact (smul_eq_zero.mp h0).resolve_left (component_volume_ne μ x)
  simp_rw [hz, sub_zero, hn] at hd
  have heq := tendsto_nhds_unique (tendsto_const_nhds.sub ht) hd
  linarith

end Normalization

open Vanishing.Scalar Coupling.Global Bochner
universe u
attribute [local instance] covectorReal covectorTower covectorManifold
  covectorMeasurable covectorBorel covectorSpace covectorBorelSpace

variable {Y : ComplexManifold.{u}}
local notation "E" => Y.model
local notation "X" => Y.carrier
local notation "R" => 𝓘(ℝ,E)
local instance componentRealDim : FiniteDimensional ℝ Y.model :=
  FiniteDimensional.trans ℝ ℂ Y.model

variable {α : Y.carrier → Y.model →L[ℝ] ℂ}

theorem PotentialDisk.error_scale_local (d : PotentialDisk (Y := Y) α)
    {f c : X → ℂ} (hf : ContMDiff R 𝓘(ℝ,ℂ) ∞ f) (hc : IsLocallyConstant c)
    (t : ℝ) (ht : 0 ≤ t) :
    d.error (fun y => t • (f y - c y)) t = t * d.error f 1 := by
  unfold error
  rw [← integral_const_mul]
  apply setIntegral_congr_fun d.compact_large.measurableSet
  intro z hz
  let a := c (d.e.symm z)
  have he : (fun y => t • (f y - c y)) ∘ d.e.symm =ᶠ[𝓝 z]
      (fun w => t • ((f ∘ d.e.symm) w - a)) := by
    filter_upwards [(d.e.continuousAt_symm (d.in_target hz)).eventually
      (hc.eventually_eq (d.e.symm z))] with w hw
    simp only [Function.comp_apply, hw, a]
  have hd := (((d.smooth_pull hf z hz).differentiableAt (by simp)).hasFDerivAt.sub_const a
    ).const_smul t
  dsimp only
  rw [he.fderiv_eq]
  erw [hd.fderiv, ← barPartCLM_apply, map_smul, barPartCLM_apply, one_smul,
    ← smul_sub t (barPart _) (inParameter _ _ _), norm_smul, Real.norm_eq_abs, abs_of_nonneg ht]

open scoped Classical in
theorem solve_by_approximation_components [CompactSpace Y.carrier] {g : SuspendedMetric.Tensor Y}
    (h : SuspendedMetric.Kahler Y g)
    (u : Finset (PotentialDisk (Y := Y) α)) (hu : ∀ x : X, ∃ d ∈ u, x ∈ d.inside)
    (f : ℕ → X → ℂ) (hf : ∀ n, ContMDiff R 𝓘(ℝ,ℂ) ∞ (f n))
    (hz : ∀ d ∈ u, Tendsto (fun n => d.error (f n) 1) atTop (𝓝 0)) :
    ∃ b : X → ℂ, ContMDiff R 𝓘(ℝ,ℂ) ∞ b ∧ ∀ x, barPart (D E ℂ b x) = α x := by
  let _ := h.scalarVolume_locallyFinite
  let _ := h.scalarVolume_openPos
  let _ : LocallyConnectedSpace X := ChartedSpace.locallyConnectedSpace E X
  choose t c ht hc hm hn using fun n => component_normalization h.scalarVolume (hf n).continuous
  obtain ⟨l,a,hl,ha⟩ := limit_of_scales t ht
  let F (n : ℕ) (y : X) := t n • (f n y - c n y)
  have hF (n : ℕ) : ContMDiff R 𝓘(ℝ,ℂ) ∞ (F n) := by
    have h₁ : ContMDiff R 𝓘(ℝ,ℂ) ∞ (c n) := fun y =>
      (contMDiffAt_const (c := c n y)).congr_of_eventuallyEq ((hc n).eventually_eq y)
    exact (t n • ContinuousLinearMap.id ℝ ℂ).contDiff.contMDiff.comp ((hf n).sub h₁)
  have hb (n : ℕ) : (∫ y, ‖F n y‖ ∂h.scalarVolume) ≤ 1 :=
    (hn n).trans_le (sub_le_self _ (ht n).1.le)
  have he (d) (hd : d ∈ u) : Tendsto (fun n => d.error (F n) (t n)) (l : Filter ℕ) (𝓝 0) := by
    have heq := ha.mul ((hz d hd).mono_left hl)
    rw [mul_zero] at heq
    exact Tendsto.congr (fun n => (d.error_scale_local (hf n) (hc n) _ (ht n).1.le).symm) heq
  obtain ⟨b,hb',hd,hs⟩ := scalar_limit h u hu hF ht ha hb he
  have hne : a ≠ 0 := by
    apply component_nondegenerate ha (fun n => (hF n).continuous) hb' hm hn hd
    intro h0
    subst a
    have hh : MDifferentiable 𝓘(ℂ,E) 𝓘(ℂ,ℂ) b := fun y => (hs y).holomorphic
    exact hh.isLocallyConstant
  exact ⟨fun y => a⁻¹ • b y, fun y => ((hs y).rescale hne).1,
    fun y => ((hs y).rescale hne).2.trans (one_smul ℝ _)⟩

end NonlinearBKNMorphism.ProjectiveMonodromy
