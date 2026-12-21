import NonlinearBKNMorphism.Geometry.HarmonicMetric.ClassMetric
import NonlinearBKNMorphism.Cohomology.Sections.ChernDegree

/-!
# An exact real (1,1)-form of constant trace vanishes

The ddᶜ potential defines a Hermitian metric on the trivial holomorphic
line. Its constant nonzero section is parallel by the Chern energy
identity. This argument works also on disconnected manifolds.
-/

noncomputable section
namespace NonlinearBKNMorphism.Polarized.Potential

open Filter Set MeasureTheory Subfibrations Bochner Coupling.Global
open scoped Manifold Topology ContDiff
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 200000

variable {Y E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [TopologicalSpace Y] [ChartedSpace E Y]

private theorem regular_one (y : Y) : Bochner.Line.Regular (B := E) (fun _ : Y => 1) y := by
  refine ⟨contMDiffAt_const,?_⟩
  intro v
  have h (b : E) : D E ℂ (fun _ : Y => (1:ℂ)) y b = 0 :=
    DFunLike.congr_fun (mfderiv_const (I := 𝓘(ℝ,E)) (I' := 𝓘(ℝ,ℂ))
      (x := y) (c := (1:ℂ))) b
  rw [h,h,mul_zero]

private def trivialLine (Y E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [TopologicalSpace Y] [ChartedSpace E Y] : Bochner.Line.Atlas E Y where
  U _ := univ
  opened _ := isOpen_univ
  center _ := mem_univ _
  g _ _ _ := 1
  reg _ _ y _ _ := regular_one y
  diag _ _ _ := rfl
  cocycle _ _ _ _ _ _ _ := one_mul _
  h _ _ := 1
  pos _ _ _ := one_pos
  smooth _ _ _ := contMDiffAt_const
  metric _ _ _ _ _ := by simp

variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) 1 Y]

private theorem zero_of_log (L : Bochner.Line.Atlas E Y) (y : Y)
    (h : ∀ᶠ t in 𝓝 y, L.logWeight y t = L.logWeight y y) (a b : E) :
    val L.c₁ y ![a,b] = 0 := by
  let c := chartAt E y
  have hy : y ∈ c.source := mem_chart_source _ _
  have hh : L.logWeight y ∘ c.symm =ᶠ[𝓝 (c y)] fun _ => L.logWeight y y := by
    have ht : Tendsto c.symm (𝓝 (c y)) (𝓝 y) := by
      simpa only [c.left_inv hy] using (c.symm.continuousAt (c.map_source hy)).tendsto
    exact ht.eventually h
  change L.c₁ y ![a,b] = 0
  rw [L.c₁_eq_ddc (L.center y)]
  change -(4 * Real.pi)⁻¹ * levi (L.logWeight y ∘ c.symm) (c y) ![a,b] = 0
  rw [levi_congr hh,levi_apply contDiffAt_const]
  simp [fderiv_fun_const]

variable [SecondCountableTopology Y] [T2Space Y] [CompactSpace Y]
  (Ω : TwoForm E Y) (hΩ : Subfibrations.Hermitian (baseComplex E Y) Ω)
  (hc : ClosedTwo Ω) {α : TwoForm E Y}

def tr (α : TwoForm E Y) (y : Y) : ℝ :=
  contraction (unitaryFrame Ω hΩ y) (fun a b => val α y ![a,b])

local instance : IsManifold 𝓘(ℝ,E) ∞ Y := Graphs.realBaseSmooth E Y
local instance : FiniteDimensional ℝ E := Module.Finite.trans (R := ℝ) ℂ E

section Integral
variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Y] [BorelSpace Y]

local notation "μ" => wedgeVolume Ω hΩ
local instance : IsLocallyFiniteMeasure μ := by
  rw [wedgeVolume_eq_metric hΩ]
  exact (baseMetric Ω hΩ).locallyFinite _ _
local instance : (μ).IsOpenPosMeasure := by
  rw [wedgeVolume_eq_metric hΩ]
  exact (baseMetric Ω hΩ).openPos _ _

include hc in
private theorem integral_tr (hex : ExactTwo α) :
    (∫ y, tr Ω hΩ α y ∂μ) = 0 := by
  by_cases hn : 0 < Module.finrank ℂ E
  · have h := twoDegree_exact Ω hΩ hn
      (closedPowerOn_of_closed hΩ.1 hc (Module.finrank ℂ E - 1)) hex
    rw [twoDegree_eq_integral Ω hΩ hn, integral_div] at h
    rw [wedgeVolume_eq_metric]
    exact (div_eq_zero_iff.mp h).resolve_right (by positivity)
  have hz : IsEmpty (Fin (Module.finrank ℂ E)) :=
    Fin.isEmpty_iff.mpr (Nat.eq_zero_of_not_pos hn)
  simp [tr,contraction]

include hc in
private theorem parallel {L : Bochner.Line.Atlas E Y} (s : Bochner.Line.Section L)
    (hL : L.c₁ = α) (hex : ExactTwo α) (ht : ∀ p q, tr Ω hΩ α p = tr Ω hΩ α q) :
    s.Parallel := by
  have h0 (y : Y) : tr Ω hΩ α y = 0 := by
    have h := integral_tr Ω hΩ hc hex
    have hμ := (ENNReal.toReal_pos (isOpen_univ.measure_pos μ ⟨y,mem_univ _⟩).ne'
      (measure_ne_top _ _)).ne'
    rw [show tr Ω hΩ α = fun _ => tr Ω hΩ α y from funext (fun t => ht t y),
      integral_const,smul_eq_mul] at h
    exact (mul_eq_zero.mp h).resolve_left hμ
  have hβ := s.exact (α := α) (by rw [← hL]; exact L.curvature)
  have he : tr Ω hΩ (s.β α) = s.energy hΩ := by
    funext y
    unfold tr
    rw [s.energy_trace hΩ]
    have hv := h0 y
    unfold tr at hv
    rw [hv,mul_zero,sub_zero]
  have h := integral_tr Ω hΩ hc hβ
  have hcont : Continuous (tr Ω hΩ (s.β α)) := continuous_two_trace Ω hΩ hβ.smooth
  rw [he] at h hcont
  have heq := (integral_eq_zero_iff_of_nonneg (s.energy_nonneg hΩ)
    (hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).mp h
  exact s.parallel_of_zero hΩ (fun y => congrFun ((hcont.ae_eq_iff_eq μ continuous_zero).mp heq) y)

end Integral

include hc in
theorem exact_constant_trace (hex : ExactTwo α) (ht : TypeEleven (baseComplex E Y) α)
    (htr : ∀ p q, tr Ω hΩ α p = tr Ω hΩ α q) : α = 0 := by
  let _ : MeasurableSpace Y := borel Y
  let _ : BorelSpace Y := ⟨rfl⟩
  let _ : MeasurableSpace E := borel E
  let _ : BorelSpace E := ⟨rfl⟩
  obtain ⟨u,hu,hd⟩ := exact_two_ddc Ω hΩ hc hex ht
  let L := correct (trivialLine Y E) u hu
  have hL : L.c₁ = α := by
    funext y
    apply two_ext
    intro a b
    change val (correct (trivialLine Y E) u hu).c₁ y ![a,b] = val α y ![a,b]
    rw [correct_curvature,zero_of_log _ y (Eventually.of_forall fun _ => rfl),hd]
    ring
  let s : Bochner.Line.Section L := {
    f := fun _ _ => 1
    reg := fun _ y _ => regular_one y
    glue := fun _ _ _ _ _ => (one_mul _).symm }
  have hs := s.length_locallyConstant (parallel Ω hΩ hc s hL hex htr)
  rw [← hL]
  funext y
  apply two_ext
  intro a b
  apply zero_of_log L y _ a b
  filter_upwards [(IsLocallyConstant.iff_eventually_eq _).mp hs y] with t ht'
  have he (p : Y) : s.lengthSq p = L.h y p := by
    change L.h y p * ‖(1:ℂ)‖ ^ 2 = L.h y p
    simp
  exact congrArg Real.log ((he t).symm.trans (ht'.trans (he y)))

end NonlinearBKNMorphism.Polarized.Potential

