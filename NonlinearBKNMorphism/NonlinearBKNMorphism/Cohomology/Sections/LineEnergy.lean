import NonlinearBKNMorphism.Cohomology.Sections.HarmonicTrace
import NonlinearBKNMorphism.Cohomology.Sections.LinePrimitive

/-!
# The line bundle case of Remark 3.13

The Hermitian line form i dz ∧ d z̄ has real value 2 on (1,i).
Thus the pointwise squared norm of the Chern differential contains
a factor of 2. The measure is defined by the top exterior power on S.
-/

noncomputable section
namespace NonlinearBKNMorphism.Bochner.Line

open Complex Filter Topology Set MeasureTheory Coupling.Global
open scoped Manifold ContDiff ComplexConjugate

variable {B S : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
    [IsScalarTower ℝ ℂ B] [TopologicalSpace S] [ChartedSpace B S]
    {L : Atlas B S} {α : Subfibrations.TwoForm B S}

namespace Section

variable (u : Section L)

theorem du_scalar {i s : S} (hi : s ∈ L.U i) (z : ℂ) (v : B) :
    u.du i s (z • v) = z * u.du i s v := by
  conv_lhs => rw [← re_add_im z]
  have he (a : ℝ) (w : B) : (a : ℂ) • w = a • w := IsScalarTower.algebraMap_smul ℂ a w
  rw [add_smul,mul_smul,he,he,map_add,map_smul,map_smul,
    u.du_complex _ _ hi,real_smul,real_smul,← mul_assoc,← add_mul,re_add_im]

variable [FiniteDimensional ℂ B] [IsManifold 𝓘(ℂ,B) 1 S]
    {Ω : Subfibrations.TwoForm B S}
    (hΩ : Subfibrations.Hermitian (baseComplex B S) Ω)

local notation "n" => (Module.finrank ℂ B)

def energy (s : S) : ℝ :=
  ∑ j, 2 * L.h s s * ‖u.du s s (unitaryFrame Ω hΩ s j)‖ ^ 2

theorem energy_nonneg (s : S) : 0 ≤ u.energy hΩ s := by
  apply Finset.sum_nonneg
  intro j _
  have hp := L.pos s s (L.center s)
  positivity

theorem parallel_of_zero (h : ∀ s, u.energy hΩ s = 0) : u.Parallel := by
  intro i s hi v
  have hp := L.pos s s (L.center s)
  let D : B →ₗ[ℂ] ℂ :=
    { toFun := u.du s s
      map_add' := map_add _
      map_smul' := fun z w => u.du_scalar (L.center s) z w }
  have hd : D = 0 := by
    apply (unitaryFrame Ω hΩ s).ext
    intro j
    have he := (Finset.sum_eq_zero_iff_of_nonneg
      (f := fun j => 2 * L.h s s * ‖u.du s s (unitaryFrame Ω hΩ s j)‖ ^ 2)
      (fun j _ => by positivity)).mp (h s) j (Finset.mem_univ _)
    simpa [hp.ne',D] using he
  rw [u.du_glue hi (L.center s),show u.du s s v = 0 from DFunLike.congr_fun hd v,mul_zero]

omit [FiniteDimensional ℂ B] [IsManifold 𝓘(ℂ,B) 1 S] in
theorem length_nonneg (s : S) : 0 ≤ u.lengthSq s :=
  mul_nonneg (L.pos s s (L.center s)).le (sq_nonneg _)

theorem energy_trace (s : S) :
    contraction (unitaryFrame Ω hΩ s) (fun a b => val (u.β α) s ![a,b]) =
      u.energy hΩ s - 2 * Real.pi * u.lengthSq s *
        contraction (unitaryFrame Ω hΩ s) (fun a b => val α s ![a,b]) := by
  unfold contraction energy
  rw [Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  dsimp only
  rw [u.β_eq α (L.center s),u.du_complex _ _ (L.center s)]
  simp [Complex.sq_norm,Complex.normSq_apply]

variable (hα : HarmonicTrace Ω hΩ α) (hc : ChernForm L α)

include hα hc in
theorem energy_continuous : Continuous (u.energy hΩ) := by
  have hh := continuous_two_trace Ω hΩ (u.exact hc).smooth
  have ha := continuous_two_trace Ω hΩ hα.regular
  have hh' := hh.add ((continuous_const.mul u.length_continuous).mul ha :
    Continuous (fun s => 2 * Real.pi * u.lengthSq s *
      contraction (unitaryFrame Ω hΩ s) (fun a b => val α s ![a,b])))
  simpa only [Pi.add_def,Pi.mul_def,u.energy_trace hΩ,sub_add_cancel] using hh'

variable [PreconnectedSpace S] [MeasurableSpace B] [BorelSpace B]
    [MeasurableSpace S] [BorelSpace S] [SecondCountableTopology S] [T2Space S] [CompactSpace S]

local notation "μ" => (wedgeVolume Ω hΩ)
local instance lineEnergyReal : IsManifold 𝓘(ℝ,B) ∞ S := Graphs.realBaseSmooth B S
local instance lineEnergyDim : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B
local instance : IsLocallyFiniteMeasure μ := by
  rw [wedgeVolume_eq_metric hΩ]
  exact (baseMetric Ω hΩ).locallyFinite _ _
local instance : (μ).IsOpenPosMeasure := by
  rw [wedgeVolume_eq_metric hΩ]
  exact (baseMetric Ω hΩ).openPos _ _

def normSq : ℝ := ∫ s, u.lengthSq s ∂μ

def derivativeSq : ℝ := ∫ s, u.energy hΩ s ∂μ

include hα hc in
theorem energy_formula (hn : 0 < n) :
    u.derivativeSq hΩ =
      2 * (n : ℝ) * Real.pi * u.normSq hΩ * twoDegree Ω hΩ α / (μ).real univ := by
  have hd : ClosedPowerOn Ω (Module.finrank ℂ B - 1) :=
    closedPowerOn_of_closed hΩ.1 hα.kahler (Module.finrank ℂ B - 1)
  have h := twoDegree_exact Ω hΩ hn hd (u.exact hc)
  rw [twoDegree_eq_integral Ω hΩ hn,← wedgeVolume_eq_metric hΩ] at h
  let k := 2 * Real.pi * ((n : ℝ) * twoDegree Ω hΩ α / (μ).real univ)
  have he (s : S) : contraction (unitaryFrame Ω hΩ s) (fun a b => val (u.β α) s ![a,b]) =
      u.energy hΩ s - k * u.lengthSq s := by
    rw [u.energy_trace hΩ,hα.degree_formula hn]
    unfold k
    ring
  have hi : Integrable (u.energy hΩ) μ := (u.energy_continuous hΩ hα hc).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have hj : Integrable u.lengthSq μ := u.length_continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  simp only [he] at h
  rw [integral_div,integral_sub hi (hj.const_mul k),integral_const_mul,div_eq_zero_iff,
    or_iff_left (show (n : ℝ) ≠ 0 by exact_mod_cast hn.ne'),sub_eq_zero] at h
  rw [derivativeSq,h]
  unfold k normSq
  ring

omit [PreconnectedSpace S] in
private theorem zero_from_integral (f : S → ℝ) (h : Continuous f) (hp : ∀ s, 0 ≤ f s)
    (hzero : (∫ s, f s ∂μ) = 0) : ∀ s, f s = 0 := by
  have he := (integral_eq_zero_iff_of_nonneg hp
    (h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).mp hzero
  exact fun s => congrFun ((h.ae_eq_iff_eq μ continuous_zero).mp he) s

include hα hc in
theorem negative_degree (hn : 0 < n) (hd : twoDegree Ω hΩ α < 0) : u.Vanishes := by
  intro i s hi
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hp : 0 ≤ u.normSq hΩ := integral_nonneg u.length_nonneg
  have he : 0 ≤ u.derivativeSq hΩ := integral_nonneg (u.energy_nonneg hΩ)
  have hz : u.normSq hΩ = 0 := by
    by_contra h
    have hu := hp.lt_of_ne (Ne.symm h)
    rw [u.energy_formula hΩ hα hc hn] at he
    have hv : 0 < (μ).real univ := ENNReal.toReal_pos
      (isOpen_univ.measure_pos μ ⟨s,mem_univ _⟩).ne' (measure_ne_top _ _)
    exact (not_lt_of_ge he) (div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) hd) hv)
  exact (u.length_zero hi).mp (zero_from_integral hΩ _ u.length_continuous u.length_nonneg hz s)

include hα hc in
theorem degree_zero (hn : 0 < n) (hd : twoDegree Ω hΩ α = 0) :
    u.Parallel ∧ (u.Vanishes ∨ u.NowhereZero) := by
  have hz : u.derivativeSq hΩ = 0 := by
    rw [u.energy_formula hΩ hα hc hn,hd]
    simp
  have hp := u.parallel_of_zero hΩ (zero_from_integral hΩ _ (u.energy_continuous hΩ hα hc)
    (u.energy_nonneg hΩ) hz)
  exact ⟨hp,u.dichotomy hp⟩

end Section
end NonlinearBKNMorphism.Bochner.Line
