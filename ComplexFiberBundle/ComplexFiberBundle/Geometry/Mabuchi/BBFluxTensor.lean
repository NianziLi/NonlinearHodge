import ComplexFiberBundle.Geometry.Mabuchi.BBFlux
import ComplexFiberBundle.Geometry.Mabuchi.BBBound

noncomputable section
open Filter Set MeasureTheory
open scoped ContDiff Topology Manifold
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.Mabuchi
open ComplexFiberBundle.Geometry.KahlerFibrations.ComponentPrimitives
open ComplexFiberBundle.Geometry.KahlerFibrations.WeakPrimitive.Distributional
open ComplexFiberBundle.Geometry.KahlerFibrations.CscK
open Orbit IntegralTransport PotentialConnection GeodesicTrace VolumeComparison
open OrbitMinimum Delta
namespace ComplexFiberBundle.Geometry.Mabuchi.BB

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
    [MeasurableSpace Y] [BorelSpace Y] [IsManifold 𝓘(ℂ, Coord n) ∞ Y]
    [CompactSpace Y] [T2Space Y]
    {Ω : Forms n Y} {ρ : ℝ → Forms n Y} {U : ℝ → Y → ℝ}
    {h f g : ℝ → Y → ℝ} {χ : ℝ → ℝ} {η : Y → ℝ}

/-- Locality in the spatial variable includes all second derivatives in L. -/
theorem tensor_zero_off (hp : PotentialPath Ω ρ U)
    (hη : SmoothPotential (n := n) η) (hχ : TimeTest χ) (t : ℝ) (y : Y)
    (hy : y ∉ tsupport η) : L ρ U (tensorTest χ η) t y = 0 := by
  obtain ⟨c,_,hy'⟩ := smoothPatchCover (n := n) y
  obtain ⟨hx,he,_⟩ := readSpec c hy'
  let x := reader c y
  have heq : (η ∘ c.param) =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
    have h : c.param x ∉ tsupport η := by rwa [show c.param x = y from he]
    filter_upwards [(c.hol x hx).continuousAt.tendsto
      ((isClosed_tsupport η).isOpen_compl.mem_nhds h)] with z hz
    change η (c.param z) = 0
    exact image_eq_zero_of_notMem_tsupport (show c.param z ∉ tsupport η from hz)
  have hκ := (curv_congr heq).trans (curv_const 0 x)
  have hD : D ρ U (fun _ => η) t (c.param x) = 0 := by
    rw [D_chart hp.positive hp.smooth (Aubin.along_const hη) c t hx]
    have hd : fderiv ℝ (η ∘ c.param) (reader c y) = 0 := by
      change fderiv ℝ (η ∘ c.param) x = 0
      rw [heq.fderiv_eq]
      simp
    simp [locD,hd]
  have hl : lap (ρ t) η (c.param x) = 0 := by
    rw [lap_chart (hp.positive t) hη c hx,hκ,traceA_zero]
  have h := L_time_mul hp.smooth hp.positive hp.regular (Aubin.along_const hη)
    hχ.smooth t (c.param x)
  rw [L_fixed hp.smooth hp.positive hp.regular hp.equation hη t c x hx] at h
  have hz : η (c.param x) = 0 := heq.eq_of_nhds
  change c.param x = y at he
  rw [← he]
  change L ρ U (fun s z => χ s * η z) t (c.param x) = 0
  rw [h]
  simp [hz,hD,hκ,hl]

variable {ρj : ℕ → ℝ → Forms n Y} {V : ℕ → ℝ → Y → ℝ}

/-- One positive bound covers both the interior test and its boundary coefficients. -/
theorem test_weight_bound
    (hp : ∀ j, PotentialPath Ω (ρj j) (V j))
    (hη : SmoothPotential (n := n) η) (hχ : TimeTest χ) {K : ℝ}
    (hc : ∀ j t, t ∈ Icc (0:ℝ) 1 → ∀ y, 0 ≤ acceleration (ρj j) (V j) t y)
    (ha : ∀ j t, t ∈ Icc (0:ℝ) 1 → ∀ y, timePotential (timePotential (V j)) t y ≤ K)
    (hg : ∀ j t, t ∈ Icc (0:ℝ) 1 → ∀ (p : Patch n Y) x, x ∈ p.dom → ∀ w,
      ρj j t p x w (Complex.I • w) ≤ K * Ω p x w (Complex.I • w)) :
    ∃ M : ℝ, 0 < M ∧ ∀ j t, t ∈ Icc (0:ℝ) 1 → ∀ y,
      |L (ρj j) (V j) (tensorTest χ η) t y| * volumeRatio Ω (ρj j t) y ≤ M ∧
      |deriv χ t * η y| * volumeRatio Ω (ρj j t) y ≤ M := by
  obtain ⟨B,hB,hb⟩ := tensor_bound hp hη hχ hc ha hg
  have hχ' := (contDiff_infty_iff_deriv.mp hχ.smooth).2
  have hd : Continuous (fun z : ℝ × Y => deriv χ z.1 * η z.2) :=
    (hχ'.continuous.comp continuous_fst).mul (hη.1.comp continuous_snd)
  obtain ⟨D,hD⟩ := (isCompact_Icc.prod isCompact_univ).exists_bound_of_continuousOn
    (hd.continuousOn (s := (Icc (0:ℝ) 1) ×ˢ univ))
  let k := max K 0
  refine ⟨max B (D * k^n),hB.trans_le (le_max_left _ _),fun j t ht y =>
    ⟨(hb j t ht y).trans (le_max_left _ _),?_⟩⟩
  have hΩ := (hp j).base
  have hA := (hp j).positive t
  have hK : 0 ≤ k := le_max_right _ _
  have hr : volumeRatio Ω (ρj j t) y ≤ k^n := by
    obtain ⟨c,_,hy⟩ := smoothPatchCover (n := n) y
    obtain ⟨hx,he,_⟩ := readSpec c hy
    rw [← he]
    refine (WeakGeodesic.volume_cofactor_bound hΩ hA c hx hK (fun w =>
      (hg j t ht c _ hx w).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) ?_))).1
    by_cases hw : w = 0
    · simp [hw]
    · exact (((hΩ.1 c).2.2 _ hx).2.2.1 _ hw).le
  have hh : |deriv χ t * η y| ≤ D := by
    simpa only [Real.norm_eq_abs] using hD (t,y) ⟨ht,mem_univ y⟩
  exact (mul_le_mul_of_nonneg_left hr (abs_nonneg _)).trans
    ((mul_le_mul_of_nonneg_right hh (pow_nonneg hK n)).trans (le_max_right _ _))


end ComplexFiberBundle.Geometry.Mabuchi.BB
end
