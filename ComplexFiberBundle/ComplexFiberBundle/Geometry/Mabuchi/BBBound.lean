import ComplexFiberBundle.Geometry.Mabuchi.BBLevi
import ComplexFiberBundle.Geometry.Mabuchi.BBTestRegular
import ComplexFiberBundle.Geometry.Mabuchi.BBTimeMultiplier
import ComplexFiberBundle.Geometry.Mabuchi.SmallPotential
import ComplexFiberBundle.Geometry.Mabuchi.VolumeCofactor
import Batteries.Tactic.OpenPrivate

noncomputable section
open Filter Set MeasureTheory
open scoped Manifold Topology ContDiff
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.Mabuchi
open ComplexFiberBundle.Geometry.KahlerFibrations.CscK
open ComplexFiberBundle.Geometry.Mabuchi.OrbitMinimum
open IntegralTransport PotentialConnection Orbit Delta WeakGeodesic

namespace ComplexFiberBundle.Geometry.Mabuchi.BB

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
    [MeasurableSpace Y] [BorelSpace Y] [IsManifold 𝓘(ℂ, Coord n) ∞ Y]
    [CompactSpace Y] [T2Space Y]
    {Ω : Forms n Y} {ρ : ℝ → Forms n Y} {U : ℝ → Y → ℝ} {η : Y → ℝ} {χ : ℝ → ℝ}

open private metricSymmetric from ComplexFiberBundle.Geometry.Mabuchi.KahlerVolumeLieDerivative

private theorem abs_bound {X : Type} [TopologicalSpace X] {S : Set X} {f : X → ℝ}
    (hS : IsCompact S) (hf : Continuous f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ S, |f x| ≤ C := by
  obtain ⟨C,hC⟩ := hS.exists_bound_of_continuousOn hf.continuousOn
  exact ⟨|C|,abs_nonneg _,fun x hx => by
    rw [← Real.norm_eq_abs]
    exact (hC x hx).trans (le_abs_self C)⟩

omit [BorelSpace Y] [IsManifold 𝓘(ℂ, Coord n) ∞ Y] [CompactSpace Y] [T2Space Y] in
private theorem line_nonneg (hΩ : Kahler Ω) (p : Patch n Y)
    {x : Coord n} (hx : x ∈ p.dom) (w : Coord n) :
    0 ≤ Ω p x w (J n w) := by
  by_cases hw : w = 0
  · simp [hw]
  · exact (((hΩ.1 p).2.2 x hx).2.2.1 _ hw).le

omit [T2Space Y] in
/-- Bound the complex Hessian of a fixed test function on every line by
the reference form. -/
theorem test_curv_bound (hΩ : Kahler Ω) (hη : SmoothPotential (n := n) η) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ (p : Patch n Y) x, x ∈ p.dom → ∀ w,
      |curv (η ∘ p.param) x w (J n w)| ≤ H * Ω p x w (J n w) := by
  obtain ⟨r,hr,h⟩ := small_potential hΩ hη
  obtain ⟨A,hA,ha⟩ := h r (abs_of_pos hr).le
  obtain ⟨B,hB,hb⟩ := h (-r) (by rw [abs_neg,abs_of_pos hr])
  refine ⟨r⁻¹,(inv_pos.mpr hr).le,fun p x hx w => ?_⟩
  have hp := line_nonneg hA p hx w
  have hm := line_nonneg hB p hx w
  rw [ha p x hx,ddc_eq_curv] at hp
  rw [hb p x hx,ddc_eq_curv] at hm
  rw [← div_eq_inv_mul,le_div_iff₀ hr,← abs_of_pos hr,← abs_mul,abs_le]
  constructor <;> linarith only [hp,hm]

/-- Uniform control of spatial first derivatives, without a lower bound
on the varying metric. -/
theorem test_differential_bound (hΩ : Kahler Ω) (hη : SmoothPotential (n := n) η) :
    ∃ G : ℝ, 0 ≤ G ∧ ∀ (p : Patch n Y) x, x ∈ p.dom → ∀ w,
      |fderiv ℝ (η ∘ p.param) x w| ≤ G + Ω p x w (J n w) := by
  have hg : Continuous (gradientAction Ω η η) :=
    (smoothSlice (smooth_gradient (fun _ => hΩ) (Aubin.regular_const hΩ)
      (Aubin.along_const hη) (Aubin.along_const hη)) (t := 0) univ_mem).1
  obtain ⟨G,hG,hbound⟩ := abs_bound isCompact_univ hg
  refine ⟨G,hG,fun p x hx w => ?_⟩
  let X := field Ω η p x
  have hd (u : Coord n) : Ω p x X (J n u) = fderiv ℝ (η ∘ p.param) x u :=
    scalar_field_gradient hΩ η p x hx u
  have he : Ω p x w (J n X) = Ω p x X (J n w) :=
    metricSymmetric ((hΩ.1 p).2.2 x hx).1 ((hΩ.1 p).2.2 x hx).2.1 w X
  have hX := (le_abs_self _).trans (hbound (p.param x) (mem_univ _))
  rw [gradient_chart hΩ hη hη p hx] at hX
  change fderiv ℝ (η ∘ p.param) x X ≤ G at hX
  have hp := line_nonneg hΩ p hx (X + w)
  have hm := line_nonneg hΩ p hx (X - w)
  simp only [map_add,map_sub,add_apply,sub_apply,he,hd] at hp hm
  have h₀ := line_nonneg hΩ p hx w
  rw [abs_le]
  constructor <;> linarith only [hp,hm,hX,hG,h₀]

theorem speed_line (hp : PotentialPath Ω ρ U) (t : ℝ)
    (p : Patch n Y) (x : Coord n) (hx : x ∈ p.dom) :
    let w := movingW ρ U p t x
    timePotential (timePotential U) t (p.param x) =
      acceleration ρ U t (p.param x) + 2 * ρ t p x w (J n w) := by
  intro w
  have h : ρ t p x w (J n w) = (1/2:ℝ) *
      fderiv ℝ (timePotential U t ∘ p.param) x w := by
    change ρ t p x ((1/2:ℝ) • field (ρ t) (timePotential U t) p x) (J n w) = _
    rw [map_smul,smul_apply,smul_eq_mul,J_apply,scalar_field_gradient (hp.positive t) _ p x hx]
  rw [acceleration,D_chart hp.positive hp.smooth (smooth_time hp.smooth) p t hx,h]
  change timePotential (timePotential U) t (p.param x) =
    (timePotential (timePotential U) t (p.param x) -
      fderiv ℝ (timePotential U t ∘ p.param) x w) + _
  ring

private theorem estimate_tensor {a b d e g q c l r T A B C E G H K R S : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hE : 0 ≤ E) (hG : 0 ≤ G)
    (hH : 0 ≤ H) (hK : 0 ≤ K) (hr : 0 ≤ r)
    (ha : |a| ≤ A) (hb : |b| ≤ B) (hd : |d| ≤ C) (he : |e| ≤ E)
    (hg : |g| ≤ G + K * T) (hq : |q| ≤ H * (K * T))
    (hc : 0 ≤ c) (hk : c ≤ K) (hl : |l| ≤ H * T)
    (hR : r ≤ R) (hS : r * T ≤ S) :
    |d * e + 2 * b * g + a * (2 * q + c * l)| * r ≤
      (C * E + 2 * B * G) * R + (2 * B * K + 3 * A * H * K) * S := by
  have hL : |2 * q + c * l| ≤ 2 * (H * (K * T)) + K * (H * T) := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg hc,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    gcongr
  calc
    _ ≤ (C * E + 2 * B * (G + K * T) + A * (2 * (H * (K * T)) + K * (H * T))) * r := by
      refine mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans ?_) hr
      refine add_le_add ((abs_add_le _ _).trans ?_) ?_
      · simp only [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
        gcongr
      · rw [abs_mul]
        gcongr
    _ = (C * E + 2 * B * G) * r + (2 * B * K + 3 * A * H * K) * (r * T) := by ring
    _ ≤ _ := by gcongr

private theorem fixed_D_bound (hp : PotentialPath Ω ρ U)
    (hη : SmoothPotential (n := n) η) (t : ℝ)
    (p : Patch n Y) (x : Coord n) (hx : x ∈ p.dom) :
    |D ρ U (fun _ => η) t (p.param x)| = |fderiv ℝ (η ∘ p.param) x (movingW ρ U p t x)| := by
  rw [D_chart hp.positive hp.smooth (Aubin.along_const hη) p t hx]
  simp [locD]

private theorem tensor_in_chart (hp : PotentialPath Ω ρ U)
    (hη : SmoothPotential (n := n) η) (hχ : TimeTest χ) (t : ℝ)
    (p : Patch n Y) (x : Coord n) (hx : x ∈ p.dom) :
    let w := movingW ρ U p t x
    L ρ U (tensorTest χ η) t (p.param x) =
      deriv (deriv χ) t * η (p.param x) +
      2 * deriv χ t * D ρ U (fun _ => η) t (p.param x) +
      χ t * (2 * curv (η ∘ p.param) x w (J n w) +
        acceleration ρ U t (p.param x) * lap (ρ t) η (p.param x)) := by
  intro w
  have h := L_time_mul hp.smooth hp.positive hp.regular (Aubin.along_const hη)
    hχ.smooth t (p.param x)
  rw [L_fixed hp.smooth hp.positive hp.regular hp.equation hη t p x hx] at h
  exact h

variable {g : ℕ → ℝ → Forms n Y} {V : ℕ → ℝ → Y → ℝ}

/-- A tensor test has uniformly bounded volume-weighted image under L,
including for families without a common lower bound on the Kähler metrics. -/
theorem tensor_bound (hp : ∀ j, PotentialPath Ω (g j) (V j))
    (hη : SmoothPotential (n := n) η) (hχ : TimeTest χ) {K : ℝ}
    (hc : ∀ j t, t ∈ Icc (0:ℝ) 1 → ∀ y, 0 ≤ acceleration (g j) (V j) t y)
    (ha : ∀ j t, t ∈ Icc (0:ℝ) 1 → ∀ y, timePotential (timePotential (V j)) t y ≤ K)
    (hg : ∀ j t, t ∈ Icc (0:ℝ) 1 → ∀ (p : Patch n Y) x, x ∈ p.dom → ∀ w,
      g j t p x w (Complex.I • w) ≤ K * Ω p x w (Complex.I • w)) :
    ∃ M : ℝ, 0 < M ∧ ∀ j t, t ∈ Icc (0:ℝ) 1 → ∀ y,
      |L (g j) (V j) (tensorTest χ η) t y| * volumeRatio Ω (g j t) y ≤ M := by
  have hΩ := (hp 0).base
  have hχ' := (contDiff_infty_iff_deriv.mp hχ.smooth).2
  have hχ'' := (contDiff_infty_iff_deriv.mp hχ').2
  obtain ⟨A,hA,hA'⟩ := abs_bound (show IsCompact (Icc (0:ℝ) 1) from isCompact_Icc) hχ.smooth.continuous
  obtain ⟨B,hB,hB'⟩ := abs_bound (show IsCompact (Icc (0:ℝ) 1) from isCompact_Icc) hχ'.continuous
  obtain ⟨C,hC,hC'⟩ := abs_bound (show IsCompact (Icc (0:ℝ) 1) from isCompact_Icc) hχ''.continuous
  obtain ⟨E,hE,hE'⟩ := abs_bound isCompact_univ hη.1
  obtain ⟨G,hG,hG'⟩ := test_differential_bound hΩ hη
  obtain ⟨H,hH,hH'⟩ := test_curv_bound hΩ hη
  let k := max K 0
  have hk : 0 ≤ k := le_max_right _ _
  have hk' : K ≤ k := le_max_left _ _
  let m := (C * E + 2 * B * G) * k^n + (2 * B * k + 3 * A * H * k) * (k+1)^n
  refine ⟨max m 1,lt_of_lt_of_le zero_lt_one (le_max_right _ _),?_⟩
  intro j t ht y
  apply le_trans _ (le_max_left _ _)
  let p := selectedChart n y
  let x := reader p y
  have hx : x ∈ p.dom := (readSpec p (selected_mem _)).1
  have he : p.param x = y := (readSpec p (selected_mem _)).2.1
  let w := movingW (g j) (V j) p t x
  let T := traceA (g j t p x) (Ω p x)
  have hj := (hp j).positive t
  have hT : 0 ≤ T := traceA_nonneg hj hΩ p hx
  have hspeed : timePotential (timePotential (V j)) t (p.param x) =
      acceleration (g j) (V j) t (p.param x) + 2 * g j t p x w (J n w) :=
    speed_line (hp j) t p x hx
  have hacc := hc j t ht (p.param x)
  have htime := (ha j t ht (p.param x)).trans hk'
  have hw : g j t p x w (J n w) ≤ k := by linarith only [hspeed,hacc,htime,hk]
  have hck : acceleration (g j) (V j) t (p.param x) ≤ k := by
    linarith only [hspeed,htime,line_nonneg hj p hx w]
  have hw' : Ω p x w (J n w) ≤ k * T := by
    rw [mul_comm]
    exact (line_le_trace hj hΩ p hx w).trans (mul_le_mul_of_nonneg_left hw hT)
  have hgrad : |D (g j) (V j) (fun _ => η) t (p.param x)| ≤ G + k * T := by
    rw [fixed_D_bound (hp j) hη t p x hx]
    exact (hG' p x hx w).trans (add_le_add le_rfl hw')
  have hcurv := (hH' p x hx w).trans (mul_le_mul_of_nonneg_left hw' hH)
  have hlap : |lap (g j t) η (p.param x)| ≤ H * T := by
    rw [lap_chart hj hη p hx]
    exact abs_traceA_le hj hΩ p hx (fun v => by rw [curv_apply,sub_self,zero_div]) (hH' p x hx)
  obtain ⟨hR,hS⟩ := volume_cofactor_bound hΩ hj p hx hk (fun v =>
    (hg j t ht p x hx v).trans (mul_le_mul_of_nonneg_right hk' (line_nonneg hΩ p hx v)))
  rw [Delta.trace_chart hj hΩ p hx] at hS
  have hr := ((volumeRatio_volumeOf hΩ hj).2.1 (p.param x)).le
  rw [← he,tensor_in_chart (hp j) hη hχ t p x hx]
  exact estimate_tensor hA hB hC hE hG hH hk hr
    (hA' t ht) (hB' t ht) (hC' t ht) (hE' _ (mem_univ _)) hgrad hcurv hacc hck hlap hR hS

end ComplexFiberBundle.Geometry.Mabuchi.BB
end
