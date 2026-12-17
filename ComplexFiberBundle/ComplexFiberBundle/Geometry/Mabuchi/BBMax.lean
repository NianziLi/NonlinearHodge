import ComplexFiberBundle.Geometry.Mabuchi.BBFlux

noncomputable section
open Filter Set MeasureTheory
open scoped Manifold Topology ContDiff
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.Mabuchi
open ComplexFiberBundle.Geometry.KahlerFibrations.CscK
open ComplexFiberBundle.Geometry.Mabuchi.OrbitMinimum
open IntegralTransport PotentialConnection Orbit Delta

namespace ComplexFiberBundle.Geometry.Mabuchi.BB

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
    [MeasurableSpace Y] [BorelSpace Y] [IsManifold 𝓘(ℂ, Coord n) ∞ Y]
    [CompactSpace Y] [T2Space Y]
    {Ω : Forms n Y} {ρ : ℝ → Forms n Y} {U h f q : ℝ → Y → ℝ} {η : Y → ℝ} {χ ψ : ℝ → ℝ}

omit [BorelSpace Y] [IsManifold 𝓘(ℂ, Coord n) ∞ Y] [CompactSpace Y] [T2Space Y] in
private theorem potential_comp (hη : SmoothPotential (n := n) η) (hψ : ContDiff ℝ ∞ ψ) :
    SmoothPotential (n := n) (fun y => ψ (η y)) :=
  ⟨hψ.continuous.comp hη.1,fun p => hψ.comp_contDiffOn (hη.2 p)⟩

omit [CompactSpace Y] [T2Space Y] in
private theorem lap_convex (hΩ : Kahler Ω) (hη : SmoothPotential (n := n) η)
    (hψ : ContDiff ℝ ∞ ψ) (h₂ : ∀ z, 0 ≤ deriv (deriv ψ) z) (y : Y) :
    deriv ψ (η y) * lap Ω η y ≤ lap Ω (fun z => ψ (η z)) y := by
  let p := selectedChart n y
  let x := reader p y
  have hx : x ∈ p.dom := (readSpec p (selected_mem _)).1
  have he : p.param x = y := (readSpec p (selected_mem _)).2.1
  obtain ⟨e,he',h⟩ := traceA_curv_comp hΩ p hx
    ((hη.2 p).contDiffAt (p.openDom.mem_nhds hx)) ψ hψ
  rw [← he,lap_chart hΩ hη p hx,lap_chart hΩ (potential_comp hη hψ) p hx]
  exact (le_add_of_nonneg_right (mul_nonneg (h₂ ((η ∘ p.param) x)) he')).trans_eq h.symm

/-- The operator on a convex composition dominates its first-order chain
rule wherever the material acceleration is nonnegative. -/
theorem L_convex (hp : PotentialPath Ω ρ U) (hf : SmoothAlong (n := n) univ f)
    (hψ : ContDiff ℝ ∞ ψ) (h₂ : ∀ z, 0 ≤ deriv (deriv ψ) z) (t : ℝ) (y : Y)
    (hc : 0 ≤ acceleration ρ U t y) :
    deriv ψ (f t y) * L ρ U f t y ≤ L ρ U (fun s z => ψ (f s z)) t y := by
  have hv := smoothTime hp.smooth (t := t) univ_mem
  have hs := smoothSlice hf (t := t) univ_mem
  have hgrad : gradientAction (ρ t) (D ρ U (timePotential U) t)
      (fun z => ψ (f t z)) y = deriv ψ (f t y) *
        gradientAction (ρ t) (D ρ U (timePotential U) t) (f t) y :=
    Spatial.read_comp (field (ρ t) (D ρ U (timePotential U) t)) hs hψ y
  have hd := mul_nonneg (h₂ (f t y)) (sq_nonneg (D ρ U f t y))
  have hz := mul_nonneg (h₂ (f t y)) (sq_nonneg (Z (ρ t) (timePotential U t) (f t) y))
  have hl := mul_le_mul_of_nonneg_left (lap_convex (hp.positive t) hs hψ h₂ y) hc
  unfold acceleration at hl
  unfold L
  rw [hgrad,DD_comp hp.positive hp.regular hp.smooth hf hψ,
    ZZ_comp (hp.positive t) hv hs hψ]
  linarith only [hd,hz,hl]

theorem L_const_mul (hp : PotentialPath Ω ρ U) (hf : SmoothAlong (n := n) univ f)
    (a t : ℝ) (y : Y) :
    L ρ U (fun s z => a * f s z) t y = a * L ρ U f t y := by
  simpa using L_time_mul hp.smooth hp.positive hp.regular hf
    (χ := fun _ => a) contDiff_const t y

theorem L_sub (hp : PotentialPath Ω ρ U) (hh : SmoothAlong (n := n) univ h)
    (hf : SmoothAlong (n := n) univ f) (t : ℝ) (y : Y) :
    L ρ U (fun s z => h s z - f s z) t y = L ρ U h t y - L ρ U f t y := by
  have hn : SmoothAlong (n := n) univ (fun s z => (-1:ℝ) * f s z) :=
    fun c => contDiffOn_const.mul (hf c)
  have he := L_add hp hh hn t y
  rw [L_const_mul hp hf] at he
  simpa only [neg_one_mul,sub_eq_add_neg] using he

private theorem cut_error (hψ : ContDiff ℝ ∞ ψ)
    (hl : ∀ z, z ≤ -2 → ψ z = 0) (hr : ∀ z, 2 ≤ z → ψ z = z) :
    ∃ C : ℝ, 0 < C ∧ ∀ z, |ψ z - max z 0| ≤ C := by
  have hs : Continuous (fun z => ψ z - max z 0) :=
    hψ.continuous.sub (continuous_id.max continuous_const)
  obtain ⟨A,hA⟩ := (show IsCompact (Icc (-2:ℝ) 2) from isCompact_Icc).exists_bound_of_continuousOn
    hs.continuousOn
  have ha : 0 < max A 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨_,ha,fun z => ?_⟩
  by_cases h₁ : z ≤ -2
  · rw [hl z h₁,max_eq_right (show z ≤ 0 by linarith),sub_zero,abs_zero]
    exact ha.le
  by_cases h₂ : 2 ≤ z
  · rw [hr z h₂,max_eq_left (show 0 ≤ z by linarith),sub_self,abs_zero]
    exact ha.le
  rw [← Real.norm_eq_abs]
  exact (hA z ⟨le_of_not_ge h₁,le_of_not_ge h₂⟩).trans (le_max_left _ _)

private theorem scale_error {C r : ℝ} (hr : 0 < r)
    (he : ∀ z, |ψ z - max z 0| ≤ C) (a b : ℝ) :
    |b + r * ψ (r⁻¹ * (a - b)) - max a b| ≤ r * C := by
  have h := mul_le_mul_of_nonneg_left (he (r⁻¹ * (a-b))) hr.le
  have hm0 (z : ℝ) : r * |z| = |r * z| := by rw [abs_mul,abs_of_pos hr]
  rw [hm0,mul_sub,mul_max_of_nonneg _ _ hr.le,mul_inv_cancel_left₀ hr.ne',mul_zero] at h
  have hm : max a b = b + max (a - b) 0 := by
    rcases le_total a b with hab | hab
    · rw [max_eq_right hab,max_eq_right (sub_nonpos.mpr hab),add_zero]
    · rw [max_eq_left hab,max_eq_left (sub_nonneg.mpr hab)]; ring
  rw [hm,add_sub_add_left_eq_sub]
  exact h

private theorem combine_lower {a b q r d : ℝ} (hr : 0 < r)
    (hd : 0 ≤ d ∧ d ≤ 1) (ha : q ≤ a) (hb : q ≤ b) :
    q ≤ b + r * (d * (r⁻¹ * (a-b))) := by
  have he : r * (d * (r⁻¹ * (a-b))) = d * (a-b) := by
    rw [mul_left_comm r d,mul_inv_cancel_left₀ hr.ne']
  rw [he]
  linarith only [mul_nonneg hd.1 (sub_nonneg.mpr ha),
    mul_nonneg (sub_nonneg.mpr hd.2) (sub_nonneg.mpr hb)]

/-- A smooth uniform approximation to a maximum preserves any common
pointwise lower bound for L on the region of nonnegative acceleration. -/
theorem smooth_max (hp : PotentialPath Ω ρ U)
    (hh : SmoothAlong (n := n) univ h) (hf : SmoothAlong (n := n) univ f)
    {S : Set Y} (hc : ∀ t ∈ Icc (0:ℝ) 1, ∀ y ∈ S, 0 ≤ acceleration ρ U t y)
    (h₁ : ∀ t ∈ Icc (0:ℝ) 1, ∀ y ∈ S, q t y ≤ L ρ U h t y)
    (h₂ : ∀ t ∈ Icc (0:ℝ) 1, ∀ y ∈ S, q t y ≤ L ρ U f t y)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ g : ℝ → Y → ℝ, SmoothAlong (n := n) univ g ∧
      (∀ t y, |g t y - max (h t y) (f t y)| ≤ ε) ∧
      ∀ t ∈ Icc (0:ℝ) 1, ∀ y ∈ S, q t y ≤ L ρ U g t y := by
  obtain ⟨ψ,hs,hl,hr,hd,hcv,-,-⟩ := smoothConvexCut
  obtain ⟨C,hC,herr⟩ := cut_error hs hl hr
  let r := ε / C
  have hr' : 0 < r := div_pos hε hC
  let a := fun t y => h t y - f t y
  let b := fun t y => r⁻¹ * a t y
  let u := fun t y => ψ (b t y)
  let v := fun t y => r * u t y
  have ha : SmoothAlong (n := n) univ a := fun p => (hh p).sub (hf p)
  have hb : SmoothAlong (n := n) univ b := fun p => contDiffOn_const.mul (ha p)
  have hu : SmoothAlong (n := n) univ u := fun p => hs.comp_contDiffOn (hb p)
  have hv : SmoothAlong (n := n) univ v := fun p => contDiffOn_const.mul (hu p)
  refine ⟨fun t y => f t y + v t y,fun p => (hf p).add (hv p),?_,?_⟩
  · intro t y
    exact (scale_error hr' herr (h t y) (f t y)).trans_eq (div_mul_cancel₀ ε hC.ne')
  · intro t ht y hy
    have hconv := L_convex hp hb hs hcv t y (hc t ht y hy)
    rw [L_add hp hf hv]
    unfold v
    rw [L_const_mul hp hu]
    have hba : L ρ U b t y = r⁻¹ * (L ρ U h t y - L ρ U f t y) := by
      unfold b
      rw [L_const_mul hp ha]
      exact congrArg (r⁻¹ * ·) (L_sub hp hh hf t y)
    rw [hba] at hconv
    exact (combine_lower hr' (hd (b t y)) (h₁ t ht y hy) (h₂ t ht y hy)).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hconv hr'.le))

end ComplexFiberBundle.Geometry.Mabuchi.BB
end
