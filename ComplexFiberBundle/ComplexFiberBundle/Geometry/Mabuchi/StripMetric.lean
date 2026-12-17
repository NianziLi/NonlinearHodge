import ComplexFiberBundle.Geometry.Mabuchi.WeakEnvelope
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
namespace ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y] {Ω : Forms n Y}

/-- The product metric on real time and a holomorphic chart of the fiber. -/
def stripMetric (Ω : Forms n Y) (c : Patch n Y) (z : Coord n) (τ : ℝ) (h : Coord n) : ℝ :=
  τ ^ 2 + Ω c z h (Complex.I • h)

theorem stripMetric_pos (hΩ : Kahler Ω) (c : Patch n Y) {z : Coord n} (hz : z ∈ c.dom)
    {τ : ℝ} {h : Coord n} (hne : (τ,h) ≠ 0) : 0 < stripMetric Ω c z τ h := by
  unfold stripMetric
  by_cases hh : h = 0
  · have ht : τ ≠ 0 := by
      intro ht
      exact hne (Prod.ext ht hh)
    rw [hh,map_zero,zero_apply,add_zero]
    exact sq_pos_of_ne_zero ht
  · exact add_pos_of_nonneg_of_pos (sq_nonneg τ) (((hΩ.1 c).2.2 z hz).2.2.1 h hh)

theorem stripMetric_real_smul (Ω : Forms n Y) (c : Patch n Y) (z : Coord n)
    (r τ : ℝ) (h : Coord n) :
    stripMetric Ω c z (r * τ) (r • h) = r ^ 2 * stripMetric Ω c z τ h := by
  rw [stripMetric,stripMetric,smul_comm Complex.I r]
  simp only [map_smul,smul_apply,smul_eq_mul]
  ring

theorem stripMetric_complex_smul (hΩ : Kahler Ω) (c : Patch n Y) {z : Coord n}
    (hz : z ∈ c.dom) (a : ℂ) (h : Coord n) :
    stripMetric Ω c z 0 (a • h) = ‖a‖ ^ 2 * stripMetric Ω c z 0 h := by
  have hB := (hΩ.1 c).2.2 z hz
  have hi : Ω c z (Complex.I • h) h = -(Ω c z h (Complex.I • h)) := by
    have e := hB.1 (h + Complex.I • h)
    simp only [map_add,add_apply,hB.1,zero_add,add_zero] at e
    linarith only [e]
  have hlin : a • h = a.re • h + a.im • (Complex.I • h) := by
    calc
      _ = ((a.re : ℂ) + a.im * Complex.I) • h := by rw [Complex.re_add_im]
      _ = _ := by rw [add_smul,mul_smul,Complex.coe_smul,Complex.coe_smul]
  rw [hlin,← Complex.normSq_eq_norm_sq,Complex.normSq_apply,stripMetric,stripMetric,smul_add,
    smul_comm Complex.I a.re,smul_comm Complex.I a.im,smul_smul,Complex.I_mul_I,neg_one_smul]
  simp only [map_add,add_apply,map_smul,smul_apply,smul_eq_mul,map_neg,hB.1,hi]
  ring

theorem stripMetric_joint (hΩ : Kahler Ω) (c : Patch n Y) {z : Coord n} (hz : z ∈ c.dom)
    (τ : ℝ) (h : Coord n) :
    ContDiffAt ℝ ∞ (fun q : (ℝ × Coord n) × Coord n =>
      stripMetric Ω c q.2 q.1.1 q.1.2) ((τ,h),z) := by
  have hA := ((hΩ.1 c).1.contDiffAt (c.openDom.mem_nhds hz)).comp
    ((τ,h),z) contDiffAt_snd
  exact (contDiffAt_fst.fst.pow 2).add ((hA.clm_apply contDiffAt_fst.snd).clm_apply
    (contDiffAt_fst.snd.const_smul Complex.I))

theorem stripMetric_smooth (hΩ : Kahler Ω) (c : Patch n Y) {z : Coord n} (hz : z ∈ c.dom)
    (τ : ℝ) (h : Coord n) :
    ContDiffAt ℝ ∞ (fun w => stripMetric Ω c w τ h) z :=
  (stripMetric_joint hΩ c hz τ h).comp z (f := fun w => ((τ,h),w))
    (contDiffAt_const.prodMk contDiffAt_id)

theorem stripMetric_log_smooth (hΩ : Kahler Ω) (c : Patch n Y) {z : Coord n}
    (hz : z ∈ c.dom) {τ : ℝ} {h : Coord n} (hne : (τ,h) ≠ 0) :
    ContDiffAt ℝ ∞ (fun w => Real.log (stripMetric Ω c w τ h)) z :=
  (stripMetric_smooth hΩ c hz τ h).log (stripMetric_pos hΩ c hz hne).ne'

private theorem joint_jet {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u : E → Coord n → F} {p : E × Coord n}
    (hu : ContDiffAt ℝ ∞ (Function.uncurry u) p) :
    ContDiffAt ℝ ∞ (fun q : E × Coord n => fderiv ℝ (u q.1) q.2) p := by
  refine ContDiffAt.fderiv (n := ∞) (f := fun q : E × Coord n => u q.1)
    (g := Prod.snd) ?_ contDiffAt_snd (by simp)
  exact hu.comp (p,p.2) (f := fun q : (E × Coord n) × Coord n => (q.1.1,q.2))
    (contDiffAt_fst.fst.prodMk contDiffAt_snd)

theorem stripMetric_log_scale (hΩ : Kahler Ω) (c : Patch n Y) {z : Coord n}
    (hz : z ∈ c.dom) {τ : ℝ} {h : Coord n} (hne : (τ,h) ≠ 0)
    {r : ℝ} (hr : r ≠ 0) :
    let L := fun (s : ℝ) (u w : Coord n) => Real.log (stripMetric Ω c w s u)
    fderiv ℝ (L (r * τ) (r • h)) z = fderiv ℝ (L τ h) z ∧
    fderiv ℝ (fderiv ℝ (L (r * τ) (r • h))) z = fderiv ℝ (fderiv ℝ (L τ h)) z := by
  intro L
  have he : L (r * τ) (r • h) =ᶠ[𝓝 z] fun w => Real.log (r ^ 2) + L τ h w := by
    filter_upwards [c.openDom.mem_nhds hz] with w hw
    unfold L
    rw [stripMetric_real_smul,Real.log_mul (pow_ne_zero _ hr) (stripMetric_pos hΩ c hw hne).ne']
  have hD : fderiv ℝ (L (r * τ) (r • h)) =ᶠ[𝓝 z] fderiv ℝ (L τ h) := by
    filter_upwards [he.eventually_nhds] with w hw
    have hw' : L (r * τ) (r • h) =ᶠ[𝓝 w] fun y => Real.log (r ^ 2) + L τ h y := hw
    rw [hw'.fderiv_eq,fderiv_const_add]
  exact ⟨hD.eq_of_nhds,hD.fderiv_eq⟩

private theorem stripMetric_sphere (hΩ : Kahler Ω) (c : Patch n Y) {K : Set (Coord n)}
    (hk : IsCompact K) (hs : K ⊆ c.dom) :
    ∃ C : ℝ, 1 < C ∧ ∀ z ∈ K, ∀ (τ : ℝ) (h : Coord n), ‖(τ,h)‖ = 1 →
      C⁻¹ * (τ^2 + ‖h‖^2) ≤ stripMetric Ω c z τ h ∧
      stripMetric Ω c z τ h ≤ C * (τ^2 + ‖h‖^2) ∧
      ‖fderiv ℝ (fun w => Real.log (stripMetric Ω c w τ h)) z‖ ≤ C ∧
      ‖fderiv ℝ (fderiv ℝ (fun w => Real.log (stripMetric Ω c w τ h))) z‖ ≤ C := by
  let M := fun p : (ℝ × Coord n) × Coord n => stripMetric Ω c p.2 p.1.1 p.1.2
  let Q := fun p : (ℝ × Coord n) × Coord n => p.1.1^2 + ‖p.1.2‖^2
  let L := fun (v : ℝ × Coord n) (z : Coord n) => Real.log (stripMetric Ω c z v.1 v.2)
  let D := fun (v : ℝ × Coord n) => fderiv ℝ (L v)
  let B := fun p : (ℝ × Coord n) × Coord n =>
    max (Q p / M p) (max (M p / Q p) (max ‖D p.1 p.2‖ ‖fderiv ℝ (D p.1) p.2‖))
  have hp (p : (ℝ × Coord n) × Coord n)
      (hp : p ∈ Metric.sphere 0 1 ×ˢ K) : 0 < Q p ∧ 0 < M p := by
    have hn : (p.1.1,p.1.2) ≠ 0 := by
      change p.1 ≠ 0
      intro he
      have h := hp.1
      rw [Metric.mem_sphere,he,dist_self] at h
      exact zero_ne_one h
    refine ⟨?_,stripMetric_pos hΩ c (hs hp.2) hn⟩
    unfold Q
    by_cases hh : p.1.2 = 0
    · exact add_pos_of_pos_of_nonneg
        (sq_pos_of_ne_zero fun ht => hn (Prod.ext ht hh)) (sq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hh))
  have hB : ContinuousOn B (Metric.sphere 0 1 ×ˢ K) := by
    intro p h
    obtain ⟨hq,hm⟩ := hp p h
    have hM : ContDiffAt ℝ ∞ M p := stripMetric_joint hΩ c (hs h.2) p.1.1 p.1.2
    have hQ : ContinuousAt Q p := ((continuous_fst.fst.pow 2).add
      (continuous_fst.snd.norm.pow 2)).continuousAt
    have hl : ContDiffAt ℝ ∞ (Function.uncurry L) p := hM.log hm.ne'
    have hd : ContDiffAt ℝ ∞ (Function.uncurry D) p := joint_jet (u := L) hl
    have hd' := joint_jet (u := D) hd
    have he : ContinuousAt B p := ((hQ.div hM.continuousAt hm.ne').max
      ((hM.continuousAt.div hQ hq.ne').max
        (hd.continuousAt.norm.max hd'.continuousAt.norm)))
    exact he.continuousWithinAt
  obtain ⟨b,hb⟩ := ((isCompact_sphere (0 : ℝ × Coord n) 1).prod hk).bddAbove_image hB
  let C := max b 2
  have hC : 1 < C := lt_of_lt_of_le (by norm_num : (1:ℝ) < 2) (le_max_right _ _)
  refine ⟨C,hC,?_⟩
  intro z hz τ h hn
  let p := ((τ,h),z)
  have hp' : p ∈ Metric.sphere 0 1 ×ˢ K := ⟨by rw [Metric.mem_sphere,dist_zero_right];exact hn,hz⟩
  obtain ⟨hq,hm⟩ := hp p hp'
  have he : B p ≤ C := (hb (mem_image_of_mem B hp')).trans (le_max_left _ _)
  simp only [B,max_le_iff] at he
  exact ⟨(inv_mul_le_iff₀ (zero_lt_one.trans hC)).mpr ((div_le_iff₀ hm).mp he.1),
    (div_le_iff₀ hq).mp he.2.1,he.2.2⟩

/-- A single constant controls the product metric and the first two
spatial derivatives of its logarithm for all nonzero directions. -/
theorem stripMetric_bounds (hΩ : Kahler Ω) (c : Patch n Y) {K : Set (Coord n)}
    (hk : IsCompact K) (hs : K ⊆ c.dom) :
    ∃ C : ℝ, 1 < C ∧ ∀ z ∈ K, ∀ (τ : ℝ) (h : Coord n),
      C⁻¹ * (τ^2 + ‖h‖^2) ≤ stripMetric Ω c z τ h ∧
      stripMetric Ω c z τ h ≤ C * (τ^2 + ‖h‖^2) ∧
      ((τ,h) ≠ 0 →
        ‖fderiv ℝ (fun w => Real.log (stripMetric Ω c w τ h)) z‖ ≤ C ∧
        ‖fderiv ℝ (fderiv ℝ (fun w => Real.log (stripMetric Ω c w τ h))) z‖ ≤ C) := by
  obtain ⟨C,hC,hB⟩ := stripMetric_sphere hΩ c hk hs
  refine ⟨C,hC,?_⟩
  intro z hz τ h
  by_cases hn : (τ,h) = 0
  · have ht : τ = 0 := congrArg Prod.fst hn
    have hh : h = 0 := congrArg Prod.snd hn
    simp [ht,hh,stripMetric]
  let r := ‖(τ,h)‖⁻¹
  have hp : 0 < r := inv_pos.mpr (norm_pos_iff.mpr hn)
  have he : ‖(r * τ,r • h)‖ = 1 := by
    change ‖r • (τ,h)‖ = 1
    rw [norm_smul,Real.norm_of_nonneg hp.le]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hn)
  obtain ⟨hl,hu,h₁,h₂⟩ := hB z hz (r * τ) (r • h) he
  have hq : (r * τ)^2 + ‖r • h‖^2 = r^2 * (τ^2 + ‖h‖^2) := by
    rw [norm_smul,Real.norm_of_nonneg hp.le,mul_pow,mul_pow,mul_add]
  rw [hq,stripMetric_real_smul,mul_left_comm C⁻¹] at hl
  rw [hq,stripMetric_real_smul,mul_left_comm C] at hu
  refine ⟨le_of_mul_le_mul_left hl (sq_pos_of_pos hp),
    le_of_mul_le_mul_left hu (sq_pos_of_pos hp),fun _ => ?_⟩
  obtain ⟨e₁,e₂⟩ := stripMetric_log_scale hΩ c (hs hz) hn hp.ne'
  exact ⟨(congrArg norm e₁).symm.trans_le h₁,(congrArg norm e₂).symm.trans_le h₂⟩

end ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic
end
