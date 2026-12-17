import ComplexFiberBundle.Geometry.Mabuchi.StripTranslationBarrier
import ComplexFiberBundle.Geometry.Mabuchi.StripMixedMaximum

noncomputable section
open Filter Set Metric
open scoped Manifold ContDiff Topology
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
namespace ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic.StripShift

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y] {Ω A : Forms n Y} {u v : Y → ℝ} {a : ℝ → Y → ℝ}
  {c : Patch n Y} {z h x : Coord n} {r K L M : ℝ}

def spatial (Ω : Forms n Y) (u v : Y → ℝ) (c : Patch n Y) (x : Coord n) (r L : ℝ) : Prop :=
  ∀ t ∈ Icc (0:ℝ) 1, ∀ z ∈ closedBall x (4*r), ∀ w ∈ closedBall x (4*r),
    |envelope Ω u v t (c.param z) - envelope Ω u v t (c.param w)| ≤ L * ‖z - w‖

def lower (Ω : Forms n Y) (u v : Y → ℝ) (c : Patch n Y) : Prop :=
  ∀ p ∈ Ioo (0:ℝ) 1 ×ˢ c.dom, ∀ F : ℝ × Coord n → ℝ,
    (∀ᶠ q in 𝓝 p, ContDiffAt ℝ ∞ F q) →
    IsLocalMax (F - localPath c (envelope Ω u v)) p → ¬ StrictMixed Ω c F p

variable [CompactSpace Y]

theorem endpoint_gap (hu : Endpoint Ω u) (hv : Endpoint Ω v)
    (hb : ∀ y, |u y - v y| ≤ M) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (y : Y) :
    |envelope Ω u v t y - u y| ≤ M * t := by
  have h₁ := (left_barrier hu hb).le_envelope ht y
  have h₂ := envelope_le_chord hu hv ht y
  unfold chord at h₂
  exact abs_le.mpr ⟨by linarith, by linarith [mul_le_mul_of_nonneg_left (abs_le.mp (hb y)).1 ht.1]⟩

theorem shift_gap (hu : Endpoint Ω u) (hv : Endpoint Ω v)
    (hb : ∀ y, |u y - v y| ≤ M) (hL : spatial Ω u v c x r L)
    (hK : 0 ≤ K) (hz : z ∈ closedBall x (4*r)) (hz' : z+h ∈ closedBall x (4*r))
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    (1 - K * ‖h‖) * (envelope Ω u v t (c.param (z+h)) - u (c.param (z+h))) ≤
      envelope Ω u v t (c.param z) - u (c.param z) + 2*L*‖h‖ + K*‖h‖*(M*t) := by
  have h₁ := hL t ht _ hz' _ hz
  have h₂ := hL 0 (left_mem_Icc.mpr zero_le_one) _ hz' _ hz
  rw [add_sub_cancel_left] at h₁
  rw [add_sub_cancel_left,envelope_start hu hv,envelope_start hu hv] at h₂
  have h₃ := (abs_le.mp (endpoint_gap hu hv hb ht (c.param (z+h)))).1
  linarith only [(abs_le.mp h₁).2,(abs_le.mp h₂).1,
    mul_le_mul_of_nonneg_left h₃ (mul_nonneg hK (norm_nonneg h))]

theorem domain_pair (hz : z ∈ closedBall x (3*r)) (hh : ‖h‖ ≤ r/2)
    {y : Coord n} (hy : y ∈ closedBall z (r/2)) :
    y ∈ closedBall x (4*r) ∧ y+h ∈ closedBall x (4*r) := by
  have hd : dist (y+h) y = ‖h‖ := by simp [dist_eq_norm]
  rw [mem_closedBall] at hz hy
  rw [mem_closedBall,mem_closedBall]
  constructor <;> linarith [dist_triangle y z x,dist_triangle (y+h) y x,norm_nonneg h]

theorem shifted_compare (hu : Endpoint Ω u) (hv : Endpoint Ω v)
    (htest : lower Ω u v c)
    (hb : ∀ y, |u y - v y| ≤ M) (hL : spatial Ω u v c x r L)
    (hL₀ : 0 ≤ L) (hc : closedBall x (4*r) ⊆ c.dom)
    (he : ∀ (c : Patch n Y) z, z ∈ c.dom → ∀ a b, A c z a b = Ω c z a b + ddc u c z a b)
    {m D N : ℝ}
    (hpos : ∀ y ∈ closedBall x (4*r), ∀ w, m * ‖w‖^2 ≤ A c y w (Complex.I • w))
    (hdif : ∀ y ∈ closedBall x (4*r), ∀ y' ∈ closedBall x (4*r), ∀ w,
      A c y' w (Complex.I • w) - A c y w (Complex.I • w) ≤ D * ‖y' - y‖ * ‖w‖^2)
    {β : Coord n → ℝ} (hβ : ContDiff ℝ ∞ β) (hβ₀ : ∀ y, 0 ≤ β y)
    (hβ₁ : ∀ y, r/2 ≤ ‖y‖ → 2*L ≤ β y) (hβ₂ : ∀ y w, d2 β y w ≤ N * ‖w‖^2)
    (hK : 0 ≤ K) (hKm : K*m = D+N+1) (ha : Subgeodesic Ω u v a)
    (hz : z ∈ closedBall x (3*r)) (hh : ‖h‖ ≤ r/2) (hd : 0 < ‖h‖) (hs : 0 ≤ 1-K*‖h‖)
    (p : ℝ × Coord n) (hp : p ∈ Icc (0:ℝ) 1 ×ˢ closedBall z (r/2)) :
    shifted (u ∘ c.param) (localPath c a) h z β K (2*L+K*M+1) p ≤
      localPath c (envelope Ω u v) p := by
  let F := shifted (u ∘ c.param) (localPath c a) h z β K (2*L+K*M+1)
  have hdom (q : ℝ × Coord n) (hq : q ∈ Ioo (0:ℝ) 1 ×ˢ closedBall z (r/2)) :
      q ∈ Ioo (0:ℝ) 1 ×ˢ c.dom ∧ q + (0,h) ∈ Ioo (0:ℝ) 1 ×ˢ c.dom := by
    obtain ⟨h₁,h₂⟩ := domain_pair hz hh hq.2
    exact ⟨⟨hq.1,hc h₁⟩,⟨by simpa using hq.1,hc h₂⟩⟩
  have hf (q : ℝ × Coord n) (hq : q ∈ Ioo (0:ℝ) 1 ×ˢ closedBall z (r/2)) :
      ContDiffAt ℝ ∞ F q := by
    obtain ⟨h₁,h₂⟩ := hdom q hq
    exact smooth_shift hβ ((hu.smooth.2 c).contDiffAt (c.openDom.mem_nhds h₁.2))
      ((hu.smooth.2 c).contDiffAt (c.openDom.mem_nhds h₂.2))
      ((ha.smooth c).contDiffAt ((isOpen_Ioo.prod c.openDom).mem_nhds h₂)) _ _ _
  refine compare_strip hu hv (fun _ hy => hc (domain_pair hz hh hy).1) hf ?_ ?_ ?_ p hp
  · intro q hq
    obtain ⟨h₁,h₂⟩ := domain_pair hz hh hq.2
    have ht := hq.1
    have hg := shift_gap hu hv hb hL hK h₁ h₂ (right_mem_Icc.mpr zero_le_one)
    rw [envelope_finish hu hv,envelope_finish hu hv] at hg
    have ht' := ha.le_chord ht (c.param (q.2 + h))
    unfold chord at ht' ⊢
    simp only [F,shifted,Function.comp_apply,localPath,Prod.fst_add,Prod.snd_add,add_zero]
    linarith only [mul_le_mul_of_nonneg_left ht' hs,
      mul_le_mul_of_nonneg_left hg ht.1,mul_nonneg hd.le (hβ₀ (q.2 + -z)),
      mul_nonneg hd.le (mul_nonneg ht.1 (sub_nonneg.mpr ht.2))]
  · intro q hq
    obtain ⟨h₁,h₂⟩ := domain_pair hz hh (sphere_subset_closedBall hq.2)
    have ht := Ioo_subset_Icc_self hq.1
    have hg := shift_gap hu hv hb hL hK h₁ h₂ ht
    have ht' := ha.le_envelope ht (c.param (q.2 + h))
    have hb' := hβ₁ (q.2 + -z) (by rw [← sub_eq_add_neg,← dist_eq_norm]; exact (mem_sphere.mp hq.2).ge)
    simp only [F,shifted,Function.comp_apply,localPath,Prod.fst_add,Prod.snd_add,add_zero]
    linarith only [mul_le_mul_of_nonneg_left ht' hs,hg,mul_le_mul_of_nonneg_left hb' hd.le,
      mul_nonneg hd.le (mul_nonneg ht.1 (sub_nonneg.mpr ht.2)),
      mul_nonneg (mul_nonneg hd.le ht.1) (show 0 ≤ 2*L by positivity)]
  intro q hq hmax
  have hd' : q ∈ Ioo (0:ℝ) 1 ×ˢ closedBall z (r/2) := ⟨hq.1, ball_subset_closedBall hq.2⟩
  obtain ⟨h₁,h₂⟩ := hdom q hd'
  have hne : ∀ᶠ y in 𝓝 q, ContDiffAt ℝ ∞ F y := by
    filter_upwards [(isOpen_Ioo.prod isOpen_ball).mem_nhds hq] with y hy
    exact hf y ⟨hy.1,ball_subset_closedBall hy.2⟩
  apply htest q h₁ F hne hmax
  obtain ⟨hi,hj⟩ := domain_pair hz hh hd'.2
  have hdif' := hdif _ hi _ hj
  rw [add_sub_cancel_left] at hdif'
  exact strict_shift hu he ha hβ hβ₂ hd hK hKm hs h₁ h₂.2 (hpos _ hj) hdif' z _

end ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic.StripShift
end
