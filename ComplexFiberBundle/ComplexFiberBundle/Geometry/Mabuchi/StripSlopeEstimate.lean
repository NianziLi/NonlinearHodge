import ComplexFiberBundle.Geometry.Mabuchi.StripComparison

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


variable [CompactSpace Y]

private theorem recover {d t B K M L A E : ℝ} (hd : 0 ≤ d) (hK : 0 ≤ K)
    (hb : B - E ≤ M * t)
    (h : (1-K*d) * (B - E) + d * (t*t - (2*L+K*M+1)*t) ≤ A) :
    B ≤ A + (2*L+2*K*M+1)*t*d + E := by
  linarith only [h,mul_le_mul_of_nonneg_left hb (mul_nonneg hK hd),
    mul_nonneg hd (mul_self_nonneg t)]

theorem boundary_estimate (hu : Endpoint Ω u) (hv : Endpoint Ω v)
    (htest : lower Ω u v c)
    (hr : 0 < r) (hc : closedBall x (4*r) ⊆ c.dom)
    (hL : spatial Ω u v c x r L) (hL₀ : 0 ≤ L) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Icc (0:ℝ) 1, ∀ z ∈ closedBall x (3*r),
      ∀ w ∈ closedBall x (3*r),
        |(envelope Ω u v t (c.param z) - u (c.param z)) -
          (envelope Ω u v t (c.param w) - u (c.param w))| ≤ C * t * ‖z - w‖ := by
  obtain ⟨A,hA,he⟩ := hu.positive
  obtain ⟨M,hM,hb⟩ := endpoint_bound hu hv
  obtain ⟨m,D,hm,hD,hpos,hdif⟩ := metric_bounds hA c x (4*r) hc
  obtain ⟨β,N,hβ,hβz,hβ₀,hβ₁,hN,hβ₂⟩ :=
    penalty_exists (Coord n) (r/2) (2*L) (by positivity) (by positivity)
  let N' := N + m / (r/2)
  let K := (D+N'+1) / m
  have hn : 0 ≤ N' := by unfold N'; positivity
  have hK : 0 < K := by unfold K; positivity
  have hKm : K*m = D+N'+1 := div_mul_cancel₀ _ hm.ne'
  have hK' : 1 ≤ K * (r/2) := by
    have hh : m / (r/2) ≤ K*m := by rw [hKm]; unfold N'; linarith
    have h := (div_le_iff₀ (show 0 < r/2 by positivity)).mp hh
    apply le_of_mul_le_mul_right _ hm
    linarith
  have hβ' (y w) : d2 β y w ≤ N' * ‖w‖^2 :=
    (hβ₂ y w).trans (mul_le_mul_of_nonneg_right
      (show N ≤ N' by unfold N'; exact le_add_of_nonneg_right (by positivity)) (sq_nonneg _))
  let C := 2*L + 2*K*M + 1
  have hC : 0 < C := by unfold C; positivity
  have side (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (z : Coord n) (hz : z ∈ closedBall x (3*r))
      (h : Coord n) :
      (envelope Ω u v t (c.param (z+h)) - u (c.param (z+h))) -
        (envelope Ω u v t (c.param z) - u (c.param z)) ≤ C*t*‖h‖ := by
    by_cases hh : h = 0
    · simp [hh]
    have hd : 0 < ‖h‖ := norm_pos_iff.mpr hh
    by_cases hs : K * ‖h‖ ≤ 1
    · have hh' := le_of_mul_le_mul_left (hs.trans hK') hK
      rw [sub_le_iff_le_add',sub_le_iff_le_add]
      refine csSup_le (values_nonempty hu hv _ _) ?_
      rintro _ ⟨a,ha,rfl⟩
      have H := shifted_compare hu hv htest hb hL hL₀ hc he hpos hdif hβ hβ₀ hβ₁ hβ'
        hK.le hKm ha hz hh' hd (sub_nonneg.mpr hs) (t,z)
          ⟨ht,mem_closedBall_self (by positivity)⟩
      simp only [shifted,localPath,Function.comp_apply,Prod.fst_add,Prod.snd_add,add_zero,
        add_neg_cancel,hβz,sub_zero] at H
      have htop := ha.le_chord ht (c.param (z+h))
      unfold chord at htop
      have hdiff : a t (c.param (z+h)) - u (c.param (z+h)) ≤ M*t := by
        linarith only [htop,mul_le_mul_of_nonneg_left (abs_le.mp (hb (c.param (z+h)))).1 ht.1]
      apply recover hd.le hK.le hdiff (L := L)
      linarith only [H]
    obtain ⟨hl,_⟩ := abs_le.mp (endpoint_gap hu hv hb ht (c.param z))
    obtain ⟨_,hh'⟩ := abs_le.mp (endpoint_gap hu hv hb ht (c.param (z+h)))
    have hct : 2*M ≤ C * ‖h‖ := by
      unfold C
      linarith only [mul_le_mul_of_nonneg_left (le_of_not_ge hs) hM,mul_nonneg hL₀ hd.le,hd]
    linarith only [hl,hh',mul_le_mul_of_nonneg_right hct ht.1]
  refine ⟨C,hC,?_⟩
  intro t ht z hz w hw
  have h₁ := side t ht w hw (z-w)
  have h₂ := side t ht z hz (w-z)
  rw [show w + (z-w) = z by abel] at h₁
  rw [show z + (w-z) = w by abel] at h₂
  rw [norm_sub_rev] at h₂
  exact abs_le.mpr ⟨by linarith only [h₂],h₁⟩

end ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic.StripShift
end
