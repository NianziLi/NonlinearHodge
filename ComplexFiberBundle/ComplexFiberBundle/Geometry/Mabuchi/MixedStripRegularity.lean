import ComplexFiberBundle.Geometry.Mabuchi.StripDerivative
import ComplexFiberBundle.Geometry.Mabuchi.StripSlice

noncomputable section
open Filter Set Topology Metric
open scoped ContDiff NNReal
namespace ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y] {Ω : Forms n Y} {u v : Y → ℝ}

variable [CompactSpace Y]

private theorem time_pair (hu : Endpoint Ω u) (hv : Endpoint Ω v) (y : Y)
    {t τ : ℝ} (hp : t+τ ∈ Icc (0:ℝ) 1) (hm : t-τ ∈ Icc (0:ℝ) 1) :
    2 * envelope Ω u v t y ≤ envelope Ω u v (t+τ) y + envelope Ω u v (t-τ) y := by
  have h := (envelope_convex hu hv y).2 hp hm (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  simp only [smul_eq_mul,show (1:ℝ)/2 * (t+τ) + 1/2 * (t-τ) = t by ring] at h
  linarith only [h]

/-- Time convexity bounds the sum of both diagonals from below.
Using the upper bound for the other diagonal gives a two-sided estimate. -/
theorem mixed_pair_bound (hu : Endpoint Ω u) (hv : Endpoint Ω v) (c : Patch n Y)
    {S : Set (Coord n)} (hd : S ⊆ c.dom) {K C : ℝ} (hK : 0 ≤ K) (hC : 0 ≤ C)
    (hA : ∀ y ∈ S, ‖((2:ℝ) • Ω c) y‖ ≤ K)
    (hupper : ∀ z ∈ S, ∀ h : Coord n, ∀ t τ : ℝ, z+h ∈ S → z-h ∈ S →
      t+τ ∈ Icc (0:ℝ) 1 → t-τ ∈ Icc (0:ℝ) 1 →
      envelope Ω u v (t+τ) (c.param (z+h)) + envelope Ω u v (t-τ) (c.param (z-h)) -
        2 * envelope Ω u v t (c.param z) ≤ C * (τ^2 + ‖h‖^2))
    {q d : ℝ × Coord n} {r : ℝ} (hr : 0 < r) (hs : ball q.2 (4*r) ⊆ S)
    (hh : ‖d‖ < r/16) (ht : q.1 ∈ Ioo (0:ℝ) 1)
    (hp : q.1+d.1 ∈ Icc (0:ℝ) 1) (hm : q.1-d.1 ∈ Icc (0:ℝ) 1) :
    let f := localPath c (envelope Ω u v)
    |f (q+d) + f (q-d) - 2*f q| ≤ (4*(10*C+10*K+1)+2*C)*‖d‖^2 := by
  rcases q with ⟨t,z⟩
  rcases d with ⟨τ,h⟩
  dsimp only [localPath,Prod.fst_add,Prod.fst_sub,Prod.snd_add,Prod.snd_sub] at *
  have hh' : ‖h‖ < r/16 := (norm_snd_le (τ,h)).trans_lt hh
  have hz := hs (mem_ball_self (by positivity : 0 < 4*r))
  have hsp : z+h ∈ S := hs (by rw [mem_ball,dist_eq_norm,add_sub_cancel_left]; linarith)
  have hsm : z-h ∈ S :=
    hs (by rw [mem_ball,dist_eq_norm,sub_right_comm,sub_self,zero_sub,norm_neg]; linarith)
  have hlow := slice_lower hu hv c ht hr (hs.trans hd) hK hC (fun y hy => hA y (hs hy))
    (by
      intro y hy v' hv'
      have hy' : ‖y-z‖ < 3*r := by rw [← dist_eq_norm]; exact hy
      have h₁ : y + v' ∈ S := by
        apply hs
        rw [mem_ball,dist_eq_norm,add_sub_right_comm]
        linarith only [norm_add_le (y-z) v',hy',hv',hr]
      have h₂ : y - v' ∈ S := by
        apply hs
        rw [mem_ball,dist_eq_norm,sub_right_comm]
        linarith only [norm_sub_le (y-z) v',hy',hv',hr]
      have h₀ := hs (ball_subset_ball (by linarith : 3*r ≤ 4*r) hy)
      simpa using hupper y h₀ v' t 0 h₁ h₂ (by simpa using Ioo_subset_Icc_self ht)
        (by simpa using Ioo_subset_Icc_self ht)) hh'
  have h₁ := time_pair hu hv (c.param (z+h)) hp hm
  have h₂ := time_pair hu hv (c.param (z-h)) hp hm
  have h₃ := hupper z hz h t τ hsp hsm hp hm
  have h₄ := hupper z hz h t (-τ) hsp hsm (by simpa only [← sub_eq_add_neg] using hm)
    (by simpa using hp)
  rw [← sub_eq_add_neg,sub_neg_eq_add,neg_sq] at h₄
  have h₅ : ‖h‖^2 ≤ ‖(τ,h)‖^2 := pow_le_pow_left₀ (norm_nonneg h) (norm_snd_le (τ,h)) _
  have h₆ : τ^2 ≤ ‖(τ,h)‖^2 := by
    rw [← sq_abs,← Real.norm_eq_abs]
    exact pow_le_pow_left₀ (norm_nonneg τ) (norm_fst_le (τ,h)) 2
  have h₇ := mul_le_mul_of_nonneg_left (add_le_add h₆ h₅) hC
  have h₈ := mul_le_mul_of_nonneg_left h₅ (by positivity : 0 ≤ 4*(10*C+10*K+1))
  have h₉ : 0 ≤ 4*(10*C+10*K+1)*‖(τ,h)‖^2 := by positivity
  rw [abs_le]
  constructor <;> linarith only [h₁,h₂,h₃,h₄,h₇,h₈,h₉,hlow]

end ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic
end

noncomputable section
open Filter Set Topology Metric
open scoped ContDiff NNReal
namespace ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

private theorem continuous_of_lower {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {p : E} {K r : ℝ} (hr : 0 < r) (hq : LocalRoof.QuadraticBound f p K r)
    (hlower : ∀ a < f p, ∀ᶠ q in 𝓝 p, a < f q) : ContinuousAt f p := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hl := hlower (f p - ε/4) (by linarith)
  have hc : Tendsto (fun y => p - (y-p)) (𝓝 p) (𝓝 p) := by
    simpa using (show Continuous (fun y => p - (y-p)) by fun_prop).tendsto p
  have hb : ∀ᶠ y in 𝓝 p, K * ‖y-p‖ ^ 2 < ε/2 :=
    (show Continuous (fun y => K * ‖y-p‖ ^ 2) by fun_prop).continuousAt.eventually
      (gt_mem_nhds (by simpa using half_pos hε : K * ‖p-p‖ ^ 2 < ε/2))
  filter_upwards [hl,hc.eventually hl,hb,ball_mem_nhds p hr] with y hy hy' hyb hym
  have he := (abs_le.mp (hq p (by simpa using hr) (y-p)
    (by rwa [mem_ball,dist_eq_norm] at hym))).2
  rw [show p + (y-p) = y by abel] at he
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith only [hy,hy',hyb,he,hε]

private theorem bound_on_ball {X F : Type*} [TopologicalSpace X] [NormedAddCommGroup F]
    (g : X → F) {S : Set X} (hs : IsCompact S) (hg : ContinuousOn g S) :
    ∃ M : ℝ, ∀ y ∈ S, ‖g y‖ ≤ M :=
  hs.exists_bound_of_continuousOn hg

open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y] {Ω : Forms n Y} {u v : Y → ℝ}

variable [CompactSpace Y]

theorem regular_of_strip_upper (hu : Endpoint Ω u) (hv : Endpoint Ω v)
    (hupp : ∀ c : Patch n Y, ∀ K : Set (Coord n), IsCompact K → K ⊆ c.dom →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ K, ∀ h : Coord n, ∀ t τ : ℝ, z+h ∈ K → z-h ∈ K →
        t+τ ∈ Icc (0:ℝ) 1 → t-τ ∈ Icc (0:ℝ) 1 →
        envelope Ω u v (t+τ) (c.param (z+h)) + envelope Ω u v (t-τ) (c.param (z-h)) -
          2 * envelope Ω u v t (c.param z) ≤ C * (τ^2 + ‖h‖^2))
    (c : Patch n Y) (x : Coord n) {r : ℝ} (hr : 0 < r) (hd : closedBall x r ⊆ c.dom) :
    let U := localPath c (envelope Ω u v)
    let D := Ioo (0:ℝ) 1 ×ˢ ball x r
    DifferentiableOn ℝ U D ∧ ∃ L : ℝ≥0, LipschitzOnWith L (fderiv ℝ U) D := by
  intro U D
  have ho : IsOpen D := isOpen_Ioo.prod isOpen_ball
  have hD : Convex ℝ D := (convex_Ioo _ _).prod (convex_ball x r)
  obtain ⟨C,hC,hupper⟩ := hupp c _ (isCompact_closedBall x r) hd
  have hcont : ContinuousOn ((2:ℝ) • Ω c) (closedBall x r) :=
    continuousOn_const.smul (((hu.base.1 c).1.continuousOn).mono hd)
  obtain ⟨K,hA⟩ := bound_on_ball (F := Bilinear n) ((2:ℝ) • Ω c) (isCompact_closedBall x r) hcont
  have hK : 0 ≤ K := (norm_nonneg (((2:ℝ) • Ω c) x)).trans (hA x (mem_closedBall_self hr.le))
  let B := 4*(10*C+10*K+1)+2*C
  have hB : 0 ≤ B := by positivity
  have hq (p : ℝ × Coord n) (hp : p ∈ D) : ∃ R : ℝ, 0 < R ∧ LocalRoof.QuadraticBound U p B R := by
    obtain ⟨δ,hδ,hsub⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds hp)
    let ρ := δ/8
    have hρ : 0 < ρ := by positivity
    refine ⟨ρ/16,by positivity,?_⟩
    intro q hq d hd'
    have hh : q ∈ D := hsub (by rw [mem_ball,dist_eq_norm]; unfold ρ at *; linarith)
    have hs : ball q.2 (4*ρ) ⊆ closedBall x r := by
      intro y hy
      have hh' : dist q.2 p.2 < ρ/16 := by
        rw [dist_eq_norm]
        exact (norm_snd_le (q-p)).trans_lt hq
      have hj : (p.1,y) ∈ D := by
        apply hsub
        rw [mem_ball,Prod.dist_eq,max_lt_iff,dist_self]
        refine ⟨hδ,?_⟩
        rw [mem_ball] at hy
        unfold ρ at *
        linarith only [dist_triangle y q.2 p.2,hy,hh',hδ]
      exact ball_subset_closedBall hj.2
    have h₁ : q+d ∈ D := by
      apply hsub
      rw [mem_ball,dist_eq_norm,add_sub_right_comm]
      unfold ρ at *
      linarith only [norm_add_le (q-p) d,hq,hd',hδ]
    have h₂ : q-d ∈ D := by
      apply hsub
      rw [mem_ball,dist_eq_norm,sub_right_comm]
      unfold ρ at *
      linarith only [norm_sub_le (q-p) d,hq,hd',hδ]
    exact mixed_pair_bound hu hv c hd hK hC hA hupper hρ hs hd' hh.1
      (Ioo_subset_Icc_self h₁.1) (Ioo_subset_Icc_self h₂.1)
  have hc : ContinuousOn U D := by
    intro p hp
    obtain ⟨R,hR,hb⟩ := hq p hp
    apply ContinuousAt.continuousWithinAt
    apply continuous_of_lower hR hb
    intro a ha
    obtain ⟨_,⟨f,hf,rfl⟩,h₀⟩ := exists_lt_of_lt_csSup
      (values_nonempty hu hv p.1 (c.param p.2)) ha
    have hj : ContinuousAt (localPath c f) p := (hf.smooth c).continuousOn.continuousAt
      ((isOpen_Ioo.prod c.openDom).mem_nhds ⟨hp.1,hd (ball_subset_closedBall hp.2)⟩)
    have ht : a < localPath c f p := h₀
    filter_upwards [hj.eventually (lt_mem_nhds ht),ho.mem_nhds hp] with q h₁ h₂
    exact h₁.trans_le (hf.le_envelope (Ioo_subset_Icc_self h₂.1) (c.param q.2))
  obtain ⟨h₁,h₂⟩ := regular_of_quadratic hB ho hD hc hq
  exact ⟨h₁,_,h₂⟩

end ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic
end
