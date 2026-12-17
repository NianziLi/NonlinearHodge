import ComplexFiberBundle.Geometry.Mabuchi.StripBoundaryEstimate
import ComplexFiberBundle.Geometry.Mabuchi.StripDomain
import ComplexFiberBundle.Geometry.Mabuchi.ShiftAxis

noncomputable section
open Set Filter Topology Metric
open scoped ContDiff Manifold
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
namespace ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
    [MeasurableSpace Y] {Ω : Forms n Y} {u v : Y → ℝ}

private theorem endpoint_spatial (hu : Endpoint Ω u) (c : Patch n Y) (z : Coord n)
    {R : ℝ} (hd : closedBall z R ⊆ c.dom) :
    ∃ D : ℝ, ∀ y ∈ closedBall z R, ∀ w ∈ closedBall z R,
      u (c.param w) - u (c.param y) ≤ D * ‖w-y‖ := by
  let f := u ∘ c.param
  have hs (w) (hw : w ∈ closedBall z R) : ContDiffAt ℝ ∞ f w :=
    (hu.smooth.2 c).contDiffAt (c.openDom.mem_nhds (hd hw))
  have hd' : ContinuousOn (fderiv ℝ f) (closedBall z R) :=
    fun w hw => ((hs w hw).fderiv_right (m := 0) (by simp)).continuousAt.continuousWithinAt
  obtain ⟨D,hD⟩ := (isCompact_closedBall z R).exists_bound_of_continuousOn hd'
  refine ⟨D,fun y hy w hw => le_trans (le_abs_self _) ?_⟩
  rw [← Real.norm_eq_abs]
  exact (convex_closedBall z R).norm_image_sub_le_of_norm_fderiv_le
    (fun w hw => (hs w hw).differentiableAt (by simp)) hD hy hw

private theorem shifted_ball {z w h : Coord n} {r : ℝ} (hr : 0 < r)
    (hw : w ∈ closedBall z (2*r)) (hh : ‖h‖ ≤ r) :
    w + h ∈ closedBall z (4*r) ∧ w - h ∈ closedBall z (4*r) := by
  rw [mem_closedBall,dist_eq_norm] at hw
  rw [mem_closedBall,mem_closedBall,dist_eq_norm,dist_eq_norm,
    show w+h-z = w-z+h by abel,show w-h-z = w-z-h by abel]
  exact ⟨(norm_add_le _ _).trans (by linarith),(norm_sub_le _ _).trans (by linarith)⟩

variable [CompactSpace Y] [T2Space Y] [BorelSpace Y] [IsManifold 𝓘(ℂ,Coord n) ∞ Y]

/-- The endpoint terms in both degrees of the strip comparison, uniformly
over the two competing subgeodesics. Degree one only uses the endpoint data. -/
theorem strip_time_upper (hu : Endpoint Ω u) (hv : Endpoint Ω v)
    (c : Patch n Y) (z : Coord n) {r p : ℝ} (hr : 0 < r)
    (hd : closedBall z (8*r) ⊆ c.dom) (hp : p = 1 ∨ p = 2)
    (hl : p = 2 → ∃ L : ℝ, ∀ t ∈ Icc (0:ℝ) 1,
      ∀ y ∈ closedBall z (8*r), ∀ w ∈ closedBall z (8*r),
      |envelope Ω u v t (c.param y) - envelope Ω u v t (c.param w)| ≤ L * ‖y-w‖) :
    ∃ C : ℝ, 0 < C ∧ ∀ {f g}, Subgeodesic Ω u v f → Subgeodesic Ω u v g →
      ∀ x d, (x,d) ∈ stripDomain z r p →
      (x.1+d.1 = 0 ∨ x.1+d.1 = 1 ∨ x.1-d.1 = 0 ∨ x.1-d.1 = 1) →
      pairedValue (1/p) (1-1/p) (localPath c f) (localPath c g) x d -
        localPath c (envelope Ω u v) x ≤ C*‖d‖^p := by
  rcases hp with rfl | rfl
  · obtain ⟨A,hA⟩ := endpoint_spatial hu c z hd
    obtain ⟨B,hB⟩ := endpoint_spatial hv c z hd
    let C := |A| + |B| + 1
    have hC : 0 < C := by unfold C; positivity
    refine ⟨C,hC,?_⟩
    intro f g hf _ x d hx he
    obtain ⟨hw,_,hh,_,_,hz⟩ := hx
    dsimp only at hw hh hz
    have hzero : d.1 = 0 := hz rfl
    have ht : x.1 = 0 ∨ x.1 = 1 := by simp only [hzero,add_zero,sub_zero] at he; tauto
    have hw' : x.2 ∈ closedBall z (8*r) :=
      closedBall_subset_closedBall (by linarith : 2*r ≤ 8*r) hw
    have hy : x.2+d.2 ∈ closedBall z (8*r) :=
      closedBall_subset_closedBall (by linarith : 4*r ≤ 8*r) (shifted_ball hr hw hh).1
    have hn : ‖d.2‖ ≤ ‖d‖ := by rw [Prod.norm_def]; exact le_max_right _ _
    simp only [pairedValue,localPath,one_div,inv_one,one_mul,sub_self,zero_mul,add_zero,
      Prod.fst_add,Prod.snd_add,hzero,Real.rpow_one]
    apply le_trans _ (mul_le_mul_of_nonneg_left hn hC.le)
    rcases ht with h | h
    · rw [h,envelope_start hu hv]
      refine (sub_le_sub (hf.start _) le_rfl).trans ?_
      have a := hA _ hw' _ hy
      rw [add_sub_cancel_left] at a
      exact a.trans (mul_le_mul_of_nonneg_right
        (by unfold C; linarith [le_abs_self A,abs_nonneg B]) (norm_nonneg _))
    · rw [h,envelope_finish hu hv]
      refine (sub_le_sub (hf.finish _) le_rfl).trans ?_
      have a := hB _ hw' _ hy
      rw [add_sub_cancel_left] at a
      exact a.trans (mul_le_mul_of_nonneg_right
        (by unfold C; linarith [le_abs_self B,abs_nonneg A]) (norm_nonneg _))
  · obtain ⟨L,hL⟩ := hl rfl
    rw [show 8*r = 4*(2*r) by ring] at hd hL
    obtain ⟨C,hC,h⟩ := strip_boundary hu hv c z (r := 2*r) (by positivity) hd L hL
    rw [show 2*(2*r) = 4*r by ring] at h
    refine ⟨C+1,by positivity,?_⟩
    intro f g hf hg x d hx he
    obtain ⟨hw,_,hh,ht,ht',_⟩ := hx
    dsimp only at hw hh ht ht'
    obtain ⟨ha,hb⟩ := shifted_ball hr hw hh
    have hw' := closedBall_subset_closedBall (by linarith : 2*r ≤ 4*r) hw
    have hs := h x.2 hw' d.2 x.1 d.1 ha hb ht ht' (by tauto)
    have h₁ : d.1 ^ 2 ≤ ‖d‖ ^ 2 := by
      rw [← sq_abs,← Real.norm_eq_abs]
      exact pow_le_pow_left₀ (norm_nonneg _) (by rw [Prod.norm_def]; exact le_max_left _ _) _
    have h₂ : ‖d.2‖ ^ 2 ≤ ‖d‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (by rw [Prod.norm_def]; exact le_max_right _ _) _
    have hb := hs.trans (mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) hC)
    simp only [pairedValue,localPath,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub,
      Real.rpow_two]
    linarith only [hb,hf.le_envelope ht (c.param (x.2+d.2)),
      hg.le_envelope ht' (c.param (x.2-d.2)),sq_nonneg ‖d‖]

end ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic
end
