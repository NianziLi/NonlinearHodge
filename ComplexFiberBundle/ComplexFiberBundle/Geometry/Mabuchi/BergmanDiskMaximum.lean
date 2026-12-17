import ComplexFiberBundle.Geometry.Mabuchi.RoofPlaneTest
import ComplexFiberBundle.Geometry.Mabuchi.BergmanPlaneJet
import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic

noncomputable section
open Set Filter Topology Metric InnerProductSpace
open scoped ContDiff
open ComplexFiberBundle.Geometry.Mabuchi.LocalRoof.PlaneTest
namespace ComplexFiberBundle.Geometry.Mabuchi.Bergman
set_option maxHeartbeats 2400000

theorem second_plane_line {u : ℂ → ℝ} {z : ℂ} (h : ContDiffAt ℝ 2 u z) (v : ℂ) :
    Second (fun t : ℝ => u (z + t • v)) (fderiv ℝ (fderiv ℝ u) z v v) := by
  let p := fun t : ℝ => z + t • v
  have hp (t : ℝ) : HasDerivAt p v t := by
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const v).const_add z
  have h0 : p 0 = z := by simp [p]
  have hn : ContDiffAt ℝ 2 u (p 0) := h0.symm ▸ h
  refine ⟨fun t => fderiv ℝ u (p t) v,?_,?_⟩
  · filter_upwards [(hp 0).continuousAt.eventually (hn.eventually (by simp))] with t ht
    exact (ht.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t (hp t)
  · have hd : ContDiffAt ℝ 1 (fderiv ℝ u) (p 0) := hn.fderiv_right le_rfl
    have h' := ((hd.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt 0
      (hp 0)).clm_apply (hasDerivAt_const (0:ℝ) v)
    simpa only [h0,map_zero,add_zero] using! h'

theorem second_minus {f g : ℝ → ℝ} {a b : ℝ} (hf : Second f a) (hg : Second g b) :
    Second (fun t => f t - g t) (a-b) := by
  obtain ⟨f',h₁,h₂⟩ := hf
  obtain ⟨g',h₃,h₄⟩ := hg
  exact ⟨fun t => f' t - g' t,(h₁.and h₃).mono fun _ h => h.1.sub h.2,h₂.sub h₄⟩

theorem lower_circle_aux {f P : ℂ → ℝ} {r : ℝ} (hr : 0 < r)
    (hc : ContinuousOn f (closedBall 0 r))
    (h : ∀ z ∈ ball (0:ℂ) r, ∃ g : ℂ → ℝ, ContDiffAt ℝ 2 g 0 ∧ 0 ≤ leviT g 0 ∧
      g 0 = f z ∧ ∀ᶠ t in 𝓝 (0:ℂ), g t ≤ f (z+t))
    (hP : ContinuousOn P (closedBall 0 r))
    (he : ∀ z ∈ sphere (0:ℂ) r, P z = f z)
    (ha : ∀ z ∈ ball (0:ℂ) r, HarmonicAt P z) : f 0 ≤ P 0 := by
  by_contra! hlt
  obtain ⟨ε,hε,hgap⟩ : ∃ ε : ℝ, 0 < ε ∧ ε * r ^ 2 < f 0 - P 0 := by
    refine ⟨(f 0-P 0)/2 / r^2,by have := sub_pos.mpr hlt; positivity,?_⟩
    rw [div_mul_cancel₀ _ (pow_ne_zero 2 hr.ne')]
    linarith
  let U := fun z : ℂ => f z - P z + ε * z.re^2
  have hu : ContinuousOn U (closedBall 0 r) :=
    (hc.sub hP).add (continuous_const.mul (Complex.continuous_re.pow 2)).continuousOn
  have ho : (0 : ℂ) ∈ closedBall (0:ℂ) r := mem_closedBall_self hr.le
  obtain ⟨z,hz,hmax⟩ := (isCompact_closedBall (0:ℂ) r).exists_isMaxOn ⟨_,ho⟩ hu
  have hi : z ∈ ball (0:ℂ) r := by
    by_contra hno
    have heq := le_antisymm (mem_closedBall.mp hz) (not_lt.mp (mt mem_ball.mpr hno))
    have h0 : U 0 ≤ U z := hmax ho
    have hb := he z (mem_sphere.mpr heq)
    have hn : z.re ^ 2 ≤ r ^ 2 := by
      rw [dist_zero_right] at heq
      simpa only [sq_abs,heq] using pow_le_pow_left₀ (abs_nonneg z.re)
        (Complex.abs_re_le_norm z) 2
    simp only [U,hb,Complex.zero_re,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
      zero_pow,mul_zero,add_zero,sub_self,zero_add] at h0
    linarith [mul_le_mul_of_nonneg_left hn hε.le]
  obtain ⟨g,hg,hl,h0,hle⟩ := h z hi
  have hm : IsLocalMax (fun w : ℂ => g w - P (z+w) + ε * (z+w).re^2) 0 := by
    have ht : Tendsto (fun w : ℂ => z+w) (𝓝 0) (𝓝 z) := by
      have hh : Continuous (fun w : ℂ => z+w) := by fun_prop
      simpa using hh.tendsto 0
    filter_upwards [hle,ht.eventually (isOpen_ball.mem_nhds hi)] with w hw hw'
    simp only [add_zero,h0]
    exact le_trans (add_le_add (sub_le_sub hw le_rfl) le_rfl)
      (hmax (ball_subset_closedBall hw'))
  have ax (v : ℂ) : IsLocalMax
      (fun t : ℝ => g (t • v) - P (z+t • v) + ε * (z+t • v).re^2) 0 := by
    have ht : Tendsto (fun t : ℝ => t • v) (𝓝 0) (𝓝 (0:ℂ)) := by
      have hh : Continuous (fun t : ℝ => t • v) := by fun_prop
      simpa using hh.tendsto 0
    filter_upwards [ht.eventually hm] with t h using by simpa using h
  have hPz := ha z hi
  have hd (v : ℂ) := second_minus (second_plane_line hg v) (second_plane_line hPz.1 v)
  simp only [zero_add] at hd
  have h1 := ((hd 1).add (second_square z.re ε)).nonpos (by
    simpa [Complex.real_smul] using ax 1)
  have hconst : Second (fun _ => ε * z.re^2) 0 :=
    ⟨fun _ => 0,Eventually.of_forall (hasDerivAt_const · _),hasDerivAt_const _ _⟩
  have hI := ((hd Complex.I).add hconst).nonpos (by
    simpa [Complex.real_smul] using ax Complex.I)
  have hzero := hPz.2.eq_of_nhds
  rw [laplacian_eq_iteratedFDeriv_complexPlane] at hzero
  simp only [iteratedFDeriv_two_apply,Matrix.cons_val_zero,Matrix.cons_val_one,
    Pi.zero_apply] at hzero
  unfold leviT at hl
  linarith

end ComplexFiberBundle.Geometry.Mabuchi.Bergman
end