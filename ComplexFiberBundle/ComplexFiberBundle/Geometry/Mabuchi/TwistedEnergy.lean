import ComplexFiberBundle.Geometry.Mabuchi.TwistedVolume

noncomputable section
open Filter Set MeasureTheory
open scoped Manifold Topology ContDiff
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.Mabuchi
open Orbit IntegralTransport PotentialConnection GeodesicTrace VolumeComparison
open MongeAmpere Aubin NonlinearHodge.PaperGeometry

namespace ComplexFiberBundle.Geometry.Mabuchi.KEnergy

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
    [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
    [IsManifold 𝓘(ℂ, Coord n) ∞ Y]
    {Ω A R : Forms n Y} {u v : Y → ℝ}

variable {ρ : ℝ → Forms n Y} {U : ℝ → Y → ℝ}

open private family_coeff_pos family_ratio family_ratio_chart family_volume_transport
  family_fixed_smooth from ComplexFiberBundle.Geometry.Mabuchi.MabuchiFiberIntegration

omit [BorelSpace Y] [CompactSpace Y] [T2Space Y] [IsManifold 𝓘(ℂ, Coord n) ∞ Y] in
lemma blend_swap (Ω A R : Forms n Y) (s d : ℝ) :
    blend (blend Ω A s) R d = blend (blend Ω R d) (blend A R d) s := by
  funext c z
  ext a b
  simp only [blend_apply]
  ring

omit [BorelSpace Y] [CompactSpace Y] [T2Space Y] [IsManifold 𝓘(ℂ, Coord n) ∞ Y] in
lemma scale_ddc (hu : SmoothPotential (n := n) u) (k : ℝ)
    (c : Patch n Y) z (hz : z ∈ c.dom) (a b : Coord n) :
    ddc (fun y => k * u y) c z a b = k * ddc u c z a b := by
  have hs := (hu.2 c).contDiffAt (c.openDom.mem_nhds hz)
  have hd : ContDiffAt ℝ ∞ (fderiv ℝ (u ∘ c.param)) z := hs.fderiv_right (by simp)
  have he : fderiv ℝ (fderiv ℝ ((fun y => k * u y) ∘ c.param)) z =
      k • fderiv ℝ (fderiv ℝ (u ∘ c.param)) z := by
    apply HasFDerivAt.fderiv
    refine ((hd.differentiableAt (by simp)).hasFDerivAt.const_smul k).congr_of_eventuallyEq ?_
    filter_upwards [c.openDom.mem_nhds hz] with x hx
    exact (((hu.2 c).contDiffAt (c.openDom.mem_nhds hx)).differentiableAt
      (by simp)).hasFDerivAt.const_smul k |>.fderiv
  simp only [ddc,he,smul_apply,smul_eq_mul]
  ring

omit [BorelSpace Y] [CompactSpace Y] [T2Space Y] [IsManifold 𝓘(ℂ, Coord n) ∞ Y] in
lemma scaled_segment (hu : SmoothPotential (n := n) u)
    (he : ∀ (c : Patch n Y) z, z ∈ c.dom → ∀ a b, A c z a b = Ω c z a b + ddc u c z a b)
    (R : Forms n Y) (d : ℝ) (c : Patch n Y) z (hz : z ∈ c.dom) (a b : Coord n) :
    blend A R d c z a b = blend Ω R d c z a b + ddc (fun y => (1-d) * u y) c z a b := by
  rw [blend_apply,blend_apply,scale_ddc hu _ _ _ hz,he c z hz]
  ring

theorem deformation_eq (hΩ : Kahler Ω) (hA : Kahler A) (hR : Kahler R)
    (hu : SmoothPotential (n := n) u)
    (he : ∀ (c : Patch n Y) z, z ∈ c.dom → ∀ a b, A c z a b = Ω c z a b + ddc u c z a b)
    {d : ℝ} (hd : d ∈ Icc (0:ℝ) 1) :
    (1-d) * deformation Ω A R u d = AM (blend Ω R d) (fun y => (1-d) * u y) := by
  have hB := blend_kahler hΩ hR hd
  have hC := blend_kahler hA hR hd
  have hv : SmoothPotential (n := n) (fun y => (1-d) * u y) :=
    ⟨continuous_const.mul hu.1,fun c => contDiffOn_const.mul (hu.2 c)⟩
  rw [AM_eq hB hv hC (scaled_segment hu he R d),deformation,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le zero_le_one] at hs
  dsimp only
  rw [pairing_eq hB hC hv hs,blend_swap Ω A R s d,
    test_eq hΩ (blend_kahler hB hC hs) hu.1,integral_const_mul]

omit [BorelSpace Y] [CompactSpace Y] [T2Space Y] [IsManifold 𝓘(ℂ, Coord n) ∞ Y] in
lemma regular_blend (hr : Regular ρ) (hR : Kahler R) (d : ℝ) :
    Regular (fun t => blend (ρ t) R d) :=
  smooth_blend (F := ρ) hr (forms_const ℝ hR) contDiff_const

theorem deformation_deriv (hΩ : Kahler Ω) (hR : Kahler R)
    (hU : SmoothAlong (n := n) univ U) (hρ : ∀ t, Kahler (ρ t)) (hr : Regular ρ)
    (he : ∀ t (c : Patch n Y) z, z ∈ c.dom → ∀ a b, ρ t c z a b = Ω c z a b + ddc (U t) c z a b)
    {d : ℝ} (hd : d ∈ Icc (0:ℝ) (1/2)) (t : ℝ) :
    HasDerivAt (fun r => deformation Ω (ρ r) R (U r) d)
      (test Ω (blend (ρ t) R d) (timePotential U t)) t := by
  have hd' : d ∈ Icc (0:ℝ) 1 := ⟨hd.1,hd.2.trans (by norm_num)⟩
  have hne : 1 - d ≠ 0 := sub_ne_zero.mpr (hd.2.trans_lt (by norm_num : (1:ℝ)/2 < 1)).ne'
  let f := fun r y => (1-d) * U r y
  have hf : SmoothAlong (n := n) univ f := fun c => contDiffOn_const.mul (hU c)
  have hB := blend_kahler hΩ hR hd'
  have hC (r : ℝ) := blend_kahler (hρ r) hR hd'
  have h := AM_deriv hB hf hC (regular_blend hr hR d)
    (fun r => scaled_segment (smoothSlice hU (t := r) univ_mem) (he r) R d) t
  have hdf : timePotential f t = fun y => (1-d) * timePotential U t y := by
    funext y
    exact ((timeAt hU (t := t) univ_mem y).const_mul (1-d)).deriv
  rw [hdf,integral_const_mul] at h
  rw [test_eq hΩ (hC t) (smoothTime hU (t := t) univ_mem).1]
  have hh := h.div_const (1-d)
  rw [mul_div_cancel_left₀ _ hne] at hh
  apply hh.congr_of_eventuallyEq
  filter_upwards with r
  exact (eq_div_iff hne).2 ((mul_comm _ _).trans
    (deformation_eq hΩ (hρ r) hR (smoothSlice hU univ_mem) (he r) hd'))

/-- The auxiliary derivative at zero of the energy of the moving
segment. The difference for two auxiliary forms isolates a twist. -/
def variation (Ω A R : Forms n Y) (u : Y → ℝ) := deriv (deformation Ω A R u) 0

lemma test_deriv (hΩ : Kahler Ω) (hA : Kahler A) (hR : Kahler R)
    (hu : SmoothPotential (n := n) u) :
    DifferentiableAt ℝ (fun d => test Ω (blend A R d) u) 0 := by
  have h := test_smooth hΩ
    (smooth_blend (forms_const ℝ hA) (forms_const ℝ hR) contDiff_id)
    (fun d => compatible_blend hA.2 hR.2 d) (f := fun _ => u) (along_const hu)
  exact h.differentiable (by simp) _

theorem variation_deriv (hΩ : Kahler Ω) (hR : Kahler R)
    (hU : SmoothAlong (n := n) univ U) (hρ : ∀ t, Kahler (ρ t)) (hr : Regular ρ)
    (he : ∀ t (c : Patch n Y) z, z ∈ c.dom → ∀ a b, ρ t c z a b = Ω c z a b + ddc (U t) c z a b)
    (t : ℝ) :
    HasDerivAt (fun r => variation Ω (ρ r) R (U r))
      (deriv (fun d => test Ω (blend (ρ t) R d) (timePotential U t)) 0) t := by
  let F := fun r d => deformation Ω (ρ r) R (U r) d
  have hs : ContDiff ℝ ∞ (fun p : ℝ × ℝ => F p.1 p.2) :=
    deformation_smooth hΩ hR hρ hr hU
  have ha := mixedTimes (R := F) isOpen_univ isOpen_univ hs.contDiffOn
    (mem_univ t) (mem_univ 0)
  have hd : DifferentiableAt ℝ (fun r => deriv (F r) 0) t := by
    have h₁ : ContDiff ℝ ∞ (fun p : ℝ × ℝ =>
        fderiv ℝ (fun x : ℝ × ℝ => F x.1 x.2) p ((0:ℝ),(1:ℝ))) :=
      (hs.fderiv_right (by simp)).clm_apply contDiff_const
    have eq : (fun r => deriv (F r) 0) =
        (fun p : ℝ × ℝ => fderiv ℝ (fun x : ℝ × ℝ => F x.1 x.2) p ((0:ℝ),(1:ℝ))) ∘
        (fun r : ℝ => (r,(0:ℝ))) := by
      funext r
      have h : HasFDerivAt (fun d : ℝ => (r,d)) (ContinuousLinearMap.inr ℝ ℝ ℝ) 0 :=
        (hasFDerivAt_const r 0).prodMk (hasFDerivAt_id 0)
      exact ((hs.differentiable (by simp) (r,0)).hasFDerivAt.comp 0 h).hasDerivAt.deriv
    rw [eq]
    exact (h₁.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp) _
  have h' : DifferentiableAt ℝ (fun d => deriv (fun r => F r d) t) 0 := by
    have h₁ : ContDiff ℝ ∞ (fun p : ℝ × ℝ =>
        fderiv ℝ (fun x : ℝ × ℝ => F x.1 x.2) p ((1:ℝ),(0:ℝ))) :=
      (hs.fderiv_right (by simp)).clm_apply contDiff_const
    have eq : (fun d => deriv (fun r => F r d) t) =
        (fun p : ℝ × ℝ => fderiv ℝ (fun x : ℝ × ℝ => F x.1 x.2) p ((1:ℝ),(0:ℝ))) ∘
        (fun d : ℝ => (t,d)) := by
      funext d
      have h : HasFDerivAt (fun r : ℝ => (r,d)) (ContinuousLinearMap.inl ℝ ℝ ℝ) t :=
        (hasFDerivAt_id t).prodMk (hasFDerivAt_const d t)
      exact ((hs.differentiable (by simp) (t,d)).hasFDerivAt.comp t h).hasDerivAt.deriv
    rw [eq]
    exact (h₁.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) _
  have ht := test_deriv hΩ (hρ t) hR (smoothTime hU (t := t) univ_mem)
  apply hd.hasDerivAt.congr_deriv
  refine ha.trans ?_
  have hx : (0:ℝ) ∈ Icc (0:ℝ) (1/2) := ⟨le_rfl,by norm_num⟩
  have eq : EqOn (fun d => test Ω (blend (ρ t) R d) (timePotential U t))
      (fun d => deriv (fun r => F r d) t) (Icc (0:ℝ) (1/2)) :=
    fun d hd => (deformation_deriv hΩ hR hU hρ hr he hd t).deriv.symm
  have hu := uniqueDiffOn_Icc (by norm_num : (0:ℝ) < 1/2) _ hx
  exact ((h'.hasDerivAt.hasDerivWithinAt.congr eq (eq hx)).derivWithin hu).symm.trans
    (ht.hasDerivAt.hasDerivWithinAt.derivWithin hu)

end ComplexFiberBundle.Geometry.Mabuchi.KEnergy
end
