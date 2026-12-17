import ComplexFiberBundle.Geometry.Mabuchi.StripMax

noncomputable section
open Filter Set Topology
open scoped Manifold ContDiff
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
namespace ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
    [MeasurableSpace Y] {Ω : Forms n Y} {u v : Y → ℝ}

private lemma mix_interior {x t y : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Ioo (0:ℝ) 1)
    (ht : t ∈ Ioo (0:ℝ) 1) : (1 - t) * x + t * y ∈ Ioo (0:ℝ) 1 := by
  refine ⟨add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2.le) hx.1)
    (mul_pos ht.1 hy.1),?_⟩
  have h₁ := mul_le_mul_of_nonneg_left hx.2 (sub_nonneg.mpr ht.2.le)
  have h₂ := mul_lt_mul_of_pos_left hy.2 ht.1
  linarith

/-- A convex function on the interior need not have prescribed one-sided
limits at the endpoints. Agreement there with a convex function on the
closed interval suffices, even when the latter has upward jumps. -/
theorem convex_of_strip_germs {f g : ℝ → ℝ} (hf : ConvexOn ℝ (Ioo (0:ℝ) 1) f)
    (hg : ConvexOn ℝ (Icc (0:ℝ) 1) g)
    (h₀ : f =ᶠ[𝓝 0] g) (h₁ : f =ᶠ[𝓝 1] g) : ConvexOn ℝ (Icc (0:ℝ) 1) f := by
  apply LinearOrder.convexOn_of_lt (convex_Icc _ _)
  intro x hx z hz hxz a b ha hb hab
  let y := a * x + b * z
  have hxy : x < y := by unfold y; linear_combination b * hxz - x * hab
  have hyz : y < z := by unfold y; linear_combination a * hxz + z * hab
  have hy : y ∈ Ioo (0:ℝ) 1 := ⟨hx.1.trans_lt hxy,hyz.trans_le hz.2⟩
  have ht : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Ioo (0:ℝ) 1 :=
    (eventually_mem_nhdsWithin.and ((gt_mem_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds))
  have hi (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) :
      ∃ A : ℝ, ∀ᶠ t : ℝ in 𝓝[>] 0,
        f ((1-t)*r + t*y) ≤ (1-t)*f r + t*A := by
    by_cases hr' : r ∈ Ioo (0:ℝ) 1
    · refine ⟨f y,?_⟩
      filter_upwards [ht] with t h
      exact hf.2 hr' hy (sub_nonneg.mpr h.2.le) h.1.le (sub_add_cancel _ _)
    have he : f =ᶠ[𝓝 r] g := by
      rcases eq_or_lt_of_le hr.1 with h|h
      · rwa [← h]
      rcases eq_or_lt_of_le hr.2 with h'|h'
      · rwa [h']
      exact (hr' ⟨h,h'⟩).elim
    have hc : Continuous (fun t : ℝ => (1-t)*r + t*y) := by fun_prop
    have hl : Tendsto (fun t : ℝ => (1-t)*r + t*y) (𝓝[>] 0) (𝓝 r) := by
      simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    refine ⟨g y,?_⟩
    filter_upwards [ht,hl.eventually he] with t h ht'
    rw [ht',he.eq_of_nhds]
    exact hg.2 hr ⟨hy.1.le,hy.2.le⟩ (sub_nonneg.mpr h.2.le) h.1.le (sub_add_cancel _ _)
  obtain ⟨A,hA⟩ := hi x hx
  obtain ⟨B,hB⟩ := hi z hz
  let F := fun t : ℝ => a * ((1-t)*f x + t*A) + b * ((1-t)*f z + t*B)
  have hc : Continuous F := by unfold F; fun_prop
  have hl := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have hle : f y ≤ F 0 := by
    apply le_of_tendsto_of_tendsto tendsto_const_nhds hl
    filter_upwards [ht,hA,hB] with t h hA' hB'
    have hh := hf.2 (mix_interior hx hy h) (mix_interior hz hy h) ha.le hb.le hab
    simp only [smul_eq_mul] at hh
    have hy' : a * ((1-t)*x + t*y) + b * ((1-t)*z + t*y) = y := by
      unfold y
      linear_combination t * (a*x + b*z) * hab
    rw [hy'] at hh
    exact hh.trans (add_le_add (mul_le_mul_of_nonneg_left hA' ha.le)
      (mul_le_mul_of_nonneg_left hB' hb.le))
  simpa only [F,y,sub_zero,one_mul,zero_mul,add_zero,smul_eq_mul] using hle

/-- The pure time component of the mixed inequality forces convexity
on the open interval. -/
theorem convex_of_mixed {F : ℝ × Coord n → ℝ} {c : Patch n Y} (z : Coord n)
    (hs : ∀ t ∈ Ioo (0:ℝ) 1, ContDiffAt ℝ ∞ F (t,z))
    (hm : ∀ t ∈ Ioo (0:ℝ) 1, Mixed Ω c F (t,z)) :
    ConvexOn ℝ (Ioo (0:ℝ) 1) (fun t => F (t,z)) := by
  let R := fun t : ℝ => (t,z)
  let w : ℝ × Coord n := (1,0)
  let D := fun t : ℝ => fderiv ℝ F (t,z) w
  have hd (t : ℝ) : HasDerivAt R w t := (hasDerivAt_id' t).prodMk (hasDerivAt_const t z)
  have h₁ (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) :
      HasDerivAt (fun s => F (s,z)) (D t) t :=
    ((hs t ht).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t (hd t)
  have h₂ (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) :
      HasDerivAt (deriv (fun s => F (s,z))) (fderiv ℝ (fderiv ℝ F) (t,z) w w) t := by
    have h := (((hs t ht).fderiv_right (m := 1) (by simp)).differentiableAt
      one_ne_zero).hasFDerivAt.comp_hasDerivAt t (hd t)
    have h' : HasDerivAt D (fderiv ℝ (fderiv ℝ F) (t,z) w w) t :=
      (ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp_hasDerivAt t h
    apply h'.congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs'
    exact (h₁ s hs').deriv
  refine convexOn_of_deriv2_nonneg' (convex_Ioo _ _)
    (fun t ht => (h₁ t ht).differentiableAt.differentiableWithinAt)
    (fun t ht => (h₂ t ht).differentiableAt.differentiableWithinAt) ?_
  intro t ht
  change 0 ≤ deriv (deriv (fun s => F (s,z))) t
  rw [(h₂ t ht).deriv]
  have h := hm t ht 1 0 0
  simpa only [smul_zero,map_zero,zero_apply,mul_zero,zero_add,add_zero,Prod.mk_zero_zero,w] using h

variable [BorelSpace Y] [IsManifold 𝓘(ℂ,Coord n) ∞ Y] {a : ℝ → Y → ℝ}

open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative

theorem subgeodesic_of_local (ha : Subgeodesic Ω u v a) (b : ℝ → Y → ℝ)
    (hs : ∀ c : Patch n Y, ContDiffOn ℝ ∞ (localPath c b) (Ioo (0:ℝ) 1 ×ˢ c.dom))
    (hm : ∀ (c : Patch n Y) p, p ∈ Ioo (0:ℝ) 1 ×ˢ c.dom → Mixed Ω c (localPath c b) p)
    (h₀ : ∀ᶠ t in 𝓝 (0:ℝ), b t = a t) (h₁ : ∀ᶠ t in 𝓝 (1:ℝ), b t = a t) :
    Subgeodesic Ω u v b := by
  refine ⟨fun y => by rw [h₀.self_of_nhds]; exact ha.start y,
    fun y => by rw [h₁.self_of_nhds]; exact ha.finish y,?_,hs,hm⟩
  intro y
  refine convex_of_strip_germs ?_ (ha.convex y)
    (h₀.mono (fun _ ht => congrFun ht y)) (h₁.mono (fun _ ht => congrFun ht y))
  obtain ⟨c,z,hz,rfl⟩ := patchCover (n := n) y
  exact convex_of_mixed (F := localPath c b) z
    (fun t ht => (hs c).contDiffAt ((isOpen_Ioo.prod c.openDom).mem_nhds ⟨ht,hz⟩))
    (fun t ht => hm c (t,z) ⟨ht,hz⟩)

end ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic
end
