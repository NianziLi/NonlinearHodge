import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# A local minimum along a critical subspace

Compactness of the unit sphere in a fixed transverse space gives positive
second derivatives there, uniformly for nearby base points. Along each
transverse segment the first derivative is then strictly positive away
from the critical subspace.
-/

noncomputable section
namespace NonlinearBKNMorphism.ProjectiveMonodromy

open Filter Set Metric
open scoped Topology ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem line_deriv {f : E → ℝ} (p v : E) (t : ℝ)
    (h : DifferentiableAt ℝ f (p + t • v)) :
    HasDerivAt (fun s : ℝ => f (p + s • v)) (fderiv ℝ f (p + t • v) v) t := by
  have ht : HasDerivAt (fun s : ℝ => p + s • v) v t := by
    simpa only [one_smul] using! (((hasDerivAt_id' t).smul_const v).const_add p)
  exact h.hasFDerivAt.comp_hasDerivAt t ht

private theorem equal_on_line (f : E → ℝ) (v : E)
    (h : ∀ t ∈ Icc (0:ℝ) 1, DifferentiableAt ℝ f (t • v) ∧ fderiv ℝ f (t • v) = 0) :
    f v = f 0 := by
  let g (t : ℝ) := f (t • v)
  have hg (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : HasDerivAt g 0 t := by
    have he := line_deriv 0 v t (show DifferentiableAt ℝ f (0 + t • v) by
      rw [zero_add]; exact (h t ht).1)
    simpa only [zero_add,(h t ht).2,zero_apply] using he
  obtain ⟨t,_,he⟩ := exists_hasDerivAt_eq_slope g (fun _ => 0) zero_lt_one
    (fun t ht => (hg t ht).continuousAt.continuousWithinAt)
    (fun t ht => hg t (Ioo_subset_Icc_self ht))
  simpa [g,sub_eq_zero] using he.symm

private theorem increases_on_line (f : E → ℝ) (p v : E) (hp : fderiv ℝ f p = 0)
    (h : ∀ t ∈ Icc (0:ℝ) 1, ContDiffAt ℝ 2 f (p + t • v) ∧
      0 < fderiv ℝ (fderiv ℝ f) (p + t • v) v v) :
    f p < f (p + v) ∧ fderiv ℝ f (p + v) ≠ 0 := by
  let g (t : ℝ) := f (p + t • v)
  let d (t : ℝ) := fderiv ℝ f (p + t • v) v
  let H (t : ℝ) := fderiv ℝ (fderiv ℝ f) (p + t • v) v v
  have hg (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : HasDerivAt g (d t) t :=
    line_deriv p v t ((h t ht).1.differentiableAt two_ne_zero)
  have hd (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : HasDerivAt d (H t) t := by
    have h₁ := ((h t ht).1.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have ht' : HasDerivAt (fun s : ℝ => p + s • v) v t := by
      simpa only [one_smul] using! (((hasDerivAt_id' t).smul_const v).const_add p)
    have h₂ := h₁.hasFDerivAt.comp_hasDerivAt t ht'
    simpa only [map_zero,add_zero] using! h₂.clm_apply (hasDerivAt_const t v)
  have hpos (t : ℝ) (ht : 0 < t) (ht' : t ≤ 1) : 0 < d t := by
    have sub : Icc (0:ℝ) t ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc_right ht'
    obtain ⟨s,hs,he⟩ := exists_hasDerivAt_eq_slope d H ht
      (fun y hy => (hd y (sub hy)).continuousAt.continuousWithinAt)
      (fun y hy => hd y (sub (Ioo_subset_Icc_self hy)))
    have hH : 0 < H s := (h s (sub (Ioo_subset_Icc_self hs))).2
    have hz : d 0 = 0 := by simp [d,hp]
    rw [he,hz,sub_zero,sub_zero] at hH
    exact (div_pos_iff_of_pos_right ht).mp hH
  constructor
  · obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope g d zero_lt_one
      (fun t ht => (hg t ht).continuousAt.continuousWithinAt)
      (fun t ht => hg t (Ioo_subset_Icc_self ht))
    have ha := hpos t ht.1 ht.2.le
    rw [he,sub_zero,div_one] at ha
    simpa [g] using sub_pos.mp ha
  · intro hz
    have ha := hpos 1 zero_lt_one le_rfl
    simp [d,hz] at ha

variable [FiniteDimensional ℝ E]

private theorem transverse_positive (f : E → ℝ) (S : Submodule ℝ E) (P : E →L[ℝ] E)
    (hP : ∀ v ∈ S, P v = v) (hf : ContDiffAt ℝ 2 f 0)
    (hp : ∀ v : E, v ∉ S → 0 < fderiv ℝ (fderiv ℝ f) 0 v v) :
    ∀ᶠ x in 𝓝 (0 : E), ∀ v : E, P v = 0 → v ≠ 0 →
      0 < fderiv ℝ (fderiv ℝ f) x v v := by
  let _ := FiniteDimensional.proper ℝ E
  let H := fderiv ℝ (fderiv ℝ f)
  let K := sphere (0 : E) 1 ∩ {v | P v = 0}
  have hk : IsCompact K :=
    (isCompact_sphere (0 : E) 1).inter_right (isClosed_eq P.continuous continuous_const)
  have hc : ContinuousAt H 0 :=
    (hf.fderiv_right (m := 1) (by norm_num)).continuousAt_fderiv one_ne_zero
  have he : ∀ᶠ x in 𝓝 (0 : E), ∀ v ∈ K, 0 < H x v v := by
    apply hk.eventually_forall_of_forall_eventually
    intro v hv
    have hv₁ : ‖v‖ = 1 := by simpa [mem_sphere] using hv.1
    have hv₂ : v ∉ S := by
      intro h
      have hz : v = 0 := (hP v h).symm.trans hv.2
      simp [hz] at hv₁
    have ht : ContinuousAt (fun y : E × E => H y.1 y.2 y.2) (0,v) :=
      ((hc.comp (f := Prod.fst) (x := ((0:E),v)) continuousAt_fst).clm_apply continuousAt_snd).clm_apply continuousAt_snd
    have hn : Ioi (0:ℝ) ∈ 𝓝 (H 0 v v) := isOpen_Ioi.mem_nhds (hp v hv₂)
    exact ht hn
  filter_upwards [he] with x hx
  intro v hv hn
  have hv₁ : 0 < ‖v‖ := norm_pos_iff.mpr hn
  have hmem : ‖v‖⁻¹ • v ∈ K := by
    refine ⟨?_,?_⟩
    · simp [norm_smul,inv_mul_cancel₀ hv₁.ne']
    · change P (‖v‖⁻¹ • v) = 0
      rw [map_smul,hv,smul_zero]
  have ht := hx _ hmem
  rw [map_smul,map_smul,smul_apply,smul_eq_mul,smul_eq_mul] at ht
  exact pos_of_mul_pos_right (pos_of_mul_pos_right ht (inv_pos.mpr hv₁).le)
    (inv_pos.mpr hv₁).le

/-- A critical subspace with positive transverse Hessian is locally
exactly the minimum locus and exactly the critical locus. -/
theorem minimum_plane (f : E → ℝ) (S : Submodule ℝ E) (hf : ContDiffAt ℝ 2 f 0)
    (hc : ∀ᶠ x in 𝓝 (0:E), x ∈ S → fderiv ℝ f x = 0)
    (hp : ∀ v : E, v ∉ S → 0 < fderiv ℝ (fderiv ℝ f) 0 v v) :
    (∀ᶠ x in 𝓝 (0:E), f 0 ≤ f x ∧ (f x = f 0 ↔ x ∈ S)) ∧
      (∀ᶠ x in 𝓝 (0:E), fderiv ℝ f x = 0 ↔ x ∈ S) := by
  obtain ⟨p,hp'⟩ := S.subtype.exists_leftInverse_of_injective S.ker_subtype
  let P := (S.subtype.comp p).toContinuousLinearMap
  have hP (v : E) (hv : v ∈ S) : P v = v :=
    congrArg Subtype.val (DFunLike.congr_fun hp' (⟨v,hv⟩ : S))
  have hmem (v : E) : P v ∈ S := (p v).property
  have hpos := transverse_positive f S P hP hf hp
  obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp
    ((hf.eventually (by norm_num)).and (hc.and hpos))
  have hc₀ : ContinuousAt P 0 := P.continuous.continuousAt
  have hn : ∀ᶠ x in 𝓝 (0:E), P x ∈ ball (0:E) r :=
    hc₀.eventually (isOpen_ball.eventually_mem (by rw [map_zero]; exact mem_ball_self hr))
  have hz : (0:E) ∈ ball (0:E) r := mem_ball_self hr
  have cv := convex_ball (0:E) r
  rw [← eventually_and]
  filter_upwards [ball_mem_nhds (0:E) hr,hn] with x hx hx'
  have heq : f (P x) = f 0 := by
    apply equal_on_line
    intro t ht
    have hm : t • P x ∈ ball (0:E) r := by
      simpa only [sub_zero,zero_add] using cv.add_smul_sub_mem hz hx' ht
    exact ⟨(h hm).1.differentiableAt two_ne_zero,(h hm).2.1 (S.smul_mem t (hmem _))⟩
  by_cases hs : x ∈ S
  · rw [hP x hs] at heq
    exact ⟨⟨heq.ge,iff_of_true heq hs⟩,iff_of_true ((h hx).2.1 hs) hs⟩
  · have hT : P (x - P x) = 0 := by rw [map_sub,hP _ (hmem _),sub_self]
    have hne : x - P x ≠ 0 := sub_ne_zero.mpr (fun e => hs (e.symm ▸ hmem x))
    have hg := increases_on_line f (P x) (x - P x) ((h hx').2.1 (hmem x))
      (fun t ht => by
        have H := h (cv.add_smul_sub_mem hx' hx ht)
        exact ⟨H.1,H.2.2 _ hT hne⟩)
    rw [add_sub_cancel,heq] at hg
    exact ⟨⟨hg.1.le,iff_of_false hg.1.ne' hs⟩,iff_of_false hg.2 hs⟩

end NonlinearBKNMorphism.ProjectiveMonodromy
