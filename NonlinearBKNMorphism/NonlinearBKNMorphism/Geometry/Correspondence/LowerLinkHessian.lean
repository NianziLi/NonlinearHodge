import NonlinearBKNMorphism.Geometry.Correspondence.LowerLink
import NonlinearBKNMorphism.Geometry.Correspondence.LineDescent
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Linarith

/-!
# A negative complex line gives a connected lower link

At a critical point the Hessian is assumed negative on a complex line.
Compactness of the unit circle makes the second derivative estimates
uniform in its direction. A small circle in the line is then strictly
below the critical value, as is a sufficiently small thickening of it.
Each nearby point below the critical value reaches that thickening by
a descending segment in one of two opposite directions.
-/

open Filter Set Metric
open scoped Topology

namespace NonlinearBKNMorphism.ProjectiveMonodromy

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedSpace ℝ X]
    {f : X → ℝ}

local notation "𝕊" => sphere (0 : ℂ) 1

/-- The negative upper bound persists in all unit directions of the line. -/
private theorem negative_near (hf : ContDiffAt ℝ 2 f 0) (w : X)
    (hneg : ∀ z : ℂ, z ≠ 0 → fderiv ℝ (fderiv ℝ f) 0 (z • w) (z • w) < 0) :
    ∀ᶠ x in 𝓝 (0 : X), ∀ z ∈ 𝕊,
      fderiv ℝ (fderiv ℝ f) x (z • w) (z • w) < 0 := by
  have hd : ContinuousAt (fderiv ℝ (fderiv ℝ f)) 0 :=
    ((hf.fderiv_right (m := 1) (by norm_num)).fderiv_right (m := 0) (by simp)).continuousAt
  apply (isCompact_sphere (0 : ℂ) 1).eventually_forall_of_forall_eventually
  intro z hz
  have hz' : z ≠ 0 := by
    intro he
    simp [he] at hz
  have hu : ContinuousAt (fun p : X × ℂ => p.2 • w) (0,z) :=
    (continuous_snd.smul continuous_const).continuousAt
  have hd' : ContinuousAt (fun p : X × ℂ => fderiv ℝ (fderiv ℝ f) p.1) (0,z) :=
    hd.comp_of_eq (f := Prod.fst) (x := ((0 : X),z)) continuousAt_fst rfl
  have h := (hd'.clm_apply hu).clm_apply hu
  exact h.eventually (gt_mem_nhds (hneg z hz'))

/-- A uniform bound for small displacements in every direction of the line. -/
private theorem small_displacements (w : X) {U : Set X} (hU : U ∈ 𝓝 0) :
    ∃ r : ℝ, 0 < r ∧ ∀ a ∈ ball (0 : X) r, ∀ t ∈ Icc (0 : ℝ) r, ∀ z ∈ 𝕊,
      a + t • (z • w) ∈ U := by
  have h : ∀ᶠ p : X × ℝ in 𝓝 (0,0), ∀ z ∈ 𝕊, p.1 + p.2 • (z • w) ∈ U := by
    apply (isCompact_sphere (0 : ℂ) 1).eventually_forall_of_forall_eventually
    intro z _
    have hc : Continuous (fun q : (X × ℝ) × ℂ => q.1.1 + q.1.2 • (q.2 • w)) := by fun_prop
    exact (hc.continuousAt (x := ((0,0),z))).preimage_mem_nhds (by simpa using hU)
  obtain ⟨ε,hε,hh⟩ := Metric.eventually_nhds_iff_ball.mp h
  refine ⟨ε / 2,half_pos hε,fun a ha t ht => hh (a,t) ?_⟩
  rw [mem_ball,Prod.dist_eq]
  refine max_lt ((mem_ball.mp ha).trans (half_lt_self hε)) ?_
  change dist t 0 < ε
  rw [Real.dist_eq,sub_zero,abs_of_nonneg ht.1]
  exact ht.2.trans_lt (half_lt_self hε)

/-- Thicken a circular family of interior points using one common ball. -/
private theorem thicken_circle (w : X) (r : ℝ) {D : Set X}
    (h : ∀ z ∈ 𝕊, D ∈ 𝓝 (r • (z • w))) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ a ∈ ball (0 : X) ε, ∀ z ∈ 𝕊, a + r • (z • w) ∈ D := by
  apply Metric.eventually_nhds_iff_ball.mp
  apply (isCompact_sphere (0 : ℂ) 1).eventually_forall_of_forall_eventually
  intro z hz
  have hc : Continuous (fun p : X × ℂ => p.1 + r • (p.2 • w)) := by fun_prop
  exact (hc.continuousAt (x := (0,z))).preimage_mem_nhds (by simpa using h z hz)

private theorem circle_preconnected : IsPreconnected 𝕊 :=
  isPreconnected_sphere (by rw [Complex.rank_real_complex]; norm_num) _ _

/-- One point in the lower set can be connected to every sufficiently
nearby point in the lower set, staying inside the prescribed neighborhood. -/
private theorem common_lower_point (hf : ContDiffAt ℝ 2 f 0) (hcrit : fderiv ℝ f 0 = 0)
    (w : X) (hneg : ∀ z : ℂ, z ≠ 0 → fderiv ℝ (fderiv ℝ f) 0 (z • w) (z • w) < 0)
    (O : Set X) (hO : O ∈ 𝓝 0) :
    ∃ V ∈ 𝓝 (0 : X), V ⊆ O ∧ ∃ q ∈ O ∩ {x | f x < f 0},
      ∀ a ∈ V, f a < f 0 → ∃ S ⊆ O ∩ {x | f x < f 0},
        IsPreconnected S ∧ a ∈ S ∧ q ∈ S := by
  let D := O ∩ {x | f x < f 0}
  let U := {x | O ∈ 𝓝 x ∧ ContDiffAt ℝ 2 f x ∧
    ∀ z ∈ 𝕊, fderiv ℝ (fderiv ℝ f) x (z • w) (z • w) < 0}
  have hU : U ∈ 𝓝 (0 : X) :=
    (eventually_eventually_nhds.mpr hO).and ((hf.eventually (by simp)).and
      (negative_near hf w hneg))
  obtain ⟨r,hr,hB⟩ := small_displacements w hU
  have desc (a : X) (ha : a ∈ ball (0 : X) r) (z : ℂ) (hz : z ∈ 𝕊)
      (hd : fderiv ℝ f a (z • w) ≤ 0) {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) r) :
      f (a + t • (z • w)) < f a :=
    line_descent hr (fun s hs => (hB a ha s hs z hz).2.1)
      (fun s hs => (hB a ha s hs z hz).2.2 z hz) hd ht
  have hD (z : ℂ) (hz : z ∈ 𝕊) : D ∈ 𝓝 (r • (z • w)) := by
    have h := hB 0 (mem_ball_self hr) r ⟨hr.le,le_rfl⟩ z hz
    have hlt := desc 0 (mem_ball_self hr) z hz (by simp [hcrit]) (t := r) ⟨hr,le_rfl⟩
    rw [zero_add] at h hlt
    exact inter_mem h.1 (h.2.1.continuousAt.preimage_mem_nhds (gt_mem_nhds hlt))
  obtain ⟨ε,hε,hεD⟩ := thicken_circle w r hD
  let V := ball (0 : X) (min r ε)
  have hV : V ∈ 𝓝 (0 : X) := ball_mem_nhds _ (lt_min hr hε)
  have hVr : V ⊆ ball (0 : X) r := ball_subset_ball (min_le_left _ _)
  have hVε : V ⊆ ball (0 : X) ε := ball_subset_ball (min_le_right _ _)
  have h1 : (1 : ℂ) ∈ 𝕊 := by simp
  have hVO : V ⊆ O := by
    intro a ha
    have h := hB a (hVr ha) 0 ⟨le_rfl,hr.le⟩ 1 h1
    simpa only [zero_smul,add_zero] using mem_of_mem_nhds h.1
  let T (p : X × ℂ) := p.1 + r • (p.2 • w)
  let C := T '' (V ×ˢ 𝕊)
  have hc : IsPreconnected C :=
    (Metric.isPreconnected_ball.prod circle_preconnected).image T
      (show Continuous T by unfold T; fun_prop).continuousOn
  have hcD : C ⊆ D := by
    rintro _ ⟨⟨a,z⟩,⟨ha,hz⟩,rfl⟩
    exact hεD a (hVε ha) z hz
  have hq : T (0,1) ∈ C := ⟨(0,1),⟨mem_of_mem_nhds hV,h1⟩,rfl⟩
  refine ⟨V,hV,hVO,T (0,1),hcD hq,?_⟩
  intro a ha hfa
  obtain ⟨z,hz,hd⟩ : ∃ z ∈ 𝕊, fderiv ℝ f a (z • w) ≤ 0 := by
    rcases le_total (fderiv ℝ f a w) 0 with h|h
    · exact ⟨1,h1,by simpa using h⟩
    · exact ⟨-1,by simp,by simpa using h⟩
  let γ (t : ℝ) := a + t • (z • w)
  let S := γ '' Icc 0 r
  have hS : IsPreconnected S := isPreconnected_Icc.image γ
    (show Continuous γ by unfold γ; fun_prop).continuousOn
  have hSD : S ⊆ D := by
    rintro _ ⟨t,ht,rfl⟩
    refine ⟨mem_of_mem_nhds (hB a (hVr ha) t ht z hz).1,?_⟩
    change f (a + t • (z • w)) < f 0
    rcases ht.1.eq_or_lt with h|h
    · simpa [← h] using hfa
    · exact (desc a (hVr ha) z hz hd ⟨h,ht.2⟩).trans hfa
  have hrS : γ r ∈ S := ⟨r,⟨hr.le,le_rfl⟩,rfl⟩
  have hrC : γ r ∈ C := ⟨(a,z),⟨ha,hz⟩,rfl⟩
  have haS : a ∈ S := ⟨0,⟨le_rfl,hr.le⟩,by simp [γ]⟩
  exact ⟨S ∪ C,union_subset hSD hcD,hS.union _ hrS hrC hc,Or.inl haS,Or.inr hq⟩

/-- A negative definite complex line in the Hessian at a critical point
forces the lower link condition. -/
theorem lowerLink_of_negative_line (hf : ContDiffAt ℝ 2 f 0) (hcrit : fderiv ℝ f 0 = 0)
    (w : X) (hneg : ∀ z : ℂ, z ≠ 0 → fderiv ℝ (fderiv ℝ f) 0 (z • w) (z • w) < 0) :
    LowerLink f 0 := by
  constructor
  · apply mem_closure_iff_nhds.mpr
    intro O hO
    obtain ⟨_,_,_,q,hq,_⟩ := common_lower_point hf hcrit w hneg O hO
    exact ⟨q,hq⟩
  · intro O hO
    obtain ⟨V,hV,hVO,q,_,h⟩ := common_lower_point hf hcrit w hneg O hO
    refine ⟨V,hV,hVO,?_⟩
    intro a ha b hb hfa hfb
    obtain ⟨S,hS,hs,haS,hqS⟩ := h a ha hfa
    obtain ⟨T,hT,ht,hbT,hqT⟩ := h b hb hfb
    exact ⟨S ∪ T,union_subset hS hT,hs.union q hqS hqT ht,Or.inl haS,Or.inr hbT⟩

end NonlinearBKNMorphism.ProjectiveMonodromy
