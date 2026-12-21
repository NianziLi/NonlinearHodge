import NonlinearBKNMorphism.Geometry.Correspondence.LowerLink
import Mathlib.Topology.OpenPartialHomeomorph.Basic
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Lower links at regular points and transport in charts

Choose a direction in which the derivative is strictly negative.
Short parallel segments then join all sufficiently nearby lower points
to a common ball in the strict sublevel set. The argument needs only
continuous differentiability at the point.
-/

open Filter Set Metric
open scoped Topology

namespace NonlinearBKNMorphism.ProjectiveMonodromy

/-- Transfer the lower link condition back from a chart. -/
theorem LowerLink.of_chart {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    {f : A → ℝ} (e : OpenPartialHomeomorph A B) {x : A} (hx : x ∈ e.source)
    (h : LowerLink (f ∘ e.symm) (e x)) : LowerLink f x := by
  have he (O : Set A) (hO : O ∈ 𝓝 x) : e.target ∩ e.symm ⁻¹' O ∈ 𝓝 (e x) :=
    inter_mem (e.open_target.mem_nhds (e.map_source hx))
      ((e.continuousAt_symm (e.map_source hx)).preimage_mem_nhds (by rwa [e.left_inv hx]))
  have hv : (f ∘ e.symm) (e x) = f x := congrArg f (e.left_inv hx)
  constructor
  · apply mem_closure_iff_nhds.mpr
    intro O hO
    obtain ⟨y,⟨_,hy⟩,hlt⟩ := mem_closure_iff_nhds.mp h.1 _ (he O hO)
    exact ⟨e.symm y,hy,lt_of_lt_of_eq hlt hv⟩
  · intro O hO
    obtain ⟨V,hV,hVO,hc⟩ := h.2 _ (he O hO)
    refine ⟨e.source ∩ e ⁻¹' V,
      inter_mem (e.open_source.mem_nhds hx) ((e.continuousAt hx).preimage_mem_nhds hV),?_,?_⟩
    · rintro a ⟨ha,hav⟩
      have ha' : e.symm (e a) ∈ O := (hVO hav).2
      rwa [e.left_inv ha] at ha'
    · rintro a ⟨ha,hav⟩ b ⟨hb,hbv⟩ hfa hfb
      obtain ⟨S,hS,hs,hsa,hsb⟩ := hc (e a) hav (e b) hbv
        (by rwa [hv,Function.comp_apply,e.left_inv ha])
        (by rwa [hv,Function.comp_apply,e.left_inv hb])
      refine ⟨e.symm '' S,?_,hs.image _ (e.symm.continuousOn.mono
        (fun _ hy => (hS hy).1.1)),⟨e a,hsa,e.left_inv ha⟩,⟨e b,hsb,e.left_inv hb⟩⟩
      rintro _ ⟨y,hy,rfl⟩
      exact ⟨(hS hy).1.2,lt_of_lt_of_eq (hS hy).2 hv⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ} {x : E}

private theorem descending_direction (hd : fderiv ℝ f x ≠ 0) :
    ∃ u : E, fderiv ℝ f x u < 0 := by
  by_contra! h
  apply hd
  apply ContinuousLinearMap.ext
  intro u
  exact le_antisymm (by simpa using h (-u)) (h u)

private theorem descending_segments (hf : ContDiffAt ℝ 1 f x) (u : E)
    (hu : fderiv ℝ f x u < 0) {O : Set E} (hO : O ∈ 𝓝 x) :
    ∃ r : ℝ, 0 < r ∧ ∀ a ∈ ball x r,
      (∀ t ∈ Icc (0 : ℝ) r, O ∈ 𝓝 (a + t • u) ∧ ContinuousAt f (a + t • u)) ∧
      StrictAntiOn (fun t : ℝ => f (a + t • u)) (Icc 0 r) := by
  have hc : ContinuousAt (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 0) (by simp)).continuousAt
  have hn : ∀ᶠ y in 𝓝 x, O ∈ 𝓝 y ∧ ContDiffAt ℝ 1 f y ∧ fderiv ℝ f y u < 0 :=
    (eventually_eventually_nhds.mpr hO).and ((hf.eventually (by simp)).and
      ((hc.clm_apply (continuousAt_const (y := u))).eventually (gt_mem_nhds hu)))
  let F (p : E × ℝ) := p.1 + p.2 • u
  have hF : Continuous F := by unfold F; fun_prop
  have ht : Tendsto F (𝓝 (x,0)) (𝓝 x) := by
    simpa only [F,zero_smul,add_zero] using hF.tendsto (x,0)
  obtain ⟨ε,hε,h⟩ := Metric.eventually_nhds_iff_ball.mp (ht.eventually hn)
  let r := ε / 2
  refine ⟨r,half_pos hε,?_⟩
  intro a ha
  have hp (t : ℝ) (ht : t ∈ Icc 0 r) :
      O ∈ 𝓝 (a + t • u) ∧ ContDiffAt ℝ 1 f (a + t • u) ∧ fderiv ℝ f (a + t • u) u < 0 := by
    apply h (a,t)
    rw [mem_ball,Prod.dist_eq]
    refine max_lt ((mem_ball.mp ha).trans (half_lt_self hε)) ?_
    change dist t 0 < ε
    rw [Real.dist_eq,sub_zero,abs_of_nonneg ht.1]
    exact ht.2.trans_lt (half_lt_self hε)
  have hd (t : ℝ) (ht : t ∈ Icc 0 r) :
      HasDerivAt (fun s : ℝ => f (a + s • u)) (fderiv ℝ f (a + t • u) u) t := by
    have hg : HasDerivAt (fun s : ℝ => a + s • u) u t := by
      apply (hasDerivAt_const_add_iff a).mpr
      simpa using (hasDerivAt_id' t).smul_const u
    exact ((hp t ht).2.1.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt t hg
  refine ⟨fun t ht => ⟨(hp t ht).1,(hp t ht).2.1.continuousAt⟩,
    strictAntiOn_of_deriv_neg (convex_Icc _ _)
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt) ?_⟩
  intro t ht
  rw [(hd t (interior_subset ht)).deriv]
  exact (hp t (interior_subset ht)).2.2

/-- At a regular point of a real `C¹` function, the lower link is connected. -/
theorem lowerLink_of_regular (hf : ContDiffAt ℝ 1 f x)
    (hd : fderiv ℝ f x ≠ 0) : LowerLink f x := by
  obtain ⟨u,hu⟩ := descending_direction hd
  have h (O : Set E) (hO : O ∈ 𝓝 x) :
      ∃ r : ℝ, 0 < r ∧ ∃ q ∈ O ∩ {y | f y < f x}, ball x r ⊆ O ∧
      ∀ a ∈ ball x r, f a < f x → ∃ S ⊆ O ∩ {y | f y < f x},
        IsPreconnected S ∧ a ∈ S ∧ q ∈ S := by
    obtain ⟨r,hr,hs⟩ := descending_segments hf u hu hO
    have h₀ : (0 : ℝ) ∈ Icc 0 r := ⟨le_rfl,hr.le⟩
    have h₁ : r ∈ Icc 0 r := ⟨hr.le,le_rfl⟩
    let q := x + r • u
    have hq : f q < f x := by
      simpa only [zero_smul,add_zero] using (hs x (mem_ball_self hr)).2 h₀ h₁ hr
    have ho := (hs x (mem_ball_self hr)).1 r h₁
    have hD : O ∩ {y | f y < f x} ∈ 𝓝 q :=
      inter_mem ho.1 (ho.2.preimage_mem_nhds (gt_mem_nhds hq))
    obtain ⟨ε,hε,hB⟩ := Metric.mem_nhds_iff.mp hD
    refine ⟨min r ε,lt_min hr hε,q,mem_of_mem_nhds hD,?_,?_⟩
    · intro a ha
      have h' := hs a (ball_subset_ball (min_le_left _ _) ha)
      simpa only [zero_smul,add_zero] using mem_of_mem_nhds (h'.1 0 h₀).1
    · intro a ha hfa
      have h' := hs a (ball_subset_ball (min_le_left _ _) ha)
      let γ (t : ℝ) := a + t • u
      let S := γ '' Icc 0 r
      have hS : IsPreconnected S := isPreconnected_Icc.image γ
        (show Continuous γ by unfold γ; fun_prop).continuousOn
      have hSD : S ⊆ O ∩ {y | f y < f x} := by
        rintro _ ⟨t,ht,rfl⟩
        have hle : f (a + t • u) ≤ f a := by
          simpa only [zero_smul,add_zero] using h'.2.antitoneOn h₀ ht ht.1
        exact ⟨mem_of_mem_nhds (h'.1 t ht).1,hle.trans_lt hfa⟩
      have hrS : γ r ∈ S := ⟨r,h₁,rfl⟩
      have hrB : γ r ∈ ball q ε := by
        rw [mem_ball,show γ r = a + r • u from rfl,show q = x + r • u from rfl,dist_add_right]
        exact (mem_ball.mp ha).trans_le (min_le_right _ _)
      exact ⟨S ∪ ball q ε,union_subset hSD hB,hS.union _ hrS hrB Metric.isPreconnected_ball,
        Or.inl ⟨0,h₀,by simp [γ]⟩,Or.inr (mem_ball_self hε)⟩
  constructor
  · apply mem_closure_iff_nhds.mpr
    intro O hO
    obtain ⟨_,_,q,hq,_⟩ := h O hO
    exact ⟨q,hq⟩
  · intro O hO
    obtain ⟨r,hr,q,_,hsub,hc⟩ := h O hO
    refine ⟨ball x r,ball_mem_nhds _ hr,hsub,?_⟩
    intro a ha b hb hfa hfb
    obtain ⟨S,hS,hs,haS,hqS⟩ := hc a ha hfa
    obtain ⟨T,hT,ht,hbT,hqT⟩ := hc b hb hfb
    exact ⟨S ∪ T,union_subset hS hT,hs.union q hqS hqT ht,Or.inl haS,Or.inr hbT⟩

end NonlinearBKNMorphism.ProjectiveMonodromy
