import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Linarith

/-!
# Analytic graphs separating local signs

Near a simple vertical zero of a real analytic function, invert the
triangular map preserving the first coordinate. Strict differentiability
compares the value at a point with the value directly above or below it
on the graph. This also records the sign on the graph itself.
-/

noncomputable section

open Filter
open scoped Topology ContDiff

namespace NonlinearBKNMorphism.Subexamples.MultiSection

variable {F : ℝ × ℝ → ℝ} {p : ℝ × ℝ}

private lemma vertical_eval (L : (ℝ × ℝ) →L[ℝ] ℝ) (t : ℝ) :
    L (0,t) = t * L (0,1) := by
  have e : ((0,t) : ℝ × ℝ) = t • ((0,1) : ℝ × ℝ) := by simp
  rw [e,map_smul,smul_eq_mul]

private lemma triangular (L : (ℝ × ℝ) →L[ℝ] ℝ) (h : L (0,1) ≠ 0) :
    Function.Bijective ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod L) := by
  let M := (ContinuousLinearMap.fst ℝ ℝ ℝ).prod L
  have hi : Function.Injective M.toLinearMap := by
    apply LinearMap.ker_eq_bot.mp
    apply bot_unique
    rintro ⟨x,y⟩ hx
    change (x,L (x,y)) = (0,0) at hx
    have hx' : x = 0 := congrArg Prod.fst hx
    have hy : L (x,y) = 0 := congrArg Prod.snd hx
    rw [hx',vertical_eval] at hy
    exact Prod.ext hx' ((mul_eq_zero.mp hy).resolve_right h)
  exact ⟨hi, (LinearMap.injective_iff_surjective.mp hi)⟩

private lemma error_sign {a b : ℝ} (h : |a - b| ≤ |b| / 2) :
    0 < a ↔ 0 < b := by
  obtain ⟨hl,hu⟩ := abs_le.mp h
  rcases le_or_gt b 0 with hb|hb
  · rw [abs_of_nonpos hb] at hu
    exact iff_of_false (by linarith) (not_lt.mpr hb)
  · rw [abs_of_pos hb] at hl
    exact iff_of_true (by linarith) hb

private theorem zero_graph (ha : AnalyticAt ℝ F p) (hd : fderiv ℝ F p (0,1) ≠ 0)
    (hp : F p = 0) :
    ∃ g : ℝ → ℝ, AnalyticAt ℝ g p.1 ∧ g p.1 = p.2 ∧
      ∀ᶠ t in 𝓝 p.1, F (t,g t) = 0 := by
  let T := fun q : ℝ × ℝ => (q.1, F q)
  have he : (p.1, (0:ℝ)) = T p := Prod.ext rfl hp.symm
  let L := (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (fderiv ℝ F p)
  let A := (LinearEquiv.ofBijective L.toLinearMap
    (triangular (fderiv ℝ F p) hd)).toContinuousLinearEquiv
  have hs : ContDiffAt ℝ ω T p := contDiffAt_fst.prodMk ha.contDiffAt
  have ht : HasFDerivAt T A.toContinuousLinearMap p :=
    hasFDerivAt_fst.prodMk ha.differentiableAt.hasFDerivAt
  have hn : (ω : ℕ∞ω) ≠ 0 := by simp
  let e := hs.toOpenPartialHomeomorph T ht hn
  have hm : p ∈ e.source := hs.mem_toOpenPartialHomeomorph_source ht hn
  have hi : ContDiffAt ℝ ω e.symm (p.1,0) := by
    rw [he]
    exact hs.to_localInverse ht hn
  let g := fun t : ℝ => (e.symm (t,0)).2
  have hr : ContDiffAt ℝ ω (fun t : ℝ => (t,(0:ℝ))) p.1 :=
    contDiffAt_id.prodMk contDiffAt_const
  have hi' : (p.1, (0:ℝ)) ∈ e.target := he.symm ▸ e.map_source hm
  refine ⟨g, (hi.comp p.1 hr).snd.analyticAt, ?_, ?_⟩
  · exact congrArg Prod.snd ((congrArg e.symm he).trans (e.left_inv hm))
  · filter_upwards [hr.continuousAt.eventually (e.open_target.eventually_mem hi')] with t h
    have hq : T (e.symm (t,0)) = (t,0) := e.right_inv h
    have h₁ : (e.symm (t,0)).1 = t := congrArg Prod.fst hq
    have eq : (t,g t) = e.symm (t,0) := Prod.ext h₁.symm rfl
    exact (congrArg F eq).trans (congrArg Prod.snd hq)

private theorem sign_near_graph (ha : AnalyticAt ℝ F p)
    (hd : fderiv ℝ F p (0,1) ≠ 0) {g : ℝ → ℝ}
    (hg : AnalyticAt ℝ g p.1) (hp : g p.1 = p.2)
    (hz : ∀ᶠ t in 𝓝 p.1, F (t,g t) = 0) :
    ∀ᶠ x in 𝓝 p, 0 < F x ↔ 0 < (x.2 - g x.1) * fderiv ℝ F p (0,1) := by
  let k := fderiv ℝ F p (0,1)
  have hk : 0 < |k| / 2 := half_pos (abs_pos.mpr hd)
  have hq : Tendsto (fun x : ℝ × ℝ => (x.1,g x.1)) (𝓝 p) (𝓝 p) := by
    have h₀ : ContinuousAt (fun x : ℝ × ℝ => (x.1,g x.1)) p :=
      continuousAt_fst.prodMk_nhds (hg.continuousAt.comp continuousAt_fst)
    change Tendsto _ _ (𝓝 (p.1,g p.1)) at h₀
    rw [hp] at h₀
    exact h₀
  have h := ha.hasStrictFDerivAt.isLittleO.def hk
  have t : Tendsto (fun x : ℝ × ℝ => (x,(x.1,g x.1))) (𝓝 p) (𝓝 (p,p)) :=
    tendsto_id.prodMk_nhds hq
  filter_upwards [t.eventually h,continuousAt_fst.eventually hz] with x hx hz'
  apply error_sign
  have he : x - (x.1,g x.1) = (0,x.2 - g x.1) := by ext <;> simp
  change ‖F x - F (x.1,g x.1) - fderiv ℝ F p (x - (x.1,g x.1))‖ ≤
      |k| / 2 * ‖x - (x.1,g x.1)‖ at hx
  rw [hz',sub_zero,he,vertical_eval,Real.norm_eq_abs,Prod.norm_def] at hx
  simp only [norm_zero,Real.norm_eq_abs] at hx
  rw [max_eq_right (abs_nonneg (x.2 - g x.1))] at hx
  rw [abs_mul,mul_comm |x.2 - g x.1|,← div_mul_eq_mul_div]
  exact hx

/-- Near a vertically simple point the positivity predicate of an analytic
function is constant on each of the three regions determined by one analytic
graph. A point off the zero set only requires continuity. -/
theorem analytic_local_graph (ha : AnalyticAt ℝ F p) (hd : fderiv ℝ F p (0,1) ≠ 0) :
    ∃ g : ℝ → ℝ, AnalyticAt ℝ g p.1 ∧ ∃ U ∈ 𝓝 p, ∀ x ∈ U, ∀ y ∈ U,
      (x.2 < g x.1 ↔ y.2 < g y.1) → (g x.1 < x.2 ↔ g y.1 < y.2) →
      (0 < F x ↔ 0 < F y) := by
  by_cases hp : F p = 0
  · obtain ⟨g,hg,hpg,hz⟩ := zero_graph ha hd hp
    let U := {x : ℝ × ℝ | 0 < F x ↔ 0 < (x.2 - g x.1) * fderiv ℝ F p (0,1)}
    refine ⟨g,hg,U,sign_near_graph ha hd hg hpg hz,?_⟩
    intro x hx y hy h₁ h₂
    refine Iff.trans hx (Iff.trans ?_ (Iff.symm hy))
    rw [mul_pos_iff,mul_pos_iff,sub_pos,sub_pos,sub_neg,sub_neg,h₁,h₂]
  · refine ⟨fun _ => 0, analyticAt_const, ?_⟩
    rcases lt_or_gt_of_ne hp with hn|hp'
    · refine ⟨{x | F x < 0},ha.continuousAt.preimage_mem_nhds
        (isOpen_Iio.mem_nhds (show F p ∈ Set.Iio 0 from hn)),?_⟩
      exact fun x hx y hy _ _ => iff_of_false (not_lt.mpr (le_of_lt hx)) (not_lt.mpr (le_of_lt hy))
    · refine ⟨{x | 0 < F x},ha.continuousAt.preimage_mem_nhds
        (isOpen_Ioi.mem_nhds (show F p ∈ Set.Ioi 0 from hp')),?_⟩
      exact fun x hx y hy _ _ => iff_of_true hx hy

end NonlinearBKNMorphism.Subexamples.MultiSection
