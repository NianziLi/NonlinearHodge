import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Tactic.FieldSimp

/-!
# Local coordinates for a square-root curve

For w² = f(z) the unramified coordinate is z - z₀. At a simple
zero of f use w divided by the analytic square root of the divided
difference. The projection then has the exact expression z₀ + t².
-/

noncomputable section
namespace NonlinearBKNMorphism.Branched
open Complex Filter
open scoped Topology ContDiff

theorem exp_half_log_square {x : ℂ} (hx : x ≠ 0) :
    exp (log x / 2) ^ 2 = x := by
  rw [sq,← exp_add,add_halves,exp_log hx]

theorem analytic_root {f : ℂ → ℂ} {z w : ℂ}
    (hf : AnalyticAt ℂ f z) (hw : w ^ 2 = f z) (hn : w ≠ 0) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g z ∧ g z = w ∧ ∀ᶠ u in 𝓝 z, g u ^ 2 = f u := by
  have he : f z ≠ 0 := hw ▸ pow_ne_zero _ hn
  let r (u : ℂ) := f u / f z
  have hr : AnalyticAt ℂ r z := hf.div_const
  have h₀ : r z = 1 := div_self he
  let g (u : ℂ) := w * exp (log (r u) / 2)
  refine ⟨g,?_,by simp [g,h₀],?_⟩
  · exact analyticAt_const.mul ((hr.clog (by rw [h₀]; exact one_mem_slitPlane)).div_const.cexp')
  · filter_upwards [hr.continuousAt.eventually_ne (show r z ≠ 0 by rw [h₀]; simp)] with u hu
    unfold g
    rw [mul_pow,hw,exp_half_log_square hu]
    exact mul_div_cancel₀ _ he

theorem analytic_root_nonzero {f : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f z) (hn : f z ≠ 0) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g z ∧ g z ≠ 0 ∧ ∀ᶠ u in 𝓝 z, g u ^ 2 = f u := by
  obtain ⟨g,hg,he,hs⟩ := analytic_root hf (exp_half_log_square hn) (exp_ne_zero _)
  exact ⟨g,hg,he.symm ▸ exp_ne_zero _,hs⟩

structure LocalModel (f : ℂ → ℂ) (z w : ℂ) where
  coord : ℂ × ℂ → ℂ
  base : ℂ → ℂ
  fiber : ℂ → ℂ
  smooth : AnalyticAt ℂ coord (z,w)
  analyticBase : AnalyticAt ℂ base 0
  analyticFiber : AnalyticAt ℂ fiber 0
  center : coord (z,w) = 0
  base_zero : base 0 = z
  fiber_zero : fiber 0 = w
  equation : ∀ᶠ t in 𝓝 (0:ℂ), fiber t ^ 2 = f (base t)
  right : ∀ᶠ t in 𝓝 (0:ℂ), coord (base t,fiber t) = t
  left : ∀ᶠ p in 𝓝 (z,w), p.2 ^ 2 = f p.1 →
    base (coord p) = p.1 ∧ fiber (coord p) = p.2
  branch : w = 0 → ∀ t, base t = z + t^2

theorem local_model {f : ℂ → ℂ} {z w : ℂ} (hf : AnalyticAt ℂ f z)
    (hw : w ^ 2 = f z) (hd : f z = 0 → deriv f z ≠ 0) :
    Nonempty (LocalModel f z w) := by
  by_cases h : w = 0
  · subst w
    have he : f z = 0 := by simpa using hw.symm
    obtain ⟨g,hg,hn,hs⟩ := analytic_root_nonzero (hf.dslope z) (by rw [dslope_same]; exact hd he)
    let u (t : ℂ) := z + t ^ 2
    have hu : AnalyticAt ℂ u 0 := by unfold u; fun_prop
    have h₀ : u 0 = z := by simp [u]
    have ht : Tendsto u (𝓝 0) (𝓝 z) := h₀ ▸ hu.continuousAt
    have hp : ∀ᶠ x in 𝓝 z, g x ≠ 0 ∧ f x = (x - z) * g x ^ 2 := by
      filter_upwards [hg.continuousAt.eventually_ne hn,hs] with x hx hs'
      refine ⟨hx,?_⟩
      rw [hs']
      exact (sub_smul_dslope_of_zero he x).symm
    refine ⟨⟨fun q => q.2 / g q.1,u,fun t => t * g (u t),?_,hu,?_,by simp,h₀,
      by simp,?_,?_,?_,fun _ _ => rfl⟩⟩
    · exact analyticAt_snd.div (hg.comp analyticAt_fst) hn
    · exact analyticAt_id.mul ((show AnalyticAt ℂ g (u 0) by rwa [h₀]).comp hu)
    · filter_upwards [ht.eventually hp] with t h
      rw [h.2,mul_pow]
      simp [u]
    · filter_upwards [ht.eventually hp] with t h
      exact mul_div_cancel_right₀ t h.1
    · filter_upwards [continuous_fst.continuousAt.eventually hp] with p h
      intro eq
      have e : u (p.2 / g p.1) = p.1 := by
        unfold u
        rw [div_pow,eq,h.2,mul_div_cancel_right₀ _ (pow_ne_zero _ h.1)]
        ring
      exact ⟨e,by rw [e,div_mul_cancel₀ _ h.1]⟩
  · obtain ⟨g,hg,he,hs⟩ := analytic_root hf hw h
    let u (t : ℂ) := z + t
    have hu : AnalyticAt ℂ u 0 := by unfold u; fun_prop
    have h₀ : u 0 = z := add_zero _
    have ht : Tendsto u (𝓝 0) (𝓝 z) := h₀ ▸ hu.continuousAt
    refine ⟨⟨fun q => q.1 - z,u,fun t => g (u t),?_,hu,?_,sub_self _,h₀,
      by rw [h₀,he],ht.eventually hs,?_,?_,fun e => (h e).elim⟩⟩
    · exact analyticAt_fst.sub analyticAt_const
    · exact (show AnalyticAt ℂ g (u 0) by rwa [h₀]).comp hu
    · exact Eventually.of_forall (fun t => by simp [u])
    · have hne : w + g z ≠ 0 := by rw [he,← two_mul]; exact mul_ne_zero (by norm_num) h
      have hc : ContinuousAt (fun p : ℂ × ℂ => p.2 + g p.1) (z,w) :=
        continuousAt_snd.add (hg.continuousAt.comp continuousAt_fst)
      filter_upwards [hc.eventually_ne hne,continuous_fst.continuousAt.eventually hs] with p hn hp
      intro eq
      have e : u (p.1 - z) = p.1 := by simp [u]
      have hw' : (p.2 - g p.1) * (p.2 + g p.1) = 0 := by
        rw [mul_comm,← sq_sub_sq,eq,hp,sub_self]
      exact ⟨e,by rw [e,(sub_eq_zero.mp ((mul_eq_zero.mp hw').resolve_right hn))]⟩

end NonlinearBKNMorphism.Branched
