import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.LinearAlgebra.Span.Basic

/-!
# Integral curves in projective space

After removing the exponential of the infinitesimal action, each local
lift has radial derivative at the chosen point.  Ratios of coordinates
therefore have derivative zero throughout their open domains, even if
the original homogeneous representatives are discontinuous.
-/

noncomputable section
namespace NonlinearBKNMorphism.ProjectiveMonodromy

open Filter NormedSpace
open scoped Topology

variable {J : Type} [Fintype J]

omit [Fintype J] in
private theorem radial_chart {v : ℂ → J → ℂ} {t : ℂ}
    {f : ℂ → J → ℂ} {b : ℂ}
    (h : ∀ᶠ z in 𝓝 t, ∃ a : ℂ, a ≠ 0 ∧ f z = a • v z)
    (d : HasDerivAt f (b • f t) t) (j : J) (hj : v t j ≠ 0) :
    (∀ᶠ z in 𝓝 t, v z j ≠ 0) ∧
      ∀ i, HasDerivAt (fun z => v z i / v z j) 0 t := by
  have hn : f t j ≠ 0 := by
    obtain ⟨a,ha,he⟩ := h.self_of_nhds
    rw [he,Pi.smul_apply,smul_eq_mul]
    exact mul_ne_zero ha hj
  have df (i : J) : HasDerivAt (fun z => f z i) (b * f t i) t :=
    hasDerivAt_pi.mp d i
  constructor
  · filter_upwards [h,(df j).continuousAt.eventually_ne hn] with z hz hne
    obtain ⟨a,_,ha⟩ := hz
    intro he
    apply hne
    rw [ha,Pi.smul_apply,he,smul_zero]
  · intro i
    have q := (df i).fun_div (df j) hn
    rw [show b * f t i * f t j - f t i * (b * f t j) = 0 by ring,zero_div] at q
    apply q.congr_of_eventuallyEq
    filter_upwards [h] with z hz
    obtain ⟨a,ha,he⟩ := hz
    rw [he,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,mul_div_mul_left _ _ ha]

private theorem radial_const (v : ℂ → J → ℂ) (hv : ∀ t, v t ≠ 0)
    (hd : ∀ t : ℂ, ∃ f : ℂ → J → ℂ,
      (∀ᶠ z in 𝓝 t, ∃ a : ℂ, a ≠ 0 ∧ f z = a • v z) ∧
      ∃ b : ℂ, HasDerivAt f (b • f t) t) (t : ℂ) :
    ∃ a : ℂ, a ≠ 0 ∧ v 0 = a • v t := by
  have chart (z : ℂ) (j : J) (hj : v z j ≠ 0) :
      (∀ᶠ y in 𝓝 z, v y j ≠ 0) ∧
        ∀ i, HasDerivAt (fun y => v y i / v y j) 0 z := by
    obtain ⟨f,h,b,d⟩ := hd z
    exact radial_chart h d j hj
  have hc : IsLocallyConstant (fun z => Submodule.span ℂ {v z}) := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro x
    obtain ⟨j,hj⟩ : ∃ j, v x j ≠ 0 := by
      by_contra! h
      exact hv x (funext h)
    obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp (chart x j hj).1
    filter_upwards [Metric.ball_mem_nhds x hr] with z hz
    have hne : v z j ≠ 0 := hs hz
    have he : v z = (v z j / v x j) • v x := by
      funext i
      let q (y : ℂ) := v y i / v y j
      have hq (y : ℂ) (hy : y ∈ Metric.ball x r) : HasDerivAt q 0 y :=
        (chart y j (hs hy)).2 i
      have eq : v z i / v z j = v x i / v x j :=
        Metric.isOpen_ball.is_const_of_deriv_eq_zero (f := q) (convex_ball x r).isPreconnected
          (fun y hy => (hq y hy).differentiableAt.differentiableWithinAt)
          (fun y hy => (hq y hy).deriv) hz (Metric.mem_ball_self hr)
      rw [Pi.smul_apply,smul_eq_mul,div_mul_eq_mul_div,eq_div_iff hj,mul_comm (v z j)]
      exact (div_eq_div_iff hne hj).mp eq
    change Submodule.span ℂ {v z} = Submodule.span ℂ {v x}
    rw [he,Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr (div_ne_zero hne hj))]
  obtain ⟨a,ha⟩ := Submodule.span_singleton_eq_span_singleton.mp
    (hc.apply_eq_of_preconnectedSpace t 0)
  exact ⟨a.val,a.ne_zero,ha.symm⟩

/-- A projective differential equation for local lifts determines its
projective orbit globally, with no regularity assumed for the lift u. -/
theorem projective_flow (A : (J → ℂ) →L[ℂ] (J → ℂ)) (u : ℂ → J → ℂ)
    (hu : ∀ t, u t ≠ 0)
    (hd : ∀ t : ℂ, ∃ f : ℂ → J → ℂ,
      (∀ᶠ z in 𝓝 t, ∃ a : ℂ, a ≠ 0 ∧ f z = a • u z) ∧
      ∃ b : ℂ, HasDerivAt f (A (f t) + b • f t) t) (t : ℂ) :
    ∃ a : ℂ, a ≠ 0 ∧ NormedSpace.exp (t • A) (u 0) = a • u t := by
  let _ : NormedAlgebra ℚ ((J → ℂ) →L[ℂ] (J → ℂ)) := .restrictScalars ℚ ℂ _
  let P (z : ℂ) := exp (z • (-A))
  let v (z : ℂ) := P z (u z)
  have hinv (z : ℂ) : exp (z • A) (v z) = u z := by
    change (exp (z • A) * exp (z • (-A))) (u z) = _
    rw [smul_neg]
    rw [← exp_add_of_commute (Commute.refl (z • A)).neg_right,add_neg_cancel,exp_zero]
    rfl
  have hv (z : ℂ) : v z ≠ 0 := by
    intro h
    apply hu z
    rw [← hinv z,h,map_zero]
  have hr (x : ℂ) : ∃ f : ℂ → J → ℂ,
      (∀ᶠ z in 𝓝 x, ∃ a : ℂ, a ≠ 0 ∧ f z = a • v z) ∧
      ∃ b : ℂ, HasDerivAt f (b • f x) x := by
    obtain ⟨f,hf,b,df⟩ := hd x
    refine ⟨fun z => P z (f z),?_,b,?_⟩
    · filter_upwards [hf] with z hz
      obtain ⟨a,ha,he⟩ := hz
      exact ⟨a,ha,by rw [he,map_smul]⟩
    · have dp : HasDerivAt P (P x * -A) x := hasDerivAt_exp_smul_const (-A) x
      have h := dp.clm_apply df
      change HasDerivAt _ (P x (-(A (f x))) + P x (A (f x) + b • f x)) x at h
      rw [map_neg,map_add,map_smul,neg_add_cancel_left] at h
      exact h
  obtain ⟨a,ha,he⟩ := radial_const v hv hr t
  have h₀ : v 0 = u 0 := by simp [v,P]
  exact ⟨a,ha,by rw [← h₀,he,map_smul,hinv]⟩

end NonlinearBKNMorphism.ProjectiveMonodromy
