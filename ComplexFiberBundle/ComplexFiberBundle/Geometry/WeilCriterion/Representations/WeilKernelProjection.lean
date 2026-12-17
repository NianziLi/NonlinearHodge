import ComplexFiberBundle.Geometry.WeilCriterion.WeilAnalyticFactor
import ComplexFiberBundle.Geometry.WeilCriterion.Representations.WeilKernelShear
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # Analytic projections onto the generic kernel

The kernel can jump at the center. We construct a projection which is
analytic there and has exactly the prescribed image off the center.
-/

open Filter Topology

namespace NonlinearHodge.PaperGeometry.Weil.Remak

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {B : ℂ → V →L[ℂ] V} {z : ℂ}

/-- Induct upwards on the subspace already killed by the germ. Each
elimination step adds a fixed line to it. -/
private theorem kernel_projection_aux (hb : AnalyticAt ℂ B z) (U : Submodule ℂ V)
    (hU : ∀ᶠ t in 𝓝[≠] z, ∀ x ∈ U, B t x = 0) :
    ∃ P : ℂ → V →L[ℂ] V, AnalyticAt ℂ P z ∧
      ∀ᶠ t in 𝓝[≠] z, ∀ x, B t (P t x) = 0 ∧ (B t x = 0 → P t x = x) := by
  induction U using (wellFounded_gt (α := Submodule ℂ V)).induction generalizing B with
  | h U ih =>
    by_cases hn : B =ᶠ[𝓝 z] fun _ => 0
    · refine ⟨fun _ => ContinuousLinearMap.id ℂ V, analyticAt_const, ?_⟩
      filter_upwards [hn.filter_mono nhdsWithin_le_nhds] with t ht x
      exact ⟨by rw [ht]; rfl, fun _ => rfl⟩
    obtain ⟨C, hc, hcz, he⟩ := regularize_germ hb hn
    have same : ∀ᶠ t in 𝓝[≠] z, ∀ x, B t x = 0 ↔ C t x = 0 := by
      filter_upwards [he] with t ht x
      obtain ⟨a, ha, e⟩ := ht
      rw [e, ContinuousLinearMap.smul_apply, smul_eq_zero, or_iff_right ha]
    obtain ⟨u, hu⟩ : ∃ u, C z u ≠ 0 := by
      by_contra! h
      exact hcz (ContinuousLinearMap.ext h)
    have outside : u ∉ U := by
      intro h
      have hcont : ContinuousAt (fun t => C t u) z :=
        (ContinuousLinearMap.apply ℂ V u).continuous.continuousAt.comp hc.continuousAt
      obtain ⟨t, ht, ht', ht''⟩ := (hU.and (same.and
        ((hcont.eventually_ne hu).filter_mono nhdsWithin_le_nhds))).exists
      exact ht'' ((ht' u).mp (ht u h))
    obtain ⟨S, hs, hS⟩ := kernel_shear hc u hu
    have hs' := hS.filter_mono (nhdsWithin_le_nhds (s := ({z} : Set ℂ)ᶜ))
    let W := U ⊔ Submodule.span ℂ {u}
    have bigger : U < W :=
      lt_of_le_of_ne le_sup_left fun h => outside
        ((Submodule.span_singleton_le_iff_mem u U).mp (le_sup_right.trans h.ge))
    have hW : ∀ᶠ t in 𝓝[≠] z, ∀ x ∈ W, (C t * S t) x = 0 := by
      filter_upwards [hU, same, hs'] with t ht heq hst x hx
      obtain ⟨y, hy, w, hw, rfl⟩ := Submodule.mem_sup.mp hx
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hw
      have hy' := (heq y).mp (ht y hy)
      rw [ContinuousLinearMap.mul_apply, map_add, map_smul, hst.1, smul_zero,
        add_zero, hst.2 y hy', hy']
    obtain ⟨P, hp, hP⟩ := ih W bigger (hc.fun_mul hs) hW
    refine ⟨fun t => S t * P t, hs.fun_mul hp, ?_⟩
    filter_upwards [hP, same, hs'] with t ht heq hst x
    refine ⟨(heq _).mpr (ht x).1, ?_⟩
    intro hx
    have cx := (heq x).mp hx
    have sx := hst.2 x cx
    have px := (ht x).2 (by rw [ContinuousLinearMap.mul_apply, sx, cx])
    rw [ContinuousLinearMap.mul_apply, px, sx]

/-- An analytic family of projections onto the kernels on a punctured
neighborhood, extending analytically across the center. -/
theorem kernel_projection (hb : AnalyticAt ℂ B z) :
    ∃ P : ℂ → V →L[ℂ] V, AnalyticAt ℂ P z ∧
      ∀ᶠ t in 𝓝[≠] z, ∀ x, B t (P t x) = 0 ∧ (B t x = 0 → P t x = x) := by
  apply kernel_projection_aux hb ⊥
  refine Eventually.of_forall fun t x hx => ?_
  change x = 0 at hx
  rw [hx, map_zero]

end NonlinearHodge.PaperGeometry.Weil.Remak
