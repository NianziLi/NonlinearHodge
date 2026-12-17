import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Complex.Basic

/-! # A holomorphic projection fixing the kernel of a family of operators -/

noncomputable section

open Filter Topology

namespace NonlinearHodge.PaperGeometry.Weil.Remak

/-- A direction transverse to the kernel at one point can be projected
out on a neighborhood by a holomorphic family fixing all nearby kernels.
No constant rank is required. -/
theorem kernel_shear {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {C : ℂ → V →L[ℂ] V} {z : ℂ} (hc : AnalyticAt ℂ C z) (u : V) (hu : C z u ≠ 0) :
    ∃ S : ℂ → V →L[ℂ] V, AnalyticAt ℂ S z ∧ ∀ᶠ t in 𝓝 z,
      (S t u = 0) ∧ ∀ x, C t x = 0 → S t x = x := by
  obtain ⟨φ,_,hφ⟩ := exists_dual_vector ℂ (C z u) (norm_ne_zero_iff.mpr hu)
  let c := φ.comp (ContinuousLinearMap.apply ℂ V u)
  let P := (ContinuousLinearMap.toSpanSingleton ℂ u).comp φ
  let Q := ContinuousLinearMap.compL ℂ V V V P
  have hd : AnalyticAt ℂ (fun t => c (C t)) z := (c.analyticAt _).comp hc
  have hn : c (C z) ≠ 0 := by
    change φ (C z u) ≠ 0
    rw [hφ]
    exact Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hu)
  refine ⟨fun t => ContinuousLinearMap.id ℂ V - (c (C t))⁻¹ • Q (C t),
    analyticAt_const.sub ((hd.inv hn).smul ((Q.analyticAt _).comp hc)), ?_⟩
  filter_upwards [hd.continuousAt.eventually_ne hn] with t ht
  constructor
  · change u - (c (C t))⁻¹ • (c (C t) • u) = 0
    rw [inv_smul_smul₀ ht, sub_self]
  · intro x hx
    change x - (c (C t))⁻¹ • (φ (C t x) • u) = x
    rw [hx, map_zero, zero_smul, smul_zero, sub_zero]

end NonlinearHodge.PaperGeometry.Weil.Remak
