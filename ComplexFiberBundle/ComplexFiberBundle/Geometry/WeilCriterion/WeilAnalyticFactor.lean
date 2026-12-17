import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.Basic

/-! # Removing the common zero of a vector-valued holomorphic germ -/

open Filter
open scoped Topology

namespace NonlinearHodge.PaperGeometry.Weil.Remak

/-- After division by its vanishing factor, a nonzero analytic germ gives
a nonvanishing local generator of the same line on a punctured disk. -/
theorem regularize_germ {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {b : ℂ → V} {z : ℂ} (hb : AnalyticAt ℂ b z) (hn : ¬ b =ᶠ[𝓝 z] fun _ => 0) :
    ∃ c : ℂ → V, AnalyticAt ℂ c z ∧ c z ≠ 0 ∧
      ∀ᶠ t in 𝓝[≠] z, ∃ a : ℂ, a ≠ 0 ∧ b t = a • c t := by
  obtain ⟨n, c, hc, nz, eq⟩ := hb.exists_eventuallyEq_pow_smul_nonzero_iff.mpr hn
  refine ⟨c, hc, nz, eventually_nhdsWithin_iff.mpr ?_⟩
  filter_upwards [eq] with t ht htz
  exact ⟨(t - z) ^ n, pow_ne_zero _ (sub_ne_zero.mpr htz), ht⟩

end NonlinearHodge.PaperGeometry.Weil.Remak
