import Mathlib

namespace ComplexFiberBundle.Geometry.FlatBundles.PuncturedPlaneMonodromy

open Set

/-- The negative translation parameters contain nonzero real numbers arbitrarily
close to zero. They therefore determine an entire function uniquely. -/
theorem zero_of_translates {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (h : ∀ m n : ℤ, f (-((m : ℂ) + (n : ℂ) * (↑(Real.sqrt 2) : ℂ))) = 0)
    (w : ℂ) : f w = 0 := by
  have hd : Dense (AddSubgroup.closure {Real.sqrt 2, 1} : Set ℝ) :=
    dense_addSubgroupClosure_pair_iff.mpr (by simpa using irrational_sqrt_two)
  have ha : AnalyticOnNhd ℂ f univ := fun z _ => hf.analyticAt z
  refine ha.eqOn_zero_of_preconnected_of_mem_closure isPreconnected_univ
    (mem_univ (0 : ℂ)) ?_ (mem_univ w)
  refine Metric.mem_closure_iff.mpr ?_
  intro ε hε
  obtain ⟨x, hx, hpos, hlt⟩ := hd.exists_between hε
  refine ⟨-(x : ℂ), ⟨?_, ?_⟩, ?_⟩
  · change f (-(x : ℂ)) = 0
    obtain ⟨n, m, rfl⟩ := AddSubgroup.mem_closure_pair.mp hx
    simpa only [zsmul_eq_mul, mul_one, Complex.ofReal_add, Complex.ofReal_mul,
      Complex.ofReal_intCast, add_comm] using h m n
  · simpa using hpos.ne'
  · simpa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos] using hlt

end ComplexFiberBundle.Geometry.FlatBundles.PuncturedPlaneMonodromy
