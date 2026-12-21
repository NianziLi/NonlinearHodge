import NonlinearBKNMorphism.Geometry.HarmonicMetric.TwistedPeriods

/-!
# Holomorphic frame change for an arbitrary nonzero multiplier

Multiplication by the entire prefactor exp(−log ‖u‖ z) converts
the periods (u,1) to unitary periods. This equality is checked on
the full lattice, including negative powers.
-/

noncomputable section
namespace NonlinearBKNMorphism.Polarized.Jumping.Twisted

open Set Filter Topology Complex Examples DegreeChange
open scoped Manifold ContDiff
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback

variable (u : ℂ)

theorem character_int (hu : u ≠ 0) (c : ℂ) (m : ℤ) (hm : (m : ℝ) = c.re) :
    ρ u c * exp (-(Real.log ‖u‖ : ℂ) * c) * u ^ m = 1 := by
  have hu' : exp ((Real.log ‖u‖ : ℂ) + (u.arg : ℂ)*I) = u := by
    rw [exp_add,← ofReal_exp,Real.exp_log (norm_pos_iff.mpr hu),norm_mul_exp_arg_mul_I]
  have hm' : (m : ℂ) = (c.re : ℂ) := by rw [← hm,ofReal_intCast]
  have he : -I * (u.arg : ℂ) * (c.re : ℂ) + I * (Real.log ‖u‖ : ℂ) * (c.im : ℂ) +
        -(Real.log ‖u‖ : ℂ) * c =
      -((m : ℂ) * ((Real.log ‖u‖ : ℂ) + (u.arg : ℂ)*I)) := by
    rw [hm']
    calc
      _ = -I * (u.arg : ℂ) * (c.re : ℂ) + I * (Real.log ‖u‖ : ℂ) * (c.im : ℂ) +
          -(Real.log ‖u‖ : ℂ) * ((c.re : ℂ) + c.im * I) := by rw [re_add_im]
      _ = _ := by ring
  rw [ρ,← exp_add,he,exp_neg,exp_int_mul,hu',inv_mul_cancel₀ (zpow_ne_zero m hu)]

theorem character (hu : u ≠ 0) (c : ℂ) (hc : c ∈ Square.lattice) :
    ρ u c * exp (-(Real.log ‖u‖ : ℂ) * c) * u ^ ⌊c.re⌋ = 1 := by
  obtain ⟨m,hm⟩ := ((Square.lattice_iff _).mp hc).1
  exact character_int u hu c _ (by rw [← hm,Int.floor_intCast])

/-- In the original holomorphic frame the first homogeneous entry
again transforms by the given multiplier, with trivial second period. -/
theorem raw_gauge_period (hu : u ≠ 0) (c : ℂ) (hc : c ∈ Square.lattice) (z a b : ℂ) :
    raw u (z+c) (exp (-(Real.log ‖u‖ : ℂ) * (z+c)) * (u ^ ⌊c.re⌋ * a)) b =
      raw u z (exp (-(Real.log ‖u‖ : ℂ) * z) * a) b := by
  have he : exp (-(Real.log ‖u‖ : ℂ) * c) * u ^ ⌊c.re⌋ = (ρ u c)⁻¹ := by
    apply mul_left_cancel₀ (ρ_ne u c)
    rw [← mul_assoc,character u hu c hc,mul_inv_cancel₀ (ρ_ne _ _)]
  refine (congrArg (fun d => raw u (z+c) d b) ?_).trans
    (add_period u c hc z (exp (-(Real.log ‖u‖ : ℂ) * z) * a) b)
  rw [← he,mul_add,exp_add]
  ring

end NonlinearBKNMorphism.Polarized.Jumping.Twisted

