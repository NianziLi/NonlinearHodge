import ComplexFiberBundle.Geometry.Hitchin.Variation.HitchinAnalyticHolonomy
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! # Parallel transport around a flat square -/

noncomputable section

open Filter Set
open scoped Topology ContDiff

namespace NonlinearHodge.PaperGeometry.RelativeHolonomy

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

/-- For a flat matrix connection on a square, differentiating horizontal
transport in the transverse parameter gives only its boundary terms.
Here the coefficients have the sign used in the transport ODE. -/
theorem hasDerivAt_transport_of_flat_square
    {a : ℝ → C(Time,A)} {s : ℝ} {h b : C(Time,A)}
    (horizontal : HasDerivAt a h s)
    (flat : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt (extend b)
      (extend h t + extend (a s) t * extend b t - extend b t * extend (a s) t) t) :
    HasDerivAt (fun r => solution (a r) endTime)
      (b endTime * solution (a s) endTime - solution (a s) endTime * b zeroTime) s := by
  have d := (hasFDerivAt_transport (a s)).comp_hasDerivAt s horizontal
  change HasDerivAt _ (solutionVariation (a s) h endTime) s at d
  rw [solutionVariation_eq_gauge (a s) h b flat] at d
  exact d

/-- The two transports from the lower-left to the upper-right corner
of a flat square agree. The sides need not be constant paths. -/
theorem transport_boundary_of_flat_square
    (a : ℝ → C(Time,A)) (b h : ℝ → C(Time,A))
    (aContinuous : ContinuousOn a (Icc (0 : ℝ) 1))
    (bContinuous : ContinuousOn b (Icc (0 : ℝ) 1))
    (horizontal : ∀ s ∈ Ioo (0 : ℝ) 1, HasDerivAt a (h s) s)
    (flat : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (extend (b s))
        (extend (h s) t + extend (a s) t * extend (b s) t -
          extend (b s) t * extend (a s) t) t) :
    let side (t : Time) : C(Time,A) :=
      ⟨fun s => b s.val t, (continuous_eval_const t).comp bContinuous.restrict⟩
    solution (a 1) endTime * solution (side zeroTime) endTime =
      solution (side endTime) endTime * solution (a 0) endTime := by
  dsimp only
  let side (t : Time) : C(Time,A) :=
    ⟨fun s => b s.val t, (continuous_eval_const t).comp bContinuous.restrict⟩
  change solution (a 1) endTime * solution (side zeroTime) endTime =
    solution (side endTime) endTime * solution (a 0) endTime
  let u : C(Time,A) := ⟨fun s => solution (a s.val) endTime,
    (continuous_eval_const endTime).comp
      ((continuous_iff_continuousAt.mpr fun x => (analyticAt_solution x).continuousAt).comp
        aContinuous.restrict)⟩
  let w := u * solution (side zeroTime)
  have ode (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) 1) :
      HasDerivAt (extend w) (extend (side endTime) s * extend w s) s := by
    have hu := hasDerivAt_transport_of_flat_square (horizontal s hs) (flat s hs)
    have same : extend u =ᶠ[𝓝 s] fun r => solution (a r) endTime := by
      filter_upwards [isOpen_Ioo.mem_nhds hs] with r hr
      exact extend_coe u ⟨r,Ioo_subset_Icc_self hr⟩
    have hd := (hu.congr_of_eventuallyEq same).mul (solution_hasDerivAt (side zeroTime) hs)
    refine hd.congr_deriv ?_
    have hs' : s ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hs
    have value : extend u s = solution (a s) endTime := extend_coe u ⟨s,hs'⟩
    rw [← value]
    change _ = extend (side endTime) s * (extend u s * extend (solution (side zeroTime)) s)
    rw [extend_coe (side zeroTime) ⟨s,hs'⟩, extend_coe (side endTime) ⟨s,hs'⟩]
    change (b s endTime * extend u s - extend u s * b s zeroTime) *
        extend (solution (side zeroTime)) s +
          extend u s * (b s zeroTime * extend (solution (side zeroTime)) s) = _
    noncomm_ring
  have eq := DFunLike.congr_fun (eq_solution_mul_initial_of_ode (side endTime) w ode) endTime
  change solution (a 1) endTime * solution (side zeroTime) endTime =
    solution (side endTime) endTime * (solution (a 0) endTime * solution (side zeroTime) zeroTime) at eq
  simpa only [solution_initial, mul_one] using eq

end NonlinearHodge.PaperGeometry.RelativeHolonomy
