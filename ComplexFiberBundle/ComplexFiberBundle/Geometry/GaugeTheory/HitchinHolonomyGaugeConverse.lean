import ComplexFiberBundle.Geometry.Hitchin.Variation.HitchinAnalyticHolonomy

/-! # The infinitesimal gauge equation on a framed loop -/

noncomputable section

open Filter Set
open scoped Topology

namespace NonlinearHodge.PaperGeometry.RelativeHolonomy

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

private def rescaleTime (s t : Time) : Time :=
  ⟨s.val * t.val, mul_nonneg s.property.1 t.property.1,
    mul_le_one₀ s.property.2 t.property.1 t.property.2⟩

private def rescale (u : C(Time,A)) (s : Time) : C(Time,A) :=
  ⟨fun t => u (rescaleTime s t), u.continuous.comp
    ((continuous_const.mul continuous_subtype_val).subtype_mk _)⟩

omit [NormedAlgebra ℝ A] [CompleteSpace A] in
private theorem extend_rescale (u : C(Time,A)) (s : Time)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    extend (rescale u s) t = extend u (s.val * t) := by
  calc
    extend (rescale u s) t = rescale u s (⟨t,ht⟩ : Time) := extend_coe (rescale u s) ⟨t,ht⟩
    _ = u (rescaleTime s (⟨t,ht⟩ : Time)) := rfl
    _ = extend u (s.val * t) := (extend_coe u (rescaleTime s ⟨t,ht⟩)).symm

/-- The normalized transport is invertible at every time, by applying
reversal on the rescaled initial segment. -/
theorem isUnit_solution_apply (a : C(Time,A)) (s : Time) : IsUnit (solution a s) := by
  by_cases h0 : s.val = 0
  · have hs : s = zeroTime := Subtype.ext h0
    rw [hs, solution_initial]
    exact isUnit_one
  have hs : 0 < s.val := lt_of_le_of_ne s.property.1 (fun he => h0 he.symm)
  let b := s.val • rescale a s
  let u := rescale (solution a) s
  have start : rescaleTime s zeroTime = zeroTime := Subtype.ext (by simp [rescaleTime,zeroTime])
  have initial : u zeroTime = 1 := by
    change solution a (rescaleTime s zeroTime) = 1
    rw [start,solution_initial]
  have ode (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
      HasDerivAt (extend u) (extend b t * extend u t) t := by
    have ht' : s.val * t ∈ Ioo (0 : ℝ) 1 :=
      ⟨mul_pos hs ht.1, (mul_lt_mul_of_pos_left ht.2 hs).trans_le (by simpa using s.property.2)⟩
    have dt : HasDerivAt (fun q : ℝ => s.val * q) s.val t := by
      simpa using (hasDerivAt_id t).const_mul s.val
    have d0 := (solution_hasDerivAt a ht').scomp t dt
    have near : extend u =ᶠ[𝓝 t] (extend (solution a) ∘ fun q => s.val * q) := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with q hq
      exact extend_rescale (solution a) s (Ioo_subset_Icc_self hq)
    apply (d0.congr_of_eventuallyEq near).congr_deriv
    change s.val • (extend a (s.val * t) * extend (solution a) (s.val * t)) =
      (s.val • extend (rescale a s) t) * extend (rescale (solution a) s) t
    rw [extend_rescale a s (Ioo_subset_Icc_self ht), extend_rescale (solution a) s (Ioo_subset_Icc_self ht),
      smul_mul_assoc]
  have same := solution_eq_of_ode b u initial ode
  have finish : rescaleTime s endTime = s := Subtype.ext (by simp [rescaleTime,endTime])
  have eq := DFunLike.congr_fun same endTime
  change solution a (rescaleTime s endTime) = solution b endTime at eq
  rw [finish] at eq
  rw [eq]
  exact isUnit_solution_endTime b


/-- The inverse fundamental solution as a continuous matrix family. -/
def inverseSolution (a : C(Time,A)) : C(Time,A) :=
  ⟨fun t => Ring.inverse (solution a t), continuous_iff_continuousAt.mpr fun t => by
    have h := analyticAt_inverse (𝕜 := ℝ) (isUnit_solution_apply a t).unit
    have hh : ContinuousAt (Ring.inverse : A → A) (solution a t) :=
      (isUnit_solution_apply a t).unit_spec ▸ h.continuousAt
    exact hh.comp (solution a).continuous.continuousAt⟩

theorem inverseSolution_hasDerivAt (a : C(Time,A))
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (extend (inverseSolution a))
      (-(extend (inverseSolution a) t * extend a t)) t := by
  let u := extend (solution a) t
  let v := Ring.inverse u
  have unit : IsUnit u := isUnit_solution_apply a (Set.projIcc 0 1 zero_le_one t)
  have dInv : HasFDerivAt (Ring.inverse : A → A)
      (-(ContinuousLinearMap.mulLeftRight ℝ A v v)) u := by
    have h := hasFDerivAt_ringInverse (𝕜 := ℝ) unit.unit
    have eq : (↑unit.unit⁻¹ : A) = v := by
      exact (Ring.inverse_unit unit.unit).symm.trans (congrArg Ring.inverse unit.unit_spec)
    rw [eq, unit.unit_spec] at h
    exact h
  have d := dInv.comp_hasDerivAt t (solution_hasDerivAt a ht)
  have h : u * v = 1 := Ring.mul_inverse_cancel u unit
  apply d.congr_deriv
  change -((v * (extend a t * u)) * v) = -(v * extend a t)
  simp only [mul_assoc,h,mul_one]

/-- For a closed framed interval the endpoint commutator criterion is
also sufficient to construct the periodic infinitesimal gauge.
Its value at the initial endpoint may be prescribed. -/
theorem solutionVariation_endpoint_commutator_iff (a h : C(Time,A)) (q : A) :
    solutionVariation a h endTime = q * solution a endTime - solution a endTime * q ↔
      ∃ z : C(Time,A), z zeroTime = q ∧ z endTime = q ∧
        ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt (extend z)
          (extend h t + extend a t * extend z t - extend z t * extend a t) t := by
  constructor
  · intro endpoint
    let u := solution a
    let v := solutionVariation a h
    let inv := inverseSolution a
    let z := (v + u * ContinuousMap.const Time q) * inv
    refine ⟨z,?_,?_,?_⟩
    · change (v zeroTime + u zeroTime * q) * Ring.inverse (u zeroTime) = q
      rw [solutionVariation_initial, solution_initial]
      simp
    · change (v endTime + u endTime * q) * Ring.inverse (u endTime) = q
      change v endTime = q * u endTime - u endTime * q at endpoint
      rw [endpoint, sub_add_cancel, mul_assoc, Ring.mul_inverse_cancel _ (isUnit_solution_endTime a), mul_one]
    · intro t ht
      have dv := solutionVariation_hasDerivAt a h ht
      have du := solution_hasDerivAt a ht
      have di := inverseSolution_hasDerivAt a ht
      have d := (dv.add (du.mul (hasDerivAt_const t q))).mul di
      apply d.congr_deriv
      let Aₜ := extend a t
      let Hₜ := extend h t
      let Uₜ := extend u t
      let Vₜ := extend v t
      let Iₜ := extend inv t
      have right : Uₜ * Iₜ = 1 := Ring.mul_inverse_cancel _ (isUnit_solution_apply a _)
      change ((Aₜ * Vₜ + Hₜ * Uₜ) + (Aₜ * Uₜ * q + Uₜ * 0)) * Iₜ +
        (Vₜ + Uₜ * q) * -(Iₜ * Aₜ) =
        Hₜ + Aₜ * ((Vₜ + Uₜ * q) * Iₜ) - ((Vₜ + Uₜ * q) * Iₜ) * Aₜ
      calc
        _ = Hₜ * (Uₜ * Iₜ) + Aₜ * ((Vₜ + Uₜ * q) * Iₜ) -
            ((Vₜ + Uₜ * q) * Iₜ) * Aₜ := by noncomm_ring
        _ = _ := by rw [right,mul_one]
  · rintro ⟨z,h0,h1,gauge⟩
    have eq := DFunLike.congr_fun (solutionVariation_eq_gauge a h z gauge) endTime
    change solutionVariation a h endTime = z endTime * solution a endTime -
      solution a endTime * z zeroTime at eq
    simpa only [h0,h1] using eq

end NonlinearHodge.PaperGeometry.RelativeHolonomy
