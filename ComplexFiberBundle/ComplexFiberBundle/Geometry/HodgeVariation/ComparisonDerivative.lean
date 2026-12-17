import ComplexFiberBundle.Geometry.HodgeVariation.DeRhamFiberDimension

noncomputable section
open Set Filter
open scoped Topology ContDiff
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates

namespace ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli

set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2400000

namespace Comparison

variable {D R M : Type*}
    [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
    [NormedAddCommGroup R] [NormedSpace ℝ R] [FiniteDimensional ℝ R]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]

/-- A tangent vector in the kernel is represented by a path *in* the
fiber. This uses just the local submersion property of the family. -/
theorem vertical_path {p : D → M} {x : D} (hp : ContDiffAt ℝ 1 p x)
    (hpx : p x = 0) (j : M →L[ℝ] D) (hj : ∀ z, fderiv ℝ p x (j z) = z)
    {v : D} (hv : fderiv ℝ p x v = 0) :
    ∃ γ : ℝ → D, γ 0 = x ∧ HasDerivAt γ v 0 ∧ ∀ᶠ t in 𝓝 (0:ℝ), p (γ t) = 0 := by
  let d := fderiv ℝ p x
  let a := fun z => z + j (p z - d z)
  let I := ContinuousLinearEquiv.refl ℝ D
  have h : HasStrictFDerivAt p d x :=
    hp.hasStrictFDerivAt (hp.differentiableAt one_ne_zero).hasFDerivAt one_ne_zero
  have ha : HasStrictFDerivAt a (I : D →L[ℝ] D) x := by
    have h' := j.hasStrictFDerivAt.comp x (h.sub d.hasStrictFDerivAt)
    simp only [sub_self,ContinuousLinearMap.comp_zero] at h'
    have he := (I.hasStrictFDerivAt (x := x)).add h'
    rw [add_zero] at he
    exact he
  have ea (y : D) : d (a y) = p y := by
    rw [show a y = y + j (p y - d y) from rfl,map_add,
      show d (j (p y - d y)) = _ from hj _,add_sub_cancel]
  let b := ha.toOpenPartialHomeomorph a
  have hb : x ∈ b.source := ha.mem_toOpenPartialHomeomorph_source
  let u := fun t : ℝ => a x + t • v
  have h₀ : u 0 = a x := by simp [u]
  have hu : HasDerivAt u v 0 := by
    simpa only [one_smul] using (((hasDerivAt_id' (0:ℝ)).smul_const v).const_add (a x))
  have hd : HasFDerivAt b.symm (ContinuousLinearMap.id ℝ _) (u 0) := by
    rw [h₀]
    exact ha.to_localInverse.hasFDerivAt
  have ht : u 0 ∈ b.target := h₀.symm ▸ b.map_source hb
  refine ⟨b.symm ∘ u,by rw [Function.comp_apply,h₀]; exact b.left_inv hb,
    hd.comp_hasDerivAt 0 hu,?_⟩
  filter_upwards [hu.continuousAt.eventually (b.open_target.eventually_mem ht)] with t ht
  rw [Function.comp_apply,← ea,show a (b.symm (u t)) = u t from b.right_inv ht]
  change d (a x + t • v) = 0
  rw [map_add,map_smul,show d v = 0 from hv,ea,hpx,smul_zero,zero_add]

omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ M] [FiniteDimensional ℝ R] in
/-- An identity of maps only on the distinguished fiber differentiates
on the tangent directions to that fiber. -/
theorem d_left {p : D → M} {f : D → R} {r : R → D} {x : D} {v : D}
    (hf : DifferentiableAt ℝ f x) (hr : DifferentiableAt ℝ r (f x))
    (he : ∀ᶠ z in 𝓝 x, p z = 0 → r (f z) = z)
    (hv : ∃ γ : ℝ → D, γ 0 = x ∧ HasDerivAt γ v 0 ∧ ∀ᶠ t in 𝓝 (0:ℝ), p (γ t) = 0) :
    fderiv ℝ r (f x) (fderiv ℝ f x v) = v := by
  obtain ⟨γ,h₀,hγ,hp⟩ := hv
  have ht : Tendsto γ (𝓝 0) (𝓝 x) := h₀ ▸ hγ.continuousAt.tendsto
  have h := hr.hasFDerivAt.comp x hf.hasFDerivAt
  rw [← h₀] at h
  have h' := h.comp_hasDerivAt 0 hγ
  rw [h₀] at h'
  refine (h'.congr_of_eventuallyEq ?_).unique hγ
  filter_upwards [ht.eventually he,hp] with t he' hp'
  exact (he' hp').symm

/-- Invertibility of the total derivative follows from the submersion
property of the source, a differentiable inverse on the *fixed* fiber,
and a realization of the target vertical velocities. The inverse r may
be any extension on the target chart. No regularity of the family of
inverse maps is used. -/
theorem full_derivative {p : D → M} {q : R → M} {f : D → R} {r : R → D} {x : D}
    (hf : DifferentiableAt ℝ f x) (hr : DifferentiableAt ℝ r (f x))
    (hp : ContDiffAt ℝ 1 p x) (hpx : p x = 0)
    (j : M →L[ℝ] D) (hj : ∀ z, fderiv ℝ p x (j z) = z)
    (hq : DifferentiableAt ℝ q (f x)) (hc : p =ᶠ[𝓝 x] (q ∘ f))
    (hL : ∀ᶠ z in 𝓝 x, p z = 0 → r (f z) = z)
    (hR : ∀ᶠ z in 𝓝 (f x), q z = 0 → f (r z) = z)
    (hV : ∀ w, fderiv ℝ q (f x) w = 0 →
      ∃ γ : ℝ → R, γ 0 = f x ∧ HasDerivAt γ w 0 ∧ ∀ᶠ t in 𝓝 (0:ℝ), q (γ t) = 0) :
    Function.Bijective (fderiv ℝ f x) := by
  let F := fderiv ℝ f x
  let Q := fderiv ℝ q (f x)
  have ha (z : D) : Q (F z) = fderiv ℝ p x z := by
    rw [hc.fderiv_eq, fderiv_comp x hq hf]
    rfl
  have h₀ : r (f x) = x := hL.self_of_nhds hpx
  constructor
  · intro u v h
    have hz : F (u - v) = 0 := by rw [map_sub,show F u = F v from h,sub_self]
    have hv : fderiv ℝ p x (u-v) = 0 := by rw [← ha,hz,map_zero]
    have he := d_left hf hr hL (vertical_path hp hpx j hj hv)
    rw [show fderiv ℝ f x (u-v) = 0 from hz,map_zero] at he
    exact sub_eq_zero.mp he.symm
  · intro w
    have hv : Q (w - F (j (Q w))) = 0 := by rw [map_sub,ha,hj,sub_self]
    have hf' : DifferentiableAt ℝ f (r (f x)) := h₀.symm ▸ hf
    have he := d_left hr hf' hR (hV _ hv)
    rw [h₀] at he
    refine ⟨fderiv ℝ r (f x) (w - F (j (Q w))) + j (Q w),?_⟩
    rw [map_add,he]
    exact sub_add_cancel _ _

/-- Both germs in a real-analytic inverse chart. -/
theorem real_inverse {f : D → R} {x : D} (hf : ContDiffAt ℝ ω f x)
    (hb : Function.Bijective (fderiv ℝ f x)) :
    ∃ g : R → D, ContDiffAt ℝ ω g (f x) ∧
      (∀ᶠ z in 𝓝 x, g (f z) = z) ∧ ∀ᶠ z in 𝓝 (f x), f (g z) = z := by
  let e := (LinearEquiv.ofBijective (fderiv ℝ f x).toLinearMap hb).toContinuousLinearEquiv
  have hd : HasFDerivAt f (e : D →L[ℝ] R) x := (hf.differentiableAt (by simp)).hasFDerivAt
  have ha := hf.hasStrictFDerivAt hd (by simp)
  let b := ha.toOpenPartialHomeomorph f
  refine ⟨b.symm,hf.to_localInverse hd (by simp),?_,?_⟩
  · exact b.eventually_left_inverse ha.mem_toOpenPartialHomeomorph_source
  · exact b.symm.eventually_left_inverse ha.image_mem_toOpenPartialHomeomorph_target

end Comparison
end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli
end
