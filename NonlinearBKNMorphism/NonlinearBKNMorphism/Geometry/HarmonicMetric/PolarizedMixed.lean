import NonlinearBKNMorphism.Geometry.HarmonicMetric.LeviHorizontal
import NonlinearBKNMorphism.Geometry.Correspondence.LineLogMetric

/-!
# Mixed Levi curvature of an invariant family of line metrics

After subtracting the logarithmic norm of a holomorphic multiplier,
the difference between the weights at any two nearby fiber points is
constant along the reduction. It suffices to test this invariance on
two curves with tangent directions v and iv.
-/

noncomputable section
namespace NonlinearBKNMorphism.Polarized

open Filter Subfibrations ProjectiveMonodromy
open scoped ContDiff Topology

variable {T E : Type*}
    [NormedAddCommGroup T] [NormedSpace ℝ T] [NormedSpace ℂ T] [IsScalarTower ℝ ℂ T]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]

/-- An admissible tangent is realized by an actual curve in the
reduction. The reduction need not be open or a complex submanifold. -/
def Through (U : Set T) (p v : T) : Prop :=
  ∃ c : ℝ → T, c 0 = p ∧ HasDerivAt c v 0 ∧ ∀ᶠ t in 𝓝 (0 : ℝ), c t ∈ U

omit [NormedSpace ℂ T] [IsScalarTower ℝ ℂ T] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] in
private theorem derivative_fixed {U : Set T} {p v : T} {y y₀ : E}
    {g : T × E → ℝ} (h : Through U p v)
    (h₀ : DifferentiableAt ℝ g (p,y₀)) (hy : DifferentiableAt ℝ g (p,y))
    (he : ∀ᶠ r in 𝓝 p, r ∈ U → g (r,y) - g (r,y₀) = g (p,y) - g (p,y₀)) :
    fderiv ℝ g (p,y) (v,0) = fderiv ℝ g (p,y₀) (v,0) := by
  obtain ⟨c,rfl,hc,hm⟩ := h
  have hd (z : E) (hz : DifferentiableAt ℝ g (c 0,z)) :
      HasDerivAt (fun t => g (c t,z)) (fderiv ℝ g (c 0,z) (v,0)) 0 :=
    hz.hasFDerivAt.comp_hasDerivAt 0 (hc.prodMk (hasDerivAt_const _ _))
  have he' : (fun t => g (c t,y) - g (c t,y₀)) =ᶠ[𝓝 (0 : ℝ)]
      fun _ => g (c 0,y) - g (c 0,y₀) := by
    filter_upwards [hm,hc.continuousAt.eventually he] with t ht ht' using ht' ht
  exact sub_eq_zero.mp (((hd y hy).sub (hd y₀ h₀)).unique
    ((hasDerivAt_const _ _).congr_of_eventuallyEq he'))

/-- A holomorphic scalar change of the frame contributes no mixed
curvature to directions tangent to the reduction together with their
complex rotations. -/
theorem mixed_of_reduction {U : Set T} {p v : T} {y₀ : E}
    {k : T × E → ℝ} {a : T × E → ℂ}
    (hk : ContDiffAt ℝ ∞ k (p,y₀)) (ha : ContDiffAt ℂ ∞ a (p,y₀)) (hn : a (p,y₀) ≠ 0)
    (hv : Through U p v) (hi : Through U p (Complex.I • v))
    (he : ∀ᶠ y in 𝓝 y₀, ∀ᶠ r in 𝓝 p, r ∈ U →
      (k (r,y) - Real.log (‖a (r,y)‖^2)) - (k (r,y₀) - Real.log (‖a (r,y₀)‖^2)) =
        (k (p,y) - Real.log (‖a (p,y)‖^2)) - (k (p,y₀) - Real.log (‖a (p,y₀)‖^2)))
    (w : E) : levi k (p,y₀) ![(v,0),(0,w)] = 0 := by
  let g := fun z => k z - Real.log (‖a z‖ ^ 2)
  let X : E → T × E := fun _ => (v,0)
  let q₀ := lineForm g (p,y₀) (v,0)
  let q : E → ℂ := fun y => 2 * (q₀ + fderiv ℂ a (p,y) (v,0) / a (p,y))
  have hg : ContDiffAt ℝ ∞ g (p,y₀) := hk.sub (((ha.restrict_scalars ℝ).norm_sq ℂ).log
    (pow_ne_zero _ (norm_ne_zero_iff.mpr hn)))
  have ht : DifferentiableAt ℂ (fun y => (p,y)) y₀ :=
    (differentiableAt_const (c := p)).prodMk differentiableAt_id
  have hq : DifferentiableAt ℂ q y₀ := by
    have hd := ((ha.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).comp y₀ ht
    have hh := (ha.differentiableAt (by simp)).comp y₀ ht
    have hb : DifferentiableAt ℂ (fun y : E => fderiv ℂ a (p,y) (v,0)) y₀ :=
      hd.clm_apply (differentiableAt_const (c := (v,(0:E))))
    have hne : (a ∘ Prod.mk p) y₀ ≠ 0 := hn
    unfold q
    simp only [div_eq_mul_inv]
    exact (differentiableAt_const (c := (2:ℂ))).mul ((differentiableAt_const (c := q₀)).add
      (hb.mul (hh.inv hne)))
  have hd : ∀ᶠ y in 𝓝 y₀, q y = 2 * lineForm k (p,y) (v,0) := by
    filter_upwards [he,ht.continuousAt.eventually
      ((hg.of_le (m := 1) (by simp)).eventually (by simp)),
      ht.continuousAt.eventually ((ha.of_le (m := 1) (by simp)).eventually (by simp)),
      ht.continuousAt.eventually (ha.continuousAt.eventually_ne hn)] with y he hy ha' hne
    have h₀ := hg.differentiableAt (by simp)
    have h₁ := hy.differentiableAt (by simp)
    have hh : lineForm g (p,y) (v,0) = q₀ := by
      unfold q₀
      rw [lineForm_apply,lineForm_apply,show Complex.I • ((v,0) : T × E) =
        (Complex.I • v,0) by simp,derivative_fixed hv h₀ h₁ he,
        derivative_fixed hi h₀ h₁ he]
    have h' : ∀ᶠ z in 𝓝 (p,y), k z = g z + Real.log (‖a z‖^2) :=
      Eventually.of_forall fun _ => (sub_add_cancel _ _).symm
    rw [lineForm_change h₁ (ha'.differentiableAt (by simp)) hne h',hh]
  apply HarmonicMetric.VerticalDet.mixed_levi_zero hk
    (show DifferentiableAt ℂ X y₀ from differentiableAt_const (c := (v,0))) hq
  · filter_upwards [hd] with y hy
    simp [hy,Complex.mul_re,lineForm_re,X]
    ring
  · filter_upwards [hd] with y hy
    simp [hy,Complex.mul_im,lineForm_im,X]
    ring

end NonlinearBKNMorphism.Polarized
