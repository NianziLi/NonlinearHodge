import ComplexFiberBundle.Geometry.Mabuchi.BergmanPlaneJet
import ComplexFiberBundle.Geometry.Mabuchi.RegularizedMax

noncomputable section
open Set Filter Topology
open scoped ContDiff
open ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic

namespace ComplexFiberBundle.Geometry.Mabuchi.Bergman
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

/-- A smooth maximum at unit scale, with no smoothing outside the
closed unit band around the diagonal. -/
def regularMax (x : ℝ × ℝ) := smoothMax 1 x.1 x.2

theorem regularMax_smooth : ContDiff ℝ ∞ regularMax := smoothMax_smooth 1

theorem regularMax_mono : Monotone regularMax :=
  fun _ _ h => smoothMax_mono zero_lt_one h.1 h.2

theorem regularMax_convex : ConvexOn ℝ univ regularMax := by
  refine ⟨convex_univ,?_⟩
  rintro ⟨x,y⟩ _ ⟨z,w⟩ _ a b ha hb hab
  have h := (chi_convex zero_lt_one).2 (mem_univ (y-x)) (mem_univ (w-z)) ha hb hab
  simp only [smul_eq_mul] at h
  change a*x + b*z + chi 1 (a*y + b*w - (a*x + b*z)) ≤
    a * (x + chi 1 (y-x)) + b * (z + chi 1 (w-z))
  rw [show a*y + b*w - (a*x + b*z) = a*(y-x) + b*(w-z) by ring]
  linarith

theorem regularMax_bound (x y : ℝ) :
    max x y ≤ regularMax (x,y) ∧ regularMax (x,y) ≤ max x y + 1 :=
  smoothMax_bound zero_lt_one x y

theorem regularMax_left {x y : ℝ} (h : y + 1 ≤ x) : regularMax (x,y) = x :=
  smoothMax_left zero_lt_one h

theorem regularMax_right {x y : ℝ} (h : x + 1 ≤ y) : regularMax (x,y) = y :=
  smoothMax_right zero_lt_one h

theorem regularMax_eq {x y : ℝ} (h : 1 ≤ |x-y|) : regularMax (x,y) = max x y := by
  rcases le_abs.mp h with h|h
  · rw [regularMax_left (by linarith),max_eq_left (by linarith)]
  · rw [regularMax_right (by linarith),max_eq_right (by linarith)]

namespace Plane

variable {u : ℂ → ℝ} {v : ℂ} {a b : ℝ}

private theorem dscalar {t : ℂ} {F : ℝ → ℝ}
    (h : DifferentiableAt ℝ u t) (hF : DifferentiableAt ℝ F (u t)) :
    d v (F ∘ u) t = deriv F (u t) * d v u t := by
  rw [d,d,fderiv_comp t hF h,ContinuousLinearMap.comp_apply,fderiv_eq_smul_deriv,
    smul_eq_mul,mul_comm]

/-- Scalar chain rule for a directional jet at the center of the parameter disk. -/
theorem Jet.scalar (p : Jet v u a b) {F : ℝ → ℝ} (hF : ContDiff ℝ ∞ F) :
    Jet v (F ∘ u) (deriv F (u 0) * a)
      (deriv F (u 0) * b + deriv (deriv F) (u 0) * a^2) := by
  have hd := hF.differentiable (by simp)
  have hd' := (((contDiff_succ_iff_deriv (n := 1)).mp (hF.of_le (by simp))).2.2.differentiable
    one_ne_zero)
  have he : d v (F ∘ u) =ᶠ[𝓝 (0:ℂ)] fun t => (deriv F ∘ u) t * d v u t := by
    filter_upwards [near p.smooth] with t h using dscalar h (hd _)
  refine ⟨(hF.of_le (by simp)).contDiffAt.comp _ p.smooth,?_,?_⟩
  · rw [he.eq_of_nhds,p.first,Function.comp_apply]
  · have h := (near p.smooth).self_of_nhds
    rw [dcongr he,dmul ((hd' _).comp 0 h) (diff p.smooth v),dscalar h (hd' _),
      p.first,p.second,Function.comp_apply]
    ring

end Plane

open Plane

/-- The second derivative of the convex positive part gives a nonnegative
sum of squares. The other terms are a convex combination of Levi forms. -/
theorem regularMax_levi {f g : ℂ → ℝ}
    (hf : ContDiffAt ℝ 2 f 0) (hg : ContDiffAt ℝ 2 g 0)
    (hf' : 0 ≤ leviT f 0) (hg' : 0 ≤ leviT g 0) :
    ContDiffAt ℝ 2 (fun t => regularMax (f t,g t)) 0 ∧
      0 ≤ leviT (fun t => regularMax (f t,g t)) 0 := by
  have h (v : ℂ) := (jet hf v).add (((jet hg v).sub (jet hf v)).scalar (chi_smooth 1))
  refine ⟨(h 1).smooth,?_⟩
  let α := deriv (chi 1) (g 0 - f 0)
  let β := deriv (deriv (chi 1)) (g 0 - f 0)
  have ha : α ∈ Icc (0:ℝ) 1 := chi_deriv_mem _ _
  have hb : 0 ≤ β := chi_second_nonneg zero_lt_one _
  have hs : 0 ≤ (1-α) * leviT f 0 + α * leviT g 0 +
      β * ((d 1 g 0 - d 1 f 0)^2 + (d Complex.I g 0 - d Complex.I f 0)^2) / 4 :=
    add_nonneg (add_nonneg (mul_nonneg (sub_nonneg.mpr ha.2) hf') (mul_nonneg ha.1 hg'))
      (div_nonneg (mul_nonneg hb (add_nonneg (sq_nonneg _) (sq_nonneg _))) (by norm_num))
  refine hs.trans_eq ?_
  rw [levi (jet hf 1) (jet hf Complex.I),levi (jet hg 1) (jet hg Complex.I)]
  refine Eq.trans ?_ (levi (h 1) (h Complex.I)).symm
  dsimp only [α,β]
  ring

/-- Existence of a regularized maximum preserving nonnegative Levi
forms for twice continuously differentiable tests. -/
theorem exists_regularMax :
    ∃ m : ℝ × ℝ → ℝ, ContDiff ℝ ∞ m ∧ ConvexOn ℝ univ m ∧ Monotone m ∧
      (∀ x y : ℝ, max x y ≤ m (x,y) ∧ m (x,y) ≤ max x y + 1) ∧
      (∀ x y : ℝ, y + 1 ≤ x → m (x,y) = x) ∧
      (∀ x y : ℝ, x + 1 ≤ y → m (x,y) = y) ∧
      ∀ f g : ℂ → ℝ, ContDiffAt ℝ 2 f 0 → ContDiffAt ℝ 2 g 0 →
        0 ≤ leviT f 0 → 0 ≤ leviT g 0 →
        ContDiffAt ℝ 2 (fun t => m (f t,g t)) 0 ∧ 0 ≤ leviT (fun t => m (f t,g t)) 0 :=
  ⟨regularMax,regularMax_smooth,regularMax_convex,regularMax_mono,regularMax_bound,
    fun _ _ => regularMax_left,fun _ _ => regularMax_right,fun _ _ => regularMax_levi⟩

end ComplexFiberBundle.Geometry.Mabuchi.Bergman
end
