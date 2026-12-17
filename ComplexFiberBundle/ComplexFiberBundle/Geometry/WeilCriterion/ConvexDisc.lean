import ComplexFiberBundle.Geometry.WeilCriterion.HodgeCoverProjection
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
noncomputable section
open Set Filter Topology Metric
open scoped Manifold ComplexConjugate
namespace ComplexFiberBundle.Geometry.WeilCriterion
set_option maxHeartbeats 2400000

/-- Along a chord the second derivative of the squared modulus has
a positive metric term and a correction bounded by |f| |f''|. -/
private theorem chord (f : ℂ → ℂ) (x v : ℂ) (t : ℝ)
    (h : ∀ᶠ z in 𝓝 (x + t • v), DifferentiableAt ℂ f z)
    (hp : DifferentiableAt ℂ (deriv f) (x + t • v))
    (small : ‖f (x + t • v)‖ * ‖deriv (deriv f) (x + t • v)‖ ≤
      ‖deriv f (x + t • v)‖ ^ 2) :
    let g := fun r : ℝ => ‖f (x + r • v)‖ ^ 2
    DifferentiableAt ℝ g t ∧ DifferentiableAt ℝ (deriv g) t ∧ 0 ≤ deriv (deriv g) t := by
  let z : ℝ → ℂ := fun r => x + r • v
  let a : ℝ → ℂ := f ∘ z
  let b : ℝ → ℂ := fun r => deriv f (z r) * v
  let c := deriv (deriv f) (z t) * v * v
  have hd (r : ℝ) : HasDerivAt z v r := by
    simpa only [one_smul] using (((hasDerivAt_id' r).smul_const v).const_add x)
  have ha (r : ℝ) (hr : DifferentiableAt ℂ f (z r)) : HasDerivAt a (b r) r :=
    hr.hasDerivAt.comp r (hd r)
  have hb : HasDerivAt b c t := by
    have h1 : HasDerivAt (deriv f) (deriv (deriv f) (z t)) (z t) := hp.hasDerivAt
    exact (h1.comp t (hd t)).mul_const v
  have ha₀ := ha t h.self_of_nhds
  let g := fun r => ‖a r‖ ^ 2
  have hg : deriv g =ᶠ[𝓝 t] fun r => 2 * inner ℝ (a r) (b r) := by
    filter_upwards [(hd t).continuousAt.eventually h] with r hr
    exact (ha r hr).norm_sq.deriv
  have hg' : HasDerivAt (deriv g)
      (2 * (inner ℝ (a t) c + inner ℝ (b t) (b t))) t :=
    ((ha₀.inner ℝ hb).const_mul 2).congr_of_eventuallyEq hg
  refine ⟨ha₀.norm_sq.differentiableAt,hg'.differentiableAt,?_⟩
  change 0 ≤ deriv (deriv g) t
  rw [hg'.deriv,real_inner_self_eq_norm_sq]
  have hbound : ‖a t‖ * ‖c‖ ≤ ‖b t‖ ^ 2 := by
    dsimp only [a,b,c,Function.comp_apply]
    rw [norm_mul,norm_mul,norm_mul,mul_pow]
    calc
      _ = ‖f (z t)‖ * ‖deriv (deriv f) (z t)‖ * ‖v‖ ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right small (sq_nonneg _)
  have hlow := (norm_inner_le_norm (𝕜 := ℝ) (a t) c).trans hbound
  rw [Real.norm_eq_abs] at hlow
  linarith [(abs_le.mp hlow).1]

theorem convex_norm_square {U : Set ℂ} (o : IsOpen U) (u : Convex ℝ U)
    (f : ℂ → ℂ) (hf : DifferentiableOn ℂ f U)
    (small : ∀ z ∈ U, ‖f z‖ * ‖deriv (deriv f) z‖ ≤ ‖deriv f z‖ ^ 2) :
    ConvexOn ℝ U (fun z => ‖f z‖ ^ 2) := by
  refine ⟨u,?_⟩
  intro x hx y hy a b ha hb hab
  let v := y - x
  let g := fun r : ℝ => ‖f (x + r • v)‖ ^ 2
  have H (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      DifferentiableAt ℝ g t ∧ DifferentiableAt ℝ (deriv g) t ∧ 0 ≤ deriv (deriv g) t := by
    have hmem : x + t • v ∈ U := by
      have hu := u hx hy (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
      rw [sub_smul,one_smul] at hu
      rw [show x + t • v = x - t • x + t • y by dsimp only [v]; rw [smul_sub]; abel]
      exact hu
    apply chord f x v t _ ((hf.deriv o).differentiableAt (o.mem_nhds hmem)) (small _ hmem)
    filter_upwards [o.mem_nhds hmem] with z hz
    exact hf.differentiableAt (o.mem_nhds hz)
  have cv : ConvexOn ℝ (Icc (0 : ℝ) 1) g :=
    convexOn_of_deriv2_nonneg' (convex_Icc _ _)
      (fun t ht => (H t ht).1.differentiableWithinAt)
      (fun t ht => (H t ht).2.1.differentiableWithinAt)
      (fun t ht => (H t ht).2.2)
  have mid : x + b • v = a • x + b • y := by
    rw [show a = 1-b by linarith,sub_smul,one_smul]
    dsimp only [v]
    rw [smul_sub]
    abel
  simpa only [g,smul_zero,smul_eq_mul,mul_zero,mul_one,zero_add,zero_smul,add_zero,one_smul,mid,show x + v = y by dsimp only [v]; abel] using
    cv.2 (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) ha hb hab

theorem near_zero_convex {f : ℂ → ℂ} {z : ℂ}
    {U : Set ℂ} (o : IsOpen U) (h : z ∈ U) (hf : DifferentiableOn ℂ f U)
    (zero : f z = 0) (reg : deriv f z ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ ball z r ⊆ U ∧ ConvexOn ℝ (ball z r) (fun w => ‖f w‖ ^ 2) := by
  have hc := (hf.differentiableAt (o.mem_nhds h)).continuousAt
  have h₁ := ((hf.deriv o).differentiableAt (o.mem_nhds h)).continuousAt
  have h₂ := (((hf.deriv o).deriv o).differentiableAt (o.mem_nhds h)).continuousAt
  have hx : ∀ᶠ w in 𝓝 z, ‖f w‖ * ‖deriv (deriv f) w‖ < ‖deriv f w‖ ^ 2 :=
    (hc.norm.mul h₂.norm).eventually_lt (h₁.norm.pow 2) (by
      change ‖f z‖ * ‖deriv (deriv f) z‖ < ‖deriv f z‖ ^ 2
      rw [zero,norm_zero,zero_mul]; exact pow_pos (norm_pos_iff.mpr reg) _)
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp (hx.and (o.mem_nhds h))
  have hsub : ball z r ⊆ U := fun _ hy => (hr' hy).2
  exact ⟨r,hr,hsub,convex_norm_square isOpen_ball (convex_ball _ _) f (hf.mono hsub)
    (fun _ hy => (hr' hy).1.le)⟩

end ComplexFiberBundle.Geometry.WeilCriterion
end
