import ComplexFiberBundle.Geometry.Mabuchi.BergmanStripAxis
import ComplexFiberBundle.Geometry.Mabuchi.BergmanRadius
import ComplexFiberBundle.Geometry.Mabuchi.BergmanMassVariation
import ComplexFiberBundle.Geometry.Mabuchi.BergmanRegularMax

noncomputable section
open Filter Set Topology
open scoped ContDiff
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic
namespace ComplexFiberBundle.Geometry.Mabuchi.Bergman

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ}


private theorem constant_levi {F : ℂ → ℝ}
    (hf : ContDiffAt ℝ 2 F 0) (C : ℝ) :
    leviT (fun t => C * F t) 0 = C * leviT F 0 := by
  have hj (u : ℂ) := (Plane.con u C).mul (Plane.jet hf u)
  rw [Plane.levi (hj 1) (hj Complex.I),Plane.levi (Plane.jet hf 1) (Plane.jet hf Complex.I)]
  ring

/-- Moving the base and applying the dilation in the auxiliary variable
produces a single affine strip line with a translated center. -/
theorem scaled_strip_levi (p : StripPoint n) (a b : ℝ) (v : Coord n) (N : ℕ)
    (w y : Coord n) (d : ℂ) {f : StripPoint n → ℝ}
    (hf : ContDiffAt ℝ ∞ f (p.1,p.2 + (N:ℝ)⁻¹ • w))
    (hm : ∀ r s z, 0 ≤ mixedValue 0 f (p.1,p.2 + (N:ℝ)⁻¹ • w) r s z) :
    let F := fun t : ℂ => (N:ℝ)^2 * f (p.1 + (t*d).re*a + (t*d).im*b,
      (p.2 + (t*d) • v) + (N:ℝ)⁻¹ • (w + t • y))
    ContDiffAt ℝ 2 F 0 ∧ 0 ≤ leviT F 0 := by
  intro F
  let q : StripPoint n := (p.1,p.2 + (N:ℝ)⁻¹ • w)
  let r := d.re*a + d.im*b
  let s := -(d.im*a) + d.re*b
  let z := d • v + (N:ℝ)⁻¹ • y
  let T := fun t => q + stripAxis r s z t
  have he : F = fun t => (N:ℝ)^2 * f (T t) := by
    funext t
    unfold F T
    rw [stripAxis_apply]
    have h₁ : p.1 + (t*d).re*a + (t*d).im*b = q.1 + t.re*r + t.im*s := by
      simp only [Complex.mul_re,Complex.mul_im,r,s,q]
      ring
    have h₂ : (p.2 + (t*d) • v) + (N:ℝ)⁻¹ • (w + t • y) = q.2 + t • z := by
      simp only [q,z,smul_add,mul_smul,smul_comm (N:ℝ)⁻¹ t]
      abel
    rw [h₁,h₂]
  have hT : ContDiff ℝ ∞ T := contDiff_const.add (stripAxis r s z).contDiff
  have hq : T 0 = q := by simp [T]
  have hF : ContDiffAt ℝ 2 (fun t => f (T t)) 0 := by
    have h : ContDiffAt ℝ ∞ f (T 0) := hq.symm ▸ (show ContDiffAt ℝ ∞ f q from hf)
    exact (h.comp 0 hT.contDiffAt).of_le (by simp)
  have h : 0 ≤ 4 * leviT (fun t => f (T t)) 0 :=
    (hm r s z).trans_eq (mixedValue_leviT q hf r s z)
  rw [he]
  refine ⟨contDiffAt_const.mul hF,?_⟩
  rw [constant_levi hF]
  exact mul_nonneg (sq_nonneg _) (nonneg_of_mul_nonneg_right h (by norm_num))

private theorem radius_jet (s : Finset (Fin n)) (w y : Coord n) (v : ℂ) :
    ∃ a : ℝ, Plane.Jet v (fun t => ∑ j ∈ s, ‖w j + t * y j‖^2)
      a (∑ j ∈ s, 2 * ‖v * y j‖^2) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨0,Plane.con v 0⟩
  | @insert j s hj ih =>
    obtain ⟨a,ha⟩ := ih
    simp only [Finset.sum_insert hj]
    exact ⟨_,(Plane.affine v (w j) (y j)).add ha⟩

theorem scaled_radius_levi (N : ℕ) (R : ℝ) (w y : Coord n) :
    let F := fun t : ℂ => (N:ℝ)^4 * (radiusSq (w + t • y) - R^2)
    ContDiffAt ℝ 2 F 0 ∧ 0 ≤ leviT F 0 := by
  intro F
  have hj (v : ℂ) : ∃ a b, Plane.Jet v F a b ∧ 0 ≤ b := by
    obtain ⟨a,ha⟩ := radius_jet Finset.univ w y v
    refine ⟨_,_,(Plane.con v ((N:ℝ)^4)).mul (ha.sub (Plane.con v (R^2))),?_⟩
    simp only [mul_zero,zero_mul,add_zero,sub_zero]
    exact mul_nonneg (by positivity)
      (Finset.sum_nonneg fun i _ => mul_nonneg (by norm_num) (sq_nonneg _))
  obtain ⟨a,b,h,hb⟩ := hj 1
  obtain ⟨c,e,k,he⟩ := hj Complex.I
  refine ⟨h.smooth,?_⟩
  rw [Plane.levi h k]
  exact div_nonneg (add_nonneg hb he) (by norm_num)

/-- Both branches of the regularized maximum are plurisubharmonic
in each coupled complex direction through the scaled chart. -/
theorem scaled_regularMax_levi (p : StripPoint n) (a b : ℝ) (v : Coord n) (N : ℕ)
    (R : ℝ) (w y : Coord n) (d : ℂ) {f : StripPoint n → ℝ}
    (hf : ContDiffAt ℝ ∞ f (p.1,p.2 + (N:ℝ)⁻¹ • w))
    (hm : ∀ r s z, 0 ≤ mixedValue 0 f (p.1,p.2 + (N:ℝ)⁻¹ • w) r s z) :
    let F := fun t : ℂ => regularMax
      ((N:ℝ)^2 * f (p.1 + (t*d).re*a + (t*d).im*b,
        (p.2 + (t*d) • v) + (N:ℝ)⁻¹ • (w + t • y)),
       (N:ℝ)^4 * (radiusSq (w + t • y) - R^2))
    ContDiffAt ℝ 2 F 0 ∧ 0 ≤ leviT F 0 := by
  obtain ⟨hu,hu'⟩ := scaled_strip_levi p a b v N w y d hf hm
  obtain ⟨hv,hv'⟩ := scaled_radius_levi N R w y
  exact regularMax_levi hu hv hu' hv'

end ComplexFiberBundle.Geometry.Mabuchi.Bergman
end
