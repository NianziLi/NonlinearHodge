import ComplexFiberBundle.Geometry.Mabuchi.BergmanBasis
import ComplexFiberBundle.Geometry.Mabuchi.BergmanCalculus

noncomputable section
open Set Filter
open scoped ContDiff Topology BigOperators
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open ComplexFiberBundle.Analysis.Elliptic.Bessel

namespace ComplexFiberBundle.Geometry.Mabuchi.Bergman

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
variable {n : ℕ}

variable {φ : Coord n → ℝ} {χ g : Coord n → ℂ}

private theorem dz_plus (j : Fin n) {x : Coord n}
    (hc : DifferentiableAt ℝ χ x) (hg : DifferentiableAt ℝ g x) :
    dz j (fun z => χ z + g z) x = dz j χ x + dz j g x := by
  simp only [dz,fderiv_fun_add hc hg,add_apply]
  ring

private theorem adj_bar_product (j : Fin n) (hc : ContDiff ℝ ∞ χ)
    (hg : ContDiff ℝ ∞ g) (x : Coord n) :
    adj φ j (bar j (fun z => χ z * g z)) x =
      adj φ j (bar j χ) x * g x - χ x * dz j (bar j g) x -
      bar j χ x * dz j g x + adj φ j χ x * bar j g x := by
  have e : bar j (fun z => χ z * g z) =
      fun z => bar j χ z * g z + χ z * bar j g z :=
    funext fun z => bar_mul j (hc.differentiable (by simp) z) (hg.differentiable (by simp) z)
  have a := hc.differentiable (by simp) x
  have b := hg.differentiable (by simp) x
  have c := (smooth_bar j hc).differentiable (by simp) x
  have d := (smooth_bar j hg).differentiable (by simp) x
  have u : DifferentiableAt ℝ (fun z => bar j χ z * g z) x := c.mul b
  have v : DifferentiableAt ℝ (fun z => χ z * bar j g z) x := a.mul d
  rw [e]
  unfold adj
  rw [dz_plus j u v,dz_mul j c b,dz_mul j a d]
  ring

private def firstCoeff (φ : Coord n → ℝ) (χ : Coord n → ℂ)
    (i : Fin n × Fin 2) (x : Coord n) : ℂ :=
  if i.2 = 0 then 2 * (bar i.1 χ x - adj φ i.1 χ x)
  else (-2 * Complex.I) * (bar i.1 χ x + adj φ i.1 χ x)

private theorem firstCoeff_test (hp : ContDiff ℝ ∞ φ) (hc : ContDiff ℝ ∞ χ)
    (hk : HasCompactSupport χ) (i : Fin n × Fin 2) :
    ContDiff ℝ ∞ (firstCoeff φ χ i) ∧ HasCompactSupport (firstCoeff φ χ i) := by
  unfold firstCoeff
  by_cases h : i.2 = 0
  · simp only [h,ite_true]
    exact ⟨contDiff_const.mul ((smooth_bar i.1 hc).sub (smooth_adj i.1 hp hc)),
      ((compact_bar i.1 hk).sub (compact_adj φ i.1 hk)).mul_left (f := fun _ => (2 : ℂ))⟩
  · simp only [h,ite_false]
    exact ⟨contDiff_const.mul ((smooth_bar i.1 hc).add (smooth_adj i.1 hp hc)),
      ((compact_bar i.1 hk).add (compact_adj φ i.1 hk)).mul_left (f := fun _ => -2 * Complex.I)⟩

private theorem cancel_pair (φ : Coord n → ℝ) (j : Fin n)
    (hc : ContDiff ℝ ∞ χ) {u : Coord n → ℝ} (hu : ContDiff ℝ ∞ u) (x : Coord n) :
    χ x * ((jet (realBasis n) [(j,0),(j,0)] u x : ℂ) +
        (jet (realBasis n) [(j,1),(j,1)] u x : ℂ)) +
      4 * adj φ j (bar j (fun z => χ z * (u z : ℂ))) x =
    4 * adj φ j (bar j χ) x * (u x : ℂ) -
      (firstCoeff φ χ (j,0) x * (jet (realBasis n) [(j,0)] u x : ℂ) +
       firstCoeff φ χ (j,1) x * (jet (realBasis n) [(j,1)] u x : ℂ)) := by
  rw [← four_dz_bar_real j hu x,adj_bar_product j hc (smooth_real hu)]
  have hdz : dz j (fun z => (u z : ℂ)) x =
      ((jet (realBasis n) [(j,0)] u x : ℂ) -
       Complex.I * (jet (realBasis n) [(j,1)] u x : ℂ)) / 2 := by
    simp only [dz,jet,realBasis_zero,realBasis_one,fderiv_real_apply (hu.differentiable (by simp) x)]
  have hb : bar j (fun z => (u z : ℂ)) x =
      ((jet (realBasis n) [(j,0)] u x : ℂ) +
       Complex.I * (jet (realBasis n) [(j,1)] u x : ℂ)) / 2 := by
    simp only [bar,jet,realBasis_zero,realBasis_one,fderiv_real_apply (hu.differentiable (by simp) x)]
  rw [hdz,hb]
  simp only [firstCoeff,one_ne_zero,ite_true,ite_false]
  ring

/-- The weighted complex Laplacian has principal part minus one quarter of the
real Laplacian. The remainder after cutting off has compactly supported smooth
coefficients independent of the real test function. -/
theorem product_expansion (hp : ContDiff ℝ ∞ φ) (hc : ContDiff ℝ ∞ χ)
    (hk : HasCompactSupport χ) :
    ∃ (A : Coord n → ℂ) (B : (Fin n × Fin 2) → Coord n → ℂ),
      ContDiff ℝ ∞ A ∧ HasCompactSupport A ∧
      (∀ i, ContDiff ℝ ∞ (B i) ∧ HasCompactSupport (B i)) ∧
      ∀ g, Test g → ∀ x, χ x * (shift (realBasis n) g x : ℂ) -
        4 * laplacian φ (fun z => χ z * (g z : ℂ)) x =
        A x * (g x : ℂ) + ∑ i, B i x * (jet (realBasis n) [i] g x : ℂ) := by
  refine ⟨fun z => χ z - 4 * laplacian φ χ z,firstCoeff φ χ,
    hc.sub (contDiff_const.mul (smooth_laplacian hp hc)),
    hk.sub ((compact_laplacian φ hk).mul_left (f := fun _ => (4 : ℂ))),
    firstCoeff_test hp hc hk,?_⟩
  intro u hu x
  have e := Finset.sum_congr (rfl : (Finset.univ : Finset (Fin n)) = Finset.univ)
    (fun j _ => cancel_pair φ j hc hu.1 x)
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,
    Finset.sum_sub_distrib,← Finset.sum_mul,← Finset.mul_sum] at e
  simp only [shift,Pi.sub_apply,Complex.ofReal_sub,lap_realBasis,Complex.ofReal_sum,
    Complex.ofReal_add,laplacian,Fintype.sum_prod_type,Fin.sum_univ_two]
  linear_combination -e

end ComplexFiberBundle.Geometry.Mabuchi.Bergman
end
