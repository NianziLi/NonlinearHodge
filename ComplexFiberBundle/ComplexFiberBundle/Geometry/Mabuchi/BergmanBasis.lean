import ComplexFiberBundle.Geometry.Mabuchi.BergmanWirtinger
import ComplexFiberBundle.Geometry.Mabuchi.BesselTests

noncomputable section
open Set Filter
open scoped ContDiff Topology BigOperators
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open ComplexFiberBundle.Analysis.Elliptic.Bessel

namespace ComplexFiberBundle.Geometry.Mabuchi.Bergman

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
variable {n : ℕ}

/-- The real and imaginary coordinate directions in the fixed order (j, 0), (j, 1). -/
def realBasis (n : ℕ) : Module.Basis (Fin n × Fin 2) ℝ (Coord n) :=
  (Pi.basis fun _ : Fin n => Complex.basisOneI).reindex (Equiv.sigmaEquivProd _ _)

@[simp] theorem realBasis_zero (j : Fin n) : realBasis n (j,0) = axis j := by
  simp [realBasis,axis]

@[simp] theorem realBasis_one (j : Fin n) :
    realBasis n (j,1) = Complex.I • axis j := by
  ext k : 1
  by_cases h : k = j <;> simp [realBasis,axis,h]

theorem lap_realBasis (g : Coord n → ℝ) (x : Coord n) :
    lap (realBasis n) g x = ∑ j : Fin n,
      (jet (realBasis n) [(j,0),(j,0)] g x + jet (realBasis n) [(j,1),(j,1)] g x) := by
  simp only [lap,Fintype.sum_prod_type,Fin.sum_univ_two]

theorem fderiv_real_apply {g : Coord n → ℝ} {x : Coord n}
    (hg : DifferentiableAt ℝ g x) (v : Coord n) :
    fderiv ℝ (fun z => (g z : ℂ)) x v = (fderiv ℝ g x v : ℂ) := by
  have h := (Complex.ofRealCLM.hasFDerivAt.comp x hg.hasFDerivAt).fderiv
  change fderiv ℝ (Complex.ofRealCLM ∘ g) x v = _
  rw [h]
  rfl

private theorem fderiv_real_dir {g : Coord n → ℝ} (hg : ContDiff ℝ ∞ g)
    (x u v : Coord n) :
    fderiv ℝ (fun z => fderiv ℝ g z u) x v = fderiv ℝ (fderiv ℝ g) x v u := by
  have hd : ContDiff ℝ ∞ (fderiv ℝ g) := hg.fderiv_right (by simp)
  rw [fderiv_clm_apply (hd.differentiable (by simp) x) (differentiableAt_const _)]
  simp

/-- On each pair of real coordinate directions, Schwarz symmetry cancels
the mixed terms in the product of the two Wirtinger derivatives. -/
theorem four_dz_bar_real (j : Fin n) {g : Coord n → ℝ} (hg : ContDiff ℝ ∞ g)
    (x : Coord n) :
    4 * dz j (bar j (fun z => (g z : ℂ))) x =
      (jet (realBasis n) [(j,0),(j,0)] g x : ℂ) +
      (jet (realBasis n) [(j,1),(j,1)] g x : ℂ) := by
  let a := axis j
  let b := Complex.I • axis j
  let u := fun (v z : Coord n) => fderiv ℝ g z v
  have hs (v : Coord n) : ContDiff ℝ ∞ (u v) :=
    (hg.fderiv_right (by simp)).clm_apply contDiff_const
  have hd (v : Coord n) : DifferentiableAt ℝ (fun z => (u v z : ℂ)) x :=
    (Complex.ofRealCLM.contDiff.comp (hs v)).differentiable (by simp) x
  have he : bar j (fun z => (g z : ℂ)) =
      fun z => (2 : ℂ)⁻¹ * ((u a z : ℂ) + Complex.I * (u b z : ℂ)) := by
    funext z
    rw [bar,fderiv_real_apply (hg.differentiable (by simp) z),
      fderiv_real_apply (hg.differentiable (by simp) z),div_eq_mul_inv,mul_comm]
  have hm : fderiv ℝ (u a) x b = fderiv ℝ (u b) x a := by
    rw [show fderiv ℝ (u a) x b = _ from fderiv_real_dir hg x a b,
      show fderiv ℝ (u b) x a = _ from fderiv_real_dir hg x b a]
    exact (hg.contDiffAt.isSymmSndFDerivAt (by simp)).eq b a
  simp only [jet,realBasis_zero,realBasis_one,he,dz]
  change 4 * ((fderiv ℝ _ x a - Complex.I * fderiv ℝ _ x b) / 2) =
    (fderiv ℝ (u a) x a : ℂ) + (fderiv ℝ (u b) x b : ℂ)
  have hs' : DifferentiableAt ℝ (fun z => (u a z : ℂ) + Complex.I * (u b z : ℂ)) x :=
    (hd a).add ((hd b).const_mul Complex.I)
  rw [fderiv_const_mul hs',
    fderiv_fun_add (hd a) ((hd b).const_mul Complex.I),
    fderiv_const_mul (hd b)]
  simp only [smul_apply,add_apply,smul_eq_mul,
    fderiv_real_apply ((hs a).differentiable (by simp) x),
    fderiv_real_apply ((hs b).differentiable (by simp) x),hm]
  linear_combination -(fderiv ℝ (u b) x b : ℂ) * Complex.I_sq

end ComplexFiberBundle.Geometry.Mabuchi.Bergman
end
