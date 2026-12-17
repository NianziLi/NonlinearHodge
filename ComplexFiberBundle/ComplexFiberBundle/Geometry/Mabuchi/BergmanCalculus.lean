import ComplexFiberBundle.Geometry.Mabuchi.BergmanWirtinger
noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff Topology ComplexConjugate BigOperators
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback

namespace ComplexFiberBundle.Geometry.Mabuchi.Bergman

set_option maxHeartbeats 2400000

variable {n : ℕ}

variable {u v : Coord n → ℂ} {φ : Coord n → ℝ} {z : Coord n}

theorem smooth_dir (a : Coord n) (hu : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ (fun z => fderiv ℝ u z a) :=
  (hu.fderiv_right (by simp)).clm_apply contDiff_const

theorem smooth_dz (j : Fin n) (hu : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ (dz j u) :=
  ((smooth_dir (axis j) hu).sub (contDiff_const.mul
    (smooth_dir (Complex.I • axis j) hu))).div_const _

theorem smooth_bar (j : Fin n) (hu : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ (bar j u) :=
  ((smooth_dir (axis j) hu).add (contDiff_const.mul
    (smooth_dir (Complex.I • axis j) hu))).div_const _

theorem smooth_conj (hu : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ (fun z => conj (u z)) :=
  Complex.conjCLE.contDiff.comp hu

theorem smooth_real (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (fun z => (φ z : ℂ)) :=
  Complex.ofRealCLM.contDiff.comp hφ

theorem smooth_weight (hφ : ContDiff ℝ ∞ φ) : ContDiff ℝ ∞ (weight φ) :=
  hφ.neg.exp

theorem smooth_adj (j : Fin n) (hφ : ContDiff ℝ ∞ φ) (hu : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ (adj φ j u) :=
  (smooth_dz j hu).neg.add ((smooth_dz j (smooth_real hφ)).mul hu)

theorem smooth_laplacian (hφ : ContDiff ℝ ∞ φ) (hu : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ (laplacian φ u) := by
  unfold laplacian
  exact ContDiff.sum fun j _ => smooth_adj j hφ (smooth_bar j hu)

theorem smooth_hessian (j l : Fin n) (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (hessian φ j l) :=
  smooth_dz j (smooth_bar l (smooth_real hφ))

theorem compact_dz (j : Fin n) (hu : HasCompactSupport u) : HasCompactSupport (dz j u) :=
  ((hu.fderiv_apply ℝ (axis j)).sub
    ((hu.fderiv_apply ℝ (Complex.I • axis j)).mul_left
      (f := fun _ => Complex.I))).comp_left (g := fun w => w / 2) (by simp)

theorem compact_bar (j : Fin n) (hu : HasCompactSupport u) : HasCompactSupport (bar j u) :=
  ((hu.fderiv_apply ℝ (axis j)).add
    ((hu.fderiv_apply ℝ (Complex.I • axis j)).mul_left
      (f := fun _ => Complex.I))).comp_left (g := fun w => w / 2) (by simp)

theorem compact_adj (φ : Coord n → ℝ) (j : Fin n) (hu : HasCompactSupport u) :
    HasCompactSupport (adj φ j u) :=
  (compact_dz j hu).neg.add (hu.mul_left (f := dz j (fun z => (φ z : ℂ))))

theorem compact_laplacian (φ : Coord n → ℝ) (hu : HasCompactSupport u) :
    HasCompactSupport (laplacian φ u) := by
  have he : laplacian φ u = ∑ j, adj φ j (bar j u) := by ext; simp [laplacian]
  rw [he]
  exact HasCompactSupport.finset_sum fun j _ => compact_adj φ j (compact_bar j hu)

theorem dz_mul (j : Fin n) (hu : DifferentiableAt ℝ u z) (hv : DifferentiableAt ℝ v z) :
    dz j (fun w => u w * v w) z = dz j u z * v z + u z * dz j v z := by
  simp only [dz,fderiv_fun_mul hu hv, add_apply,
    smul_apply,smul_eq_mul]
  ring

theorem bar_mul (j : Fin n) (hu : DifferentiableAt ℝ u z) (hv : DifferentiableAt ℝ v z) :
    bar j (fun w => u w * v w) z = bar j u z * v z + u z * bar j v z := by
  simp only [bar,fderiv_fun_mul hu hv, add_apply,
    smul_apply,smul_eq_mul]
  ring

theorem bar_conj (j : Fin n) (hu : DifferentiableAt ℝ u z) :
    bar j (fun w => conj (u w)) z = conj (dz j u z) := by
  have he := (Complex.conjCLE.hasFDerivAt.comp z hu.hasFDerivAt).fderiv
  change fderiv ℝ (fun w => conj (u w)) z = _ at he
  simp [bar,dz,he, map_ofNat]

end ComplexFiberBundle.Geometry.Mabuchi.Bergman
end
