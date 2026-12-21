import NonlinearBKNMorphism.Cohomology.Dolbeault.DolbeaultKernelCriterion
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Matrix.Normed

/-!
# Directional Dolbeault calculus for the Koszul–Malgrange equations

The operator is the antilinear part of the real derivative. Mixed
directions commute by symmetry of the real Hessian. The product rule
uses complex bilinearity, so it also applies to rectangular matrices
with the entrywise supremum norm.
-/

noncomputable section
namespace NonlinearBKNMorphism.Dolbeault

open NonlinearHodge.PaperGeometry.LocalDolbeault
open scoped ComplexConjugate ContDiff Topology

variable {E B F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]

/-- The directional Dolbeault derivative, with a real factor of one half. -/
def barD (f : E → B) (x v : E) : B :=
  (2 : ℝ)⁻¹ • (fderiv ℝ f x v + Complex.I • fderiv ℝ f x (Complex.I • v))

theorem barD_congr {f g : E → B} {x : E} (h : f =ᶠ[𝓝 x] g) (v : E) :
    barD f x v = barD g x v := by
  rw [barD,barD,h.fderiv_eq]

theorem barD_eventuallyEq {f g : E → B} {x : E} (h : f =ᶠ[𝓝 x] g) :
    (fun y => barD f y) =ᶠ[𝓝 x] (fun y => barD g y) := by
  filter_upwards [h.eventuallyEq_nhds] with y hy using funext (barD_congr hy)

theorem barD_add_dir (f : E → B) (x u v : E) :
    barD f x (u+v) = barD f x u + barD f x v := by
  simp only [barD,smul_add,map_add]
  abel

theorem barD_add {f g : E → B} {x : E}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (v : E) :
    barD (fun y => f y + g y) x v = barD f x v + barD g x v := by
  simp only [barD,fderiv_fun_add hf hg,add_apply,smul_add]
  abel

theorem barD_sub {f g : E → B} {x : E}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (v : E) :
    barD (fun y => f y - g y) x v = barD f x v - barD g x v := by
  simp only [barD,fderiv_fun_sub hf hg,sub_apply,smul_add,smul_sub]
  abel

theorem barD_const (b : B) (x v : E) : barD (fun _ => b) x v = 0 := by
  simp [barD]

variable [IsScalarTower ℝ ℂ E] [IsScalarTower ℝ ℂ B]

theorem barD_eq_dbar (f : E → B) (x v : E) : barD f x v = dbar f x v := by
  rw [barD,dbar,antiPart_apply, RCLike.real_smul_eq_coe_smul (K := ℂ)]
  norm_num

theorem barD_smul_real_dir (f : E → B) (x : E) (r : ℝ) (v : E) :
    barD f x (r • v) = r • barD f x v := by
  rw [barD_eq_dbar, barD_eq_dbar, map_smul]

theorem barD_smul_dir (f : E → B) (x : E) (c : ℂ) (v : E) :
    barD f x (c • v) = conj c • barD f x v := by
  rw [barD_eq_dbar,barD_eq_dbar]
  exact antiPart_smul _ _ _

theorem barD_I (f : E → B) (x v : E) :
    barD f x (Complex.I • v) = -(Complex.I • barD f x v) := by
  rw [barD_smul_dir, Complex.conj_I, neg_smul]

theorem barD_eq_zero_of_differentiableAt {f : E → B} {x : E}
    (hf : DifferentiableAt ℂ f x) (v : E) : barD f x v = 0 := by
  rw [barD_eq_dbar,dbar_eq_zero_of_differentiableAt hf]
  rfl

theorem differentiableAt_of_barD_eq_zero {f : E → B} {x : E}
    (hf : DifferentiableAt ℝ f x) (h : ∀ v, barD f x v = 0) :
    DifferentiableAt ℂ f x := by
  apply differentiableAt_of_dbar_eq_zero hf
  apply ContinuousLinearMap.ext
  intro v
  exact (barD_eq_dbar f x v).symm.trans (h v)

theorem differentiableAt_iff_barD_eq_zero {f : E → B} {x : E}
    (hf : DifferentiableAt ℝ f x) :
    DifferentiableAt ℂ f x ↔ ∀ v, barD f x v = 0 :=
  ⟨barD_eq_zero_of_differentiableAt,differentiableAt_of_barD_eq_zero hf⟩

/-- Project a real linear map and evaluate on a fixed tangent vector. -/
def barColumn (v : E) : (E →L[ℝ] B) →L[ℝ] B :=
  (2 : ℝ)⁻¹ • (ContinuousLinearMap.apply ℝ B v +
    Complex.I • ContinuousLinearMap.apply ℝ B (Complex.I • v))

section Smooth

omit [IsScalarTower ℝ ℂ E]

theorem contDiffAt_barD {f : E → B} {x : E} (hf : ContDiffAt ℝ ∞ f x) (v : E) :
    ContDiffAt ℝ ∞ (fun y => barD f y v) x :=
  (barColumn (B := B) v).contDiff.contDiffAt.comp x (hf.fderiv_right (m := ∞) (by simp))

theorem contDiffOn_barD {f : E → B} {U : Set E} (ho : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f U) (v : E) : ContDiffOn ℝ ∞ (fun y => barD f y v) U :=
  fun _ hx => (contDiffAt_barD (hf.contDiffAt (ho.mem_nhds hx)) v).contDiffWithinAt

theorem fderiv_barD {f : E → B} {x : E} (hf : ContDiffAt ℝ 2 f x) (u v : E) :
    fderiv ℝ (fun y => barD f y v) x u =
      (2 : ℝ)⁻¹ • (fderiv ℝ (fderiv ℝ f) x u v +
        Complex.I • fderiv ℝ (fderiv ℝ f) x u (Complex.I • v)) := by
  have hd := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  exact DFunLike.congr_fun (((barColumn (B := B) v).hasFDerivAt.comp x hd.hasFDerivAt).fderiv) u

theorem barD_comm {f : E → B} {x : E} (hf : ContDiffAt ℝ 2 f x) (u v : E) :
    barD (fun y => barD f y v) x u = barD (fun y => barD f y u) x v := by
  have hs := hf.isSymmSndFDerivAt (by simp)
  conv_lhs => rw [barD]
  conv_rhs => rw [barD]
  simp only [fderiv_barD hf, smul_add]
  rw [hs.eq u v, hs.eq u (Complex.I • v), hs.eq (Complex.I • u) v,
    hs.eq (Complex.I • u) (Complex.I • v)]
  simp only [smul_comm Complex.I ((2 : ℝ)⁻¹)]
  abel

end Smooth

theorem contDiffAt_barD_joint {f : E → B} {x : E} (hf : ContDiffAt ℝ ∞ f x) (v : E) :
    ContDiffAt ℝ ∞ (fun p : E × E => barD f p.1 p.2) (x,v) := by
  have hi : ContDiff ℝ ∞ (fun w : E => Complex.I • w) :=
    (Complex.I • ContinuousLinearMap.id ℝ E).contDiff
  have hj : ContDiff ℝ ∞ (fun w : B => Complex.I • w) :=
    (Complex.I • ContinuousLinearMap.id ℝ B).contDiff
  have hr : ContDiff ℝ ∞ (fun w : B => (2 : ℝ)⁻¹ • w) :=
    ((2 : ℝ)⁻¹ • ContinuousLinearMap.id ℝ B).contDiff
  have hp : ContDiffAt ℝ ∞ (fun p : E × E => fderiv ℝ f p.1) (x,v) :=
    (hf.fderiv_right (m := ∞) (by simp)).comp (x,v) contDiffAt_fst
  exact hr.contDiffAt.comp (x,v) ((hp.clm_apply contDiffAt_snd).add
    (hj.contDiffAt.comp (x,v) (hp.clm_apply (hi.contDiffAt.comp (x,v) contDiffAt_snd))))

variable [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedSpace ℂ G] [IsScalarTower ℝ ℂ G]

theorem barD_bilinear {M : B × F → G} (hM : IsBoundedBilinearMap ℂ M)
    {f : E → B} {g : E → F} {x : E}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (v : E) :
    barD (fun y => M (f y,g y)) x v = M (barD f x v,g x) + M (f x,barD g x v) := by
  have h := dbar_holomorphic_comp (f := fun y => (f y,g y))
    (hM.hasFDerivAt (f x,g x)).differentiableAt (hf.prodMk hg) v
  rw [hM.fderiv, dbar_prodMk hf hg, hM.deriv_apply] at h
  rw [barD_eq_dbar, barD_eq_dbar, barD_eq_dbar, add_comm]
  exact h

theorem barD_comp_holomorphic {f : B → F} {g : E → B} {x : E}
    (hf : DifferentiableAt ℝ f (g x)) (hg : DifferentiableAt ℂ g x) (v : E) :
    barD (f ∘ g) x v = barD f (g x) (fderiv ℂ g x v) := by
  rw [barD_eq_dbar,barD_eq_dbar]
  exact dbar_comp_holomorphic hf hg v

theorem barD_holomorphic_comp {f : E → B} {g : B → F} {x : E}
    (hg : DifferentiableAt ℂ g (f x)) (hf : DifferentiableAt ℝ f x) (v : E) :
    barD (g ∘ f) x v = fderiv ℂ g (f x) (barD f x v) := by
  rw [barD_eq_dbar,barD_eq_dbar]
  exact dbar_holomorphic_comp hg hf v

theorem barD_clm {M : B →L[ℂ] F →L[ℂ] G} {f : E → B} {g : E → F} {x : E}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (v : E) :
    barD (fun y => M (f y) (g y)) x v = M (barD f x v) (g x) + M (f x) (barD g x v) :=
  barD_bilinear M.isBoundedBilinearMap hf hg v

theorem barD_apply {a : E → B →L[ℂ] F} {f : E → B} {x : E}
    (ha : DifferentiableAt ℝ a x) (hf : DifferentiableAt ℝ f x) (v : E) :
    barD (fun y => a y (f y)) x v = barD a x v (f x) + a x (barD f x v) :=
  barD_bilinear isBoundedBilinearMap_apply ha hf v

theorem barD_smul {f : E → ℂ} {g : E → B} {x : E}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (v : E) :
    barD (fun y => f y • g y) x v = barD f x v • g x + f x • barD g x v :=
  barD_bilinear isBoundedBilinearMap_smul hf hg v

theorem barD_mul {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    [NormedSpace ℝ A] [IsScalarTower ℝ ℂ A] {f g : E → A} {x : E}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (v : E) :
    barD (fun y => f y * g y) x v = barD f x v * g x + f x * barD g x v :=
  barD_bilinear isBoundedBilinearMap_mul hf hg v

section Matrix

open scoped Matrix.Norms.Elementwise

variable {m n l : Type*} [Fintype m] [Fintype n] [Fintype l]

/-- Rectangular multiplication with the entrywise norm is continuous
by finite dimensionality. No algebra norm is needed. -/
def matrixProduct : Matrix m n ℂ →L[ℂ] Matrix n l ℂ →L[ℂ] Matrix m l ℂ :=
  let M := LinearMap.mk₂ ℂ (fun (a : Matrix m n ℂ) (b : Matrix n l ℂ) => a * b)
    Matrix.add_mul Matrix.smul_mul Matrix.mul_add (fun r a b => Matrix.mul_smul a r b)
  LinearMap.toContinuousLinearMap (LinearMap.toContinuousLinearMap.toLinearMap.comp M)

theorem matrixProduct_apply (a : Matrix m n ℂ) (b : Matrix n l ℂ) :
    matrixProduct a b = a * b := rfl

theorem barD_matrix_mul {f : E → Matrix m n ℂ} {g : E → Matrix n l ℂ} {x : E}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (v : E) :
    barD (fun y => f y * g y) x v = barD f x v * g x + f x * barD g x v := by
  have h := barD_clm (M := matrixProduct (m := m) (n := n) (l := l)) hf hg v
  simpa only [matrixProduct_apply] using! h

end Matrix

end NonlinearBKNMorphism.Dolbeault
