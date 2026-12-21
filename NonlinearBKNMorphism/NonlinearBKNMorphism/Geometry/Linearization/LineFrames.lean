import NonlinearBKNMorphism.Geometry.Linearization.ObstructionExample
import NonlinearBKNMorphism.Geometry.Linearization.IntrinsicHiggsJet

/-!
# The Chern connection on the trivial family of lines

The two components are ordinary Wirtinger derivatives in the fiber,
with the logarithmic derivative of the metric in type (1,0). The
identities are verified on arbitrary germs of smooth functions.
-/

noncomputable section

open Filter TopologicalSpace
open scoped Manifold ContDiff Topology
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.DolbeaultOperators
open NzLean.DifferentialGeometry.Lemma232
open NonlinearBKNMorphism.Sections

open NzLean.ComplexGeometry.AssociatedBundle
open Complex NonlinearBKNMorphism.Linearization NonlinearBKNMorphism.Linearization.Curved
open scoped ComplexConjugate

namespace NonlinearBKNMorphism.Graphs.Line.Obstruction

set_option maxHeartbeats 600000

/-- The global frame on the relative holomorphic tangent line. -/
def lineFrame (x : Plane) : bundle.T10 x ≃ₗ[ℂ] ℂ where
  toFun := scalar x
  invFun := generator x
  left_inv := generator_scalar x
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' c v := by
    change (show Plane from vr (c • v.val)).2 = c * (show Plane from vr v.val).2
    obtain ⟨w,hw⟩ := v.property
    have e := vr_smul c v.val
    rw [hw] at e
    rw [hw]
    refine (congrArg (fun z : RealT ℂ ℂ x => (show Plane from z).2) e).trans ?_
    let z : Plane := w.val
    change c.re • z.2 - c.im • (-(I * z.2)) = c * z.2
    simp only [real_smul]
    apply Complex.ext <;> simp
    ring

def antiGenerator (x : Plane) (z : ℂ) : bundle.T01 x :=
  ⟨vec (0,conj z) (0,I * conj z),⟨(coord x).symm (conj z),rfl⟩⟩

def antiFrame (x : Plane) : bundle.T01 x ≃ₗ[ℂ] ℂ where
  toFun v := conj (show Plane from vr v.val).2
  invFun := antiGenerator x
  left_inv v := by
    apply Subtype.ext
    obtain ⟨w,hw⟩ := v.property
    rw [hw]
    simp only [antiGenerator,conj_conj,hw]
    apply vec_ext
    · exact Prod.ext (vert_zero x w).symm rfl
    · rfl
  right_inv z := conj_conj z
  map_add' v w := map_add (conj : ℂ →+* ℂ) _ _
  map_smul' c v := by
    change conj (show Plane from vr (c • v.val)).2 = c * conj (show Plane from vr v.val).2
    obtain ⟨w,hw⟩ := v.property
    have e := vr_smul c v.val
    rw [hw] at e
    rw [hw]
    refine (congrArg (fun z : RealT ℂ ℂ x => conj (show Plane from z).2) e).trans ?_
    let z : Plane := w.val
    change conj (c.re • z.2 - c.im • (I * z.2)) = c * conj z.2
    simp only [real_smul]
    apply Complex.ext <;> simp

def dzBar (g : Plane → ℂ) (x : Plane) : ℂ :=
  (fderiv ℝ g x (0,1) + I * fderiv ℝ g x (0,I)) / 2

private theorem anti_formula (L : Plane →ₗ[ℝ] ℂ) (z : ℂ) :
    (L (0,conj z) + I * L (0,I * conj z)) / 2 =
    z * ((L (0,1) + I * L (0,I)) / 2) := by
  have hy : (0,conj z) = z.re • ((0,1) : Plane) - z.im • ((0,I) : Plane) := by
    ext <;> simp [real_smul]
    apply Complex.ext <;> simp
  have hi : (0,I * conj z) = z.im • ((0,1) : Plane) + z.re • ((0,I) : Plane) := by
    ext <;> simp [real_smul]
    apply Complex.ext <;> simp
  rw [hy,hi,map_add,map_sub,map_smul,map_smul,map_smul,map_smul]
  simp only [real_smul]
  conv_rhs => lhs; rw [← Complex.re_add_im z]
  linear_combination -(z.im * L (0,I) / 2) * I_mul_I

theorem anti_action (x : Plane) (a : bundle.T01 x) (g : Plane → ℂ) :
    tangentAction ℂ ℂ x a.val g = antiFrame x a * dzBar g x := by
  have eq : a = antiGenerator x (antiFrame x a) := ((antiFrame x).symm_apply_apply a).symm
  conv_lhs => rw [eq]
  unfold tangentAction scalarD
  rw [mfderiv_eq_fderiv]
  exact anti_formula (fderiv ℝ g x).toLinearMap _

theorem dzBar_leibniz {a b : Plane → ℂ} {x : Plane} (ha : DifferentiableAt ℝ a x)
    (hb : DifferentiableAt ℝ b x) :
    dzBar (a * b) x = a x * dzBar b x + b x * dzBar a x := by
  simp only [dzBar,fderiv_mul ha hb,add_apply,smul_apply,smul_eq_mul]
  ring

theorem dzBar_diff {g : Plane → ℂ} {x : Plane} (hg : ContDiffAt ℝ ∞ g x) :
    DifferentiableAt ℝ (dzBar g) x := by
  have hd := (hg.fderiv_right (m := 1) (by decide)).differentiableAt (by decide)
  unfold dzBar
  simp only [div_eq_mul_inv]
  exact ((hd.clm_apply (differentiableAt_const ((0,1) : Plane))).add
    ((differentiableAt_const I).mul (hd.clm_apply (differentiableAt_const ((0,I) : Plane))))).mul
    (differentiableAt_const (2 : ℂ)⁻¹)

private theorem dz_eq (g : Plane → ℂ) (x : Plane) :
    delta true g x (0,1) = dz g x := by
  simp [dz,delta,splitC,coeff10,smul_eq_mul]
  ring

private theorem dzBar_eq (g : Plane → ℂ) (x : Plane) :
    delta false g x (0,1) = dzBar g x := by
  simp [dzBar,delta,splitC,coeff01,smul_eq_mul]
  ring

theorem commute_mixed {g : Plane → ℂ} {x : Plane} (hg : ContDiffAt ℝ ∞ g x) :
    dzBar (dz g) x = dz (dzBar g) x := by
  simpa only [dz_eq,dzBar_eq] using
    delta_commute (hg.of_le (m := 2) (by simp)) false true (0,1) (0,1)

end NonlinearBKNMorphism.Graphs.Line.Obstruction
