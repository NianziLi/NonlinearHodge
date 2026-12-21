import NonlinearBKNMorphism.Geometry.Graphs.Coefficients
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Tactic.Ring

/-!
# A nonzero line bundle model for the graph identities

The trivial line bundle over the complex line has its full smooth
trivialization and its integrable relative tangent in the sense of
Definition 2.1 of the first paper. The argument for involutivity uses
the actual differential operator on smooth complex-valued functions.
-/

open scoped Manifold ContDiff
open NzLean.DifferentialGeometry.Bundle214
open NzLean.ComplexGeometry.Definition21

namespace NonlinearBKNMorphism.Graphs.Line

noncomputable section

abbrev Plane := ℂ × ℂ
abbrev π : Plane → ℂ := Prod.fst
abbrev Vert (x : Plane) := verticalSpace ℂ ℂ π x

theorem projection (x : Plane) (a : RealT ℂ ℂ x) :
    bundleD (B := ℂ) (V := ℂ) π x a = (a : Plane).1 := by
  unfold bundleD π
  rw [mfderiv_eq_fderiv, fderiv_fst]
  rfl

theorem vert_zero (x : Plane) (v : Vert x) : (v.val : Plane).1 = 0 :=
  (projection x v.val).symm.trans v.property

def coord (x : Plane) : Vert x ≃ₗ[ℝ] ℂ where
  toFun v := (v.val : Plane).2
  invFun z := ⟨(0,z), (projection x (0,z)).trans rfl⟩
  left_inv v := Subtype.ext (Prod.ext (vert_zero x v).symm rfl)
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def J : VerticalEnd ℂ ℂ π := fun x =>
  (coord x).symm.toLinearMap.comp
    ((Complex.I • (LinearMap.id : ℂ →ₗ[ℝ] ℂ)).comp (coord x).toLinearMap)

theorem J_sq (x : Plane) (a : Vert x) : J x (J x a) = -a := by
  apply (coord x).injective
  change Complex.I * (Complex.I * (coord x a)) = -(coord x a)
  rw [← mul_assoc, Complex.I_mul_I, neg_one_mul]

theorem smooth_tangent_iff (a : (x : Plane) → RealT ℂ ℂ x) (x : Plane) :
    SmoothTangentAt ℂ ℂ a x ↔ ContDiffAt ℝ ∞ (fun y => (a y : Plane)) x := by
  have h (y : Plane) : chartD ℂ ℂ x y (a y) = (a y : Plane) := by
    change (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) id y : Plane →L[ℝ] Plane) (a y) = _
    rw [mfderiv_id]
    rfl
  simp only [SmoothTangentAt, h]
  exact contMDiffAt_iff_contDiffAt (f := fun y => (a y : Plane))

theorem smooth_J : SmoothVerticalEnd ℂ ℂ π J := by
  intro a x ha
  rw [smooth_tangent_iff] at ha ⊢
  change ContDiffAt ℝ ∞ (fun y => ((0 : ℂ), Complex.I * ((a y).val : Plane).2)) x
  exact contDiffAt_const.prodMk (contDiffAt_const.mul ha.snd)

abbrev V10 (x : Plane) := eigen10 ℂ ℂ π J J_sq x

def generator (x : Plane) (z : ℂ) : V10 x :=
  ⟨vec (0,z) (0,-(Complex.I*z)), ⟨(coord x).symm z, by
    apply vec_ext
    · rfl
    · change (0,-(Complex.I*z)) = (-(0 : ℂ),-(Complex.I*z))
      rw [neg_zero]⟩⟩

def scalar (x : Plane) (a : V10 x) : ℂ := (vr a.val : Plane).2

theorem generator_scalar (x : Plane) (a : V10 x) :
    generator x (scalar x a) = a := by
  apply Subtype.ext
  obtain ⟨k,hk⟩ := a.property
  unfold scalar
  rw [hk]
  apply vec_ext
  · exact Prod.ext (vert_zero x k).symm rfl
  · change (0,-(Complex.I * (k.val : Plane).2)) = (-(0 : ℂ),-(Complex.I * (k.val : Plane).2))
    rw [neg_zero]

/-- The scalar operator ∂/∂z in the fiber coordinate. -/
def dz (g : Plane → ℂ) (x : Plane) : ℂ :=
  (fderiv ℝ g x (0,1) - Complex.I * fderiv ℝ g x (0,Complex.I)) / 2

private theorem action_formula (L : Plane →ₗ[ℝ] ℂ) (z : ℂ) :
    (L (0,z) + Complex.I * L (0,-(Complex.I*z))) / 2 =
    z * ((L (0,1) - Complex.I * L (0,Complex.I)) / 2) := by
  have hy : (0,z) = z.re • ((0,1) : Plane) + z.im • ((0,Complex.I) : Plane) := by
    ext <;> simp [Complex.real_smul]
  have hi : (0,-(Complex.I*z)) =
      z.im • ((0,1) : Plane) - z.re • ((0,Complex.I) : Plane) := by
    ext <;> simp [Complex.real_smul]
    apply Complex.ext <;> simp
  rw [hy, hi, map_add, map_sub, map_smul, map_smul, map_smul, map_smul]
  simp only [Complex.real_smul]
  conv_rhs => lhs; rw [← Complex.re_add_im z]
  linear_combination (z.im * L (0,Complex.I) / 2) * Complex.I_mul_I

theorem tangent_action (x : Plane) (z : ℂ) (g : Plane → ℂ) :
    tangentAction ℂ ℂ x (generator x z).val g = z * dz g x := by
  unfold tangentAction scalarD
  rw [mfderiv_eq_fderiv]
  exact action_formula (fderiv ℝ g x).toLinearMap z

theorem field_action (a : (x : Plane) → V10 x) (g : Plane → ℂ) :
    fieldAction ℂ ℂ (fun x => (a x).val) g = (fun x => scalar x (a x)) * dz g := by
  funext x
  unfold fieldAction
  change tangentAction ℂ ℂ x (a x).val g = scalar x (a x) * dz g x
  exact (congrArg (fun v : V10 x => tangentAction ℂ ℂ x v.val g)
    (generator_scalar x (a x)).symm).trans (tangent_action _ _ _)

theorem dz_leibniz {a b : Plane → ℂ} {x : Plane} (ha : DifferentiableAt ℝ a x)
    (hb : DifferentiableAt ℝ b x) :
    dz (a * b) x = a x * dz b x + b x * dz a x := by
  simp only [dz, fderiv_mul ha hb, add_apply,
    smul_apply, smul_eq_mul]
  ring

theorem dz_diff {g : Plane → ℂ} {x : Plane} (hg : ContDiffAt ℝ ∞ g x) :
    DifferentiableAt ℝ (dz g) x := by
  have hd := (hg.fderiv_right (m := 1) (by decide)).differentiableAt (by decide)
  unfold dz
  simp only [div_eq_mul_inv]
  exact ((hd.clm_apply (differentiableAt_const ((0,1) : Plane))).sub
    ((differentiableAt_const Complex.I).mul (hd.clm_apply (differentiableAt_const ((0,Complex.I) : Plane))))).mul (differentiableAt_const (2 : ℂ)⁻¹)

theorem involutive : BracketClosed ℂ ℂ V10 := by
  intro a b x ha hb
  let f := fun y => scalar y (a y)
  let k := fun y => scalar y (b y)
  have hf : DifferentiableAt ℝ f x :=
    ((smooth_tangent_iff _ _).mp ha.1).snd.differentiableAt (by decide)
  have hk : DifferentiableAt ℝ k x :=
    ((smooth_tangent_iff _ _).mp hb.1).snd.differentiableAt (by decide)
  refine ⟨generator x (f x * dz k x - k x * dz f x), ?_⟩
  intro g hg
  have hd := dz_diff (contMDiffAt_iff_contDiffAt.mp hg)
  rw [tangent_action, field_action, field_action, field_action, field_action]
  change _ = f x * dz (k * dz g) x - k x * dz (f * dz g) x
  rw [dz_leibniz hk hd, dz_leibniz hf hd]
  ring

/-- A genuine complex fiber bundle with positive base and fiber dimensions. -/
def bundle : ComplexFiberBundleOver ℂ ℂ Plane ℂ ℂ where
  f := π
  surjective s := ⟨(s,0),rfl⟩
  smooth := contMDiff_iff_contDiff.mpr contDiff_fst
  locallyTrivial s := by
    refine ⟨Set.univ, OpenPartialHomeomorph.refl Plane, Set.mem_univ _, isOpen_univ,
      rfl, ?_, fun _ _ => rfl, ?_, ?_⟩
    · exact Set.univ_prod_univ.symm
    · intro _ _
      exact contMDiff_id.contMDiffOn
    · intro _ _
      exact contMDiff_id.contMDiffOn
  J := J
  square := J_sq
  smooth_J := smooth_J
  integrable := involutive

end

end NonlinearBKNMorphism.Graphs.Line
