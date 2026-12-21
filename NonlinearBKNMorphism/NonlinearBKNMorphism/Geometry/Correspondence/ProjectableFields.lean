import NonlinearBKNMorphism.Geometry.Correspondence.FieldTests
import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# The Lie algebra of projectable fields in a family of charts

We represent a field by its action on all charts. Its horizontal part
has constant complexified components (a,b), meaning a + i b as a
complexified real vector. Its vertical part is a family of smooth
fiberwise holomorphic coefficients. No choice of a finite spanning
family is required.
-/

noncomputable section
namespace NonlinearBKNMorphism.Coupling.LocalField

open Filter TopologicalSpace NonlinearHodge.PaperGeometry
open scoped ContDiff Topology

universe u v

variable {B F : Type u} [NormedAddCommGroup B] [NormedSpace ℂ B]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {U : Opens (B × F)} {x : B × F}

variable {ι : Type v}

attribute [local instance 100] LieRing.ofAssociativeRing

def op (a b : B) (Z : ι → functions U) (i : ι) : Module.End ℂ (functions U) :=
  realAct a (Z i) + Complex.I • realAct b 0

theorem op_add (a b c d : B) (Z W : ι → functions U) :
    op (a+c) (b+d) (Z+W) = op a b Z + op c d W := by
  funext i
  simp only [op,Pi.add_apply,realAct_add]
  have e := realAct_add b d (0 : functions U) 0
  rw [zero_add] at e
  rw [e,smul_add]
  abel

theorem op_smul (r : ℝ) (a b : B) (Z : ι → functions U) :
    op (r • a) (r • b) (r • Z) = r • op a b Z := by
  funext i
  simp only [op,Pi.smul_apply,realAct_smul]
  have e := realAct_smul r b (0 : functions U)
  rw [smul_zero] at e
  rw [e,smul_add,smul_comm Complex.I r]

theorem op_I (a b : B) (Z : ι → functions U) :
    op (-b) a (Complex.I • Z) = Complex.I • op a b Z := by
  funext i
  have h : realAct (-b) (0 : functions U) = -realAct b 0 := by
    refine eq_neg_of_add_eq_zero_left (G := Module.End ℂ (functions U)) ?_
    rw [← realAct_add]
    simp
  simp only [op,Pi.smul_apply,smul_add,smul_smul,Complex.I_mul_I]
  rw [neg_one_smul ℂ (realAct b (0 : functions U))]
  rw [realAct_split (-b),realAct_split a (Z i),h,realAct_vertical,smul_add]
  abel

theorem op_zero : op (0 : B) 0 (0 : ι → functions U) = 0 := by
  funext i
  simp [op]

theorem op_coord (a b : B) (Z : ι → functions U) (i : ι) :
    op a b Z i (coordinate U) = Z i := by
  simp [op,realAct_coord]

private theorem expand {T : Type*} [LieRing T] [LieAlgebra ℂ T] (A B C D : T) :
    ⁅A + Complex.I • B,C + Complex.I • D⁆ = ⁅A,C⁆ + Complex.I • ⁅B,C⁆ +
      (Complex.I • ⁅A,D⁆ + Complex.I • Complex.I • ⁅B,D⁆) := by
  simp only [lie_add,add_lie,lie_smul,smul_lie,smul_add]

theorem op_bracket (a b c d : B) (Z W : ι → functions U) :
    ⁅op a b Z,op c d W⁆ =
      op 0 0 (fun i => (op a b Z i) (W i) - (op c d W i) (Z i)) := by
  funext i
  have hh : ⁅op a b Z i,op c d W i⁆ =
      op 0 0 (fun j => op a b Z j (W j) - op c d W j (Z j)) i := by
    unfold op
    rw [expand (realAct a (Z i)) (realAct b (0 : functions U))
      (realAct c (W i)) (realAct d (0 : functions U)),
      realAct_bracket,realAct_bracket,realAct_bracket,realAct_bracket]
    simp only [map_zero,sub_zero,zero_sub,realAct_zero,smul_zero,add_zero,
      LinearMap.add_apply,LinearMap.smul_apply]
    have e (v w : functions U) : realAct 0 (v + w) = realAct 0 v + realAct 0 w := by
      simpa using realAct_add 0 0 v w
    have h (v : functions U) : realAct 0 (-v) = -realAct 0 v := by
      refine eq_neg_of_add_eq_zero_left (G := Module.End ℂ (functions U)) ?_
      rw [← realAct_add]
      simp
    have hn (X : Module.End ℂ (functions U)) : Complex.I • (-X) = -(Complex.I • X) :=
      smul_neg Complex.I X
    simp only [sub_eq_add_neg,e,h,realAct_vertical,hn]
    abel
  exact hh

theorem smul_complex {T : Type*} [AddCommGroup T] [Module ℂ T] [Module ℝ T]
    [IsScalarTower ℝ ℂ T] (z : ℂ) (v : T) :
    z • v = z.re • v + z.im • (Complex.I • v) := by
  have h (r : ℝ) (u : T) : r • u = (r : ℂ) • u := by
    simpa using (smul_assoc r (1 : ℂ) u).symm
  rw [h,h,smul_smul,← add_smul,Complex.re_add_im]

def fields (U : Opens (B × F)) (ι : Type v) :
    LieSubalgebra ℂ (ι → Module.End ℂ (functions U)) where
  carrier := {A | ∃ a b Z, A = op a b Z}
  zero_mem' := ⟨0,0,0,op_zero.symm⟩
  add_mem' := by
    rintro _ _ ⟨a,b,Z,rfl⟩ ⟨c,d,W,rfl⟩
    exact ⟨a+c,b+d,Z+W,(op_add a b c d Z W).symm⟩
  smul_mem' := by
    rintro r _ ⟨a,b,Z,rfl⟩
    refine ⟨r.re • a + r.im • (-b),r.re • b + r.im • a,r • Z,?_⟩
    rw [smul_complex r (op a b Z),smul_complex r Z,op_add,op_smul,op_smul,op_I]
  lie_mem' := by
    rintro _ _ ⟨a,b,Z,rfl⟩ ⟨c,d,W,rfl⟩
    exact ⟨0,0,_,op_bracket a b c d Z W⟩

def projectable (a b : B) (Z : ι → functions U) : fields U ι :=
  ⟨op a b Z,a,b,Z,rfl⟩

def vertical (Z : ι → functions U) : fields U ι := projectable 0 0 Z

def parts (A : fields U ι) (i : ι) : functions U := A.val i (coordinate U)

@[simp] theorem parts_projectable (a b : B) (Z : ι → functions U) :
    parts (projectable a b Z) = Z := funext (op_coord a b Z)

theorem projectable_lie (a b c d : B) (Z W : ι → functions U) :
    ⁅projectable a b Z,projectable c d W⁆ =
      vertical (fun i => op a b Z i (W i) - op c d W i (Z i)) :=
  Subtype.ext (op_bracket a b c d Z W)

private def probe (U : Opens (B × F)) (r : B →L[ℝ] ℝ) (v : F) : functions U :=
  let A := (r.comp (ContinuousLinearMap.fst ℝ B F)).smulRight v
  restrict (f := A) (.of_holomorphic (fun _ _ => A.contDiff.contDiffAt)
    (fun x _ => differentiableAt_const (r x.1 • v)))

private theorem probe_derivative (r : B →L[ℝ] ℝ) (v : F) (hx : x ∈ U) (a : B) (w : F) :
    fderiv ℝ (probe U r v).val x (a,w) = r a • v := by
  let A := (r.comp (ContinuousLinearMap.fst ℝ B F)).smulRight v
  have h : (probe U r v).val =ᶠ[𝓝 x] A :=
    (U.isOpen.eventually_mem hx).mono fun _ ht => Set.indicator_of_mem ht _
  rw [h.fderiv_eq,A.fderiv]
  rfl

private theorem probe_apply (r : B →L[ℝ] ℝ) (v : F) (hx : x ∈ U) (a b : B)
    (Z : ι → functions U) (i : ι) :
    (op a b Z i (probe U r v)).val x = ((r a : ℂ) + (r b : ℂ) * Complex.I) • v := by
  simp only [op,LinearMap.add_apply,LinearMap.smul_apply,Submodule.coe_add,
    Submodule.coe_smul_of_tower,Pi.add_apply,Pi.smul_apply,realAct_val _ _ _ hx,probe_derivative _ _ hx]
  rw [add_smul,mul_smul,smul_comm Complex.I (r b),
    RCLike.real_smul_eq_coe_smul (K := ℂ),RCLike.real_smul_eq_coe_smul (K := ℂ)]
  rfl

theorem unique [Nontrivial F] {a b c d : B} {Z W : ι → functions U} (i : ι) (hx : x ∈ U)
    (he : op a b Z = op c d W) : a = c ∧ b = d ∧ Z = W := by
  obtain ⟨v,hv⟩ := exists_ne (0 : F)
  have hr (r : B →L[ℝ] ℝ) : r a = r c ∧ r b = r d := by
    have h := congrArg (fun f : ι → Module.End ℂ (functions U) =>
      (f i (probe U r v)).val x) he
    change (op a b Z i (probe U r v)).val x = (op c d W i (probe U r v)).val x at h
    rw [probe_apply _ _ hx,probe_apply _ _ hx] at h
    have hm := (smul_left_injective ℂ hv) h
    exact ⟨by simpa using congrArg Complex.re hm,by simpa using congrArg Complex.im hm⟩
  have h (s t : B) (heq : ∀ r : B →L[ℝ] ℝ, r s = r t) : s = t := by
    obtain ⟨r,_,he'⟩ := exists_dual_vector'' ℝ (s - t)
    rw [map_sub,heq r,sub_self] at he'
    exact sub_eq_zero.mp (norm_eq_zero.mp he'.symm)
  refine ⟨h a c (fun r => (hr r).1),h b d (fun r => (hr r).2),?_⟩
  funext j
  rw [← op_coord a b Z j,he,op_coord]

end NonlinearBKNMorphism.Coupling.LocalField
