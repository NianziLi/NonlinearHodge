import NonlinearBKNMorphism.Geometry.Correspondence.CurvatureDirection
import NonlinearBKNMorphism.Analysis.ComplexAnalysis.RealComplexDerivative
import Mathlib.Analysis.Calculus.VectorField

/-!
# Fiberwise holomorphic test functions

A real projectable vector field over a constant base vector acts on
smooth functions holomorphic in the fiber variables. The derivative
preserves this space because the second real derivative is symmetric.
The test functions are extended by zero off the open chart, so that
two functions on the chart agree precisely when their values agree.
-/

noncomputable section
namespace NonlinearBKNMorphism.Coupling.LocalField

open Filter TopologicalSpace NonlinearHodge.PaperGeometry
open scoped ContDiff Topology

universe u v

variable {B F : Type u} [NormedAddCommGroup B] [NormedSpace ℂ B]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {U : Opens (B × F)} {x : B × F}

/-- Real smoothness and the vertical Cauchy–Riemann equation. -/
structure Regular (U : Opens (B × F)) (f : B × F → F) : Prop where
  smooth : ∀ x ∈ U, ContDiffAt ℝ ∞ f x
  cr : ∀ x ∈ U, ∀ w : F,
    fderiv ℝ f x (0,Complex.I • w) = Complex.I • fderiv ℝ f x (0,w)

variable {f g : B × F → F}

theorem vertical_derivative (hf : DifferentiableAt ℝ f x) (w : F) :
    fderiv ℝ (fun z => f (x.1,z)) x.2 w = fderiv ℝ f x (0,w) := by
  have h := (hasFDerivAt_const (𝕜 := ℝ) x.1 x.2).prodMk (hasFDerivAt_id x.2)
  exact DFunLike.congr_fun (hf.hasFDerivAt.comp x.2 h).fderiv w

theorem Regular.of_holomorphic (hs : ∀ x ∈ U, ContDiffAt ℝ ∞ f x)
    (hd : ∀ x ∈ U, DifferentiableAt ℂ (fun z => f (x.1,z)) x.2) :
    Regular U f := by
  refine ⟨hs,?_⟩
  intro t ht w
  have h := (hs t ht).differentiableAt (by simp)
  rw [← vertical_derivative h,← vertical_derivative h,(hd t ht).fderiv_restrictScalars ℝ]
  exact map_smul (fderiv ℂ (fun z => f (t.1,z)) t.2) Complex.I w

theorem Regular.diff (hf : Regular U f) (hx : x ∈ U) : DifferentiableAt ℝ f x :=
  (hf.smooth x hx).differentiableAt (by simp)

theorem Regular.holomorphic (hf : Regular U f) (hx : x ∈ U) :
    DifferentiableAt ℂ (fun z => f (x.1,z)) x.2 := by
  have h := (hasFDerivAt_const (𝕜 := ℝ) x.1 x.2).prodMk (hasFDerivAt_id x.2)
  apply differentiableAt_complex_of_real ((hf.diff hx).hasFDerivAt.comp x.2 h).differentiableAt
  intro w
  simp only [Function.comp_def,id_eq]
  rw [vertical_derivative (hf.diff hx),vertical_derivative (hf.diff hx)]
  exact hf.cr x hx w

theorem Regular.vertical (hf : Regular U f) (hx : x ∈ U) (w : F) :
    fderiv ℂ (fun z => f (x.1,z)) x.2 w = fderiv ℝ f x (0,w) := by
  have h := vertical_derivative (hf.diff hx) w
  rw [(hf.holomorphic hx).fderiv_restrictScalars ℝ] at h
  exact h

theorem Regular.add (hf : Regular U f) (hg : Regular U g) : Regular U (f + g) :=
  .of_holomorphic (fun x hx => (hf.smooth x hx).add (hg.smooth x hx))
    (fun _ hx => (hf.holomorphic hx).add (hg.holomorphic hx))

theorem Regular.smul (hf : Regular U f) (c : ℂ) : Regular U (c • f) :=
  .of_holomorphic (fun x hx => (hf.smooth x hx).const_smul c)
    (fun _ hx => (hf.holomorphic hx).const_smul c)

theorem Regular.cut (hf : Regular U f) : Regular U ((U : Set (B × F)).indicator f) := by
  have eq (t : B × F) (ht : t ∈ U) :
      (U : Set (B × F)).indicator f =ᶠ[𝓝 t] f :=
    (U.isOpen.eventually_mem ht).mono fun _ h => Set.indicator_of_mem h f
  refine ⟨fun t ht => (hf.smooth t ht).congr_of_eventuallyEq (eq t ht),?_⟩
  intro t ht w
  rw [(eq t ht).fderiv_eq,hf.cr t ht]

/-- The ambient space of test functions. -/
def functions (U : Opens (B × F)) : Submodule ℂ (B × F → F) where
  carrier := {f | Regular U f ∧ ∀ x ∉ U, f x = 0}
  zero_mem' := ⟨.of_holomorphic (fun _ _ => contDiffAt_const)
    (fun _ _ => differentiableAt_const _),fun _ _ => rfl⟩
  add_mem' hf hg := ⟨hf.1.add hg.1,fun x hx => by simp [hf.2 x hx,hg.2 x hx]⟩
  smul_mem' c _ hf := ⟨hf.1.smul c,fun x hx => by simp [hf.2 x hx]⟩

def restrict (hf : Regular U f) : functions U :=
  ⟨(U : Set (B × F)).indicator f,hf.cut,fun _ hx => Set.indicator_of_notMem hx _⟩

theorem restrict_val (hf : Regular U f) (hx : x ∈ U) : (restrict hf).val x = f x :=
  Set.indicator_of_mem hx _

theorem functions_ext {φ ψ : functions U} (h : ∀ x ∈ U, φ.val x = ψ.val x) : φ = ψ := by
  apply Subtype.ext
  funext t
  by_cases ht : t ∈ U
  · exact h t ht
  · exact (φ.property.2 t ht).trans (ψ.property.2 t ht).symm

section Differential

theorem Regular.second (hf : Regular U f) (hx : x ∈ U) :
    DifferentiableAt ℝ (fderiv ℝ f) x :=
  ((hf.smooth x hx).fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero

/-- Differentiating the vertical Cauchy–Riemann equation in an
arbitrary direction, then interchanging the two derivatives. -/
theorem Regular.cr_second (hf : Regular U f) (hx : x ∈ U) (v : B × F) (w : F) :
    fderiv ℝ (fderiv ℝ f) x (0,Complex.I • w) v =
      Complex.I • fderiv ℝ (fderiv ℝ f) x (0,w) v := by
  have h (e : F) := (hf.second hx).hasFDerivAt.clm_apply
    (hasFDerivAt_const (𝕜 := ℝ) ((0:B),e) x)
  have eq : (fun t => fderiv ℝ f t (0,Complex.I • w)) =ᶠ[𝓝 x]
      fun t => Complex.I • fderiv ℝ f t (0,w) :=
    (U.isOpen.eventually_mem hx).mono fun t ht => hf.cr t ht w
  have e := DFunLike.congr_fun ((h (Complex.I • w)).unique
    (((h w).const_smul Complex.I).congr_of_eventuallyEq eq)) v
  have hs := ((hf.smooth x hx).isSymmSndFDerivAt (by simp)).eq
  rw [hs (0,Complex.I • w) v,hs (0,w) v]
  simpa only [add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, smul_apply, zero_apply,
    map_zero,zero_add] using e

/-- Derivative along the field with components (a,g). -/
def derive (a : B) (g f : B × F → F) (t : B × F) : F :=
  fderiv ℝ f t (a,g t)

theorem Regular.derive_d (hf : Regular U f) (hg : Regular U g) (hx : x ∈ U)
    (a : B) (v : B × F) :
    fderiv ℝ (derive a g f) x v =
      fderiv ℝ f x (0,fderiv ℝ g x v) + fderiv ℝ (fderiv ℝ f) x v (a,g x) := by
  have h := (hasFDerivAt_const (𝕜 := ℝ) a x).prodMk (hg.diff hx).hasFDerivAt
  exact DFunLike.congr_fun ((hf.second hx).hasFDerivAt.clm_apply h).fderiv v

theorem Regular.derive_regular (hf : Regular U f) (hg : Regular U g) (a : B) :
    Regular U (derive a g f) := by
  constructor
  · intro t ht
    exact ((hf.smooth t ht).fderiv_right (m := ∞) (by simp)).clm_apply
      (contDiffAt_const.prodMk (hg.smooth t ht))
  · intro t ht w
    rw [hf.derive_d hg ht,hf.derive_d hg ht,hg.cr t ht,hf.cr t ht,
      hf.cr_second ht,smul_add]

def realAct (a : B) (Z : functions U) : Module.End ℂ (functions U) where
  toFun φ := restrict (φ.property.1.derive_regular Z.property.1 a)
  map_add' φ ψ := by
    apply functions_ext
    intro t ht
    simp only [Submodule.coe_add,Pi.add_apply,restrict_val _ ht,derive,
      fderiv_add (φ.property.1.diff ht) (ψ.property.1.diff ht),add_apply]
  map_smul' c φ := by
    apply functions_ext
    intro t ht
    simp only [RingHom.id_apply,Submodule.coe_smul_of_tower,Pi.smul_apply,restrict_val _ ht,derive,
      fderiv_const_smul (φ.property.1.diff ht),smul_apply]

theorem realAct_val (a : B) (Z φ : functions U) (hx : x ∈ U) :
    (realAct a Z φ).val x = fderiv ℝ φ.val x (a,Z.val x) :=
  restrict_val (φ.property.1.derive_regular Z.property.1 a) hx

theorem realAct_derivative (a : B) (Z φ : functions U) (hx : x ∈ U) (v : B × F) :
    fderiv ℝ (realAct a Z φ).val x v =
      fderiv ℝ φ.val x (0,fderiv ℝ Z.val x v) +
      fderiv ℝ (fderiv ℝ φ.val) x v (a,Z.val x) := by
  have h : (realAct a Z φ).val =ᶠ[𝓝 x] derive a Z.val φ.val :=
    (U.isOpen.eventually_mem hx).mono fun _ ht => realAct_val a Z φ ht
  rw [h.fderiv_eq,φ.property.1.derive_d Z.property.1 hx]

attribute [local instance 100] LieRing.ofAssociativeRing

theorem realAct_bracket (a b : B) (Z W : functions U) :
    ⁅realAct a Z,realAct b W⁆ = realAct 0 (realAct a Z W - realAct b W Z) := by
  ext φ : 1
  apply functions_ext
  intro t ht
  change (realAct a Z (realAct b W φ)).val t - (realAct b W (realAct a Z φ)).val t = _
  rw [realAct_val _ _ _ ht,realAct_val _ _ _ ht,realAct_val _ _ _ ht,
    realAct_derivative _ _ _ ht,realAct_derivative _ _ _ ht,Submodule.coe_sub,Pi.sub_apply,
    realAct_val _ _ _ ht,realAct_val _ _ _ ht]
  have hs := ((φ.property.1.smooth t ht).isSymmSndFDerivAt (by simp)).eq
  rw [hs (a,Z.val t) (b,W.val t),add_sub_add_right_eq_sub,← map_sub]
  simp [Prod.mk_sub_mk]

end Differential

theorem realAct_add (a b : B) (Z W : functions U) :
    realAct (a + b) (Z + W) = realAct a Z + realAct b W := by
  apply LinearMap.ext
  intro φ
  apply functions_ext
  intro t ht
  simp only [LinearMap.add_apply,Submodule.coe_add,Pi.add_apply,realAct_val _ _ _ ht]
  exact map_add (fderiv ℝ φ.val t) (a,Z.val t) (b,W.val t)

theorem realAct_smul (r : ℝ) (a : B) (Z : functions U) :
    realAct (r • a) (r • Z) = r • realAct a Z := by
  apply LinearMap.ext
  intro φ
  apply functions_ext
  intro t ht
  simp only [LinearMap.smul_apply,Submodule.coe_smul_of_tower,Pi.smul_apply,realAct_val _ _ _ ht]
  exact map_smul (fderiv ℝ φ.val t) r (a,Z.val t)

@[simp] theorem realAct_zero (U : Opens (B × F)) :
    realAct 0 (0 : functions U) = 0 := by
  simpa using realAct_smul (0 : ℝ) (0 : B) (0 : functions U)

theorem realAct_split (a : B) (Z : functions U) :
    realAct a Z = realAct a (0 : functions U) + realAct 0 Z := by
  rw [← realAct_add,add_zero,zero_add]

theorem realAct_vertical (c : ℂ) (Z : functions U) : realAct 0 (c • Z) = c • realAct 0 Z := by
  apply LinearMap.ext
  intro φ
  apply functions_ext
  intro t ht
  simp only [LinearMap.smul_apply,Submodule.coe_smul_of_tower,Pi.smul_apply,realAct_val _ _ _ ht]
  rw [← φ.property.1.vertical ht,← φ.property.1.vertical ht,map_smul]

def coordinate (U : Opens (B × F)) : functions U :=
  restrict (f := Prod.snd) (.of_holomorphic (fun _ _ => contDiffAt_snd)
    (fun _ _ => differentiableAt_id))

theorem coordinate_val (hx : x ∈ U) : (coordinate U).val x = x.2 :=
  Set.indicator_of_mem hx _

theorem realAct_coord (a : B) (Z : functions U) : realAct a Z (coordinate U) = Z := by
  apply functions_ext
  intro t ht
  have e : (coordinate U).val =ᶠ[𝓝 t] Prod.snd :=
    (U.isOpen.eventually_mem ht).mono fun _ h => coordinate_val h
  rw [realAct_val _ _ _ ht,e.fderiv_eq]
  exact DFunLike.congr_fun (hasFDerivAt_snd (𝕜 := ℝ) (p := t)).fderiv _

end NonlinearBKNMorphism.Coupling.LocalField
