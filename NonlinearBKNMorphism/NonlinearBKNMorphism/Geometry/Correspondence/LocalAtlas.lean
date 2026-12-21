import NonlinearBKNMorphism.Geometry.Correspondence.ProjectableFields
import Mathlib.Tactic.Module

/-!
# Faithful action in adapted local coordinates

For a nonzero fiber model, the base probes determine the horizontal
symbol. The projected action of a field is recovered on the vertical
coordinate. Every bracket is vertical because the symbol is constant.
-/

noncomputable section
namespace NonlinearBKNMorphism.Coupling.LocalField

open Filter TopologicalSpace NonlinearHodge.PaperGeometry
open scoped ContDiff Topology

universe u v

variable {B F : Type u} [NormedAddCommGroup B] [NormedSpace ℂ B]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {U : Opens (B × F)} {x : B × F}

open NzLean.DifferentialGeometry.Lemma232 NzLean.ComplexGeometry.AssociatedBundle

variable {ι : Type v}

attribute [local instance 100] LieRing.ofAssociativeRing

def symbol (A : fields U ι) : B × B :=
  let h := A.property
  let a := h.choose
  let b := h.choose_spec.choose
  (a + Complex.I • b, a - Complex.I • b)

theorem symbol_projectable [Nontrivial F] (i : ι) (hx : x ∈ U)
    (a b : B) (Z : ι → functions U) :
    symbol (projectable a b Z) = (a + Complex.I • b,a - Complex.I • b) := by
  let A := projectable a b Z
  have h := A.property
  have e : op a b Z = op h.choose h.choose_spec.choose h.choose_spec.choose_spec.choose :=
    h.choose_spec.choose_spec.choose_spec
  obtain ⟨ha,hb,_⟩ := unique i hx e
  exact congrArg₂ (fun p q : B => (p + Complex.I • q,p - Complex.I • q)) ha.symm hb.symm

def patch (U : Opens (B × F)) (i : ι) : FieldChart B F (fields U ι) (functions U) where
  act := {
    toFun A := A.val i
    map_add' _ _ := rfl
    map_smul' _ _ := rfl
    map_lie' {_ _} := rfl }
  value := (functions U).subtype
  coord := coordinate U
  domain := U
  coordinate _ ht := coordinate_val ht
theorem base_derivative (φ : functions U) (ht : x ∈ U) (a : B) :
    fderiv ℝ (fun s => φ.val (s,x.2)) x.1 a = fderiv ℝ φ.val x (a,0) := by
  have h := (hasFDerivAt_id (𝕜 := ℝ) x.1).prodMk (hasFDerivAt_const x.2 x.1)
  exact DFunLike.congr_fun ((φ.property.1.diff ht).hasFDerivAt.comp x.1 h).fderiv a

theorem reconstruct (f : B → F) (s a b : B) :
    delta true f s (a + Complex.I • b) + delta false f s (a - Complex.I • b) =
      fderiv ℝ f s a + Complex.I • fderiv ℝ f s b := by
  simp only [delta,splitC,ite_true,Bool.false_eq_true,ite_false,coeff10,coeff01,
    smul_add,smul_sub,smul_smul,Complex.I_mul_I,neg_one_smul,map_add,map_sub,map_neg]
  module

theorem projectable_action (a b : B) (Z : ι → functions U) (i : ι) (φ : functions U)
    (ht : x ∈ U) :
    (op a b Z i φ).val x =
      delta true (fun s => φ.val (s,x.2)) x.1 (a + Complex.I • b) +
      delta false (fun s => φ.val (s,x.2)) x.1 (a - Complex.I • b) +
      fderiv ℂ (fun z => φ.val (x.1,z)) x.2 ((Z i).val x) := by
  rw [reconstruct,base_derivative φ ht,base_derivative φ ht,φ.property.1.vertical ht]
  simp only [op,LinearMap.add_apply,Submodule.coe_add,Pi.add_apply,LinearMap.smul_apply,
    Submodule.coe_smul_of_tower,Pi.smul_apply,realAct_val _ _ _ ht,Submodule.coe_zero,Pi.zero_apply]
  have h : (a,(Z i).val x) = ((a,0) : B × F) + (0,(Z i).val x) := by simp [Prod.mk_add_mk]
  rw [h,map_add]
  abel

def atlas [Nontrivial F] (i₀ : ι) (hx : x ∈ U) :
    FieldAtlas B F (fields U ι) (functions U) ι where
  patch := patch U
  functions _ φ h := functions_ext (fun t ht => h t ht)
  faithful A _ h := Subtype.ext (funext h)
  symbol := symbol
  abelian A D := by
    obtain ⟨a,b,Z,hA⟩ := A.property
    obtain ⟨c,d,W,hD⟩ := D.property
    have ha : A = projectable a b Z := Subtype.ext hA
    have hd : D = projectable c d W := Subtype.ext hD
    rw [ha,hd,projectable_lie,vertical,symbol_projectable i₀ hx]
    simp
  action i A φ t ht := by
    obtain ⟨a,b,Z,hA⟩ := A.property
    have ha : A = projectable a b Z := Subtype.ext hA
    rw [ha,symbol_projectable i₀ hx]
    change (op a b Z i φ).val t = _ + _ +
      fderiv ℂ (fun z => φ.val (t.1,z)) t.2 ((op a b Z i (coordinate U)).val t)
    rw [op_coord]
    exact projectable_action a b Z i φ ht

theorem atlas_coeff [Nontrivial F] (i₀ : ι) (hx : x ∈ U) (a b : B) (Z : ι → functions U)
    (i : ι) : ((atlas i₀ hx).patch i).coeff (projectable a b Z) = (Z i).val :=
  congrArg Subtype.val (op_coord a b Z i)

end NonlinearBKNMorphism.Coupling.LocalField
