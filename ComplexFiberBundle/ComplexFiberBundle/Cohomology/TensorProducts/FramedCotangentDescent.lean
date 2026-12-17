import ComplexFiberBundle.Cohomology.TensorProducts.FramedProjectionFormula
import ComplexFiberBundle.Geometry.AtiyahClass.BaseCurvatureClass
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

/-! # Cotangent sections and descent of the finite-frame projection formula -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 700000
open CategoryTheory TopologicalSpace
open scoped Manifold TensorProduct
namespace NonlinearHodge.PaperGeometry.AdaptedFrames.Atlas.BaseTangentFrame

open CoverDolbeault HolomorphicFrames

universe u
variable {X S E B V ι κ : Type u}
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℂ V]
  [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace S] [ChartedSpace B S]
  {f : X → S} {U : OpenCover X ι} {k : Atlas (E := E) (B := B) f U V}
  {O : Opens S} {n : ℕ} (b : BaseTangentFrame k O n)
  {T : OpenCover S κ}
  (A : Frames (X := TopCat.of S) T (fun s => TangentSpace 𝓘(ℂ,B) s) B)

local notation "R" => ↥(holomorphicScalars B O)
local notation "Ω" => regularSections (E := B) (dualFrames A)
local notation "ΩO" => TangentSheaves.RegularSections.sections Ω O
local notation "pre" => framePreimage k

/-- The finite frame and its dual are holomorphic in a base tangent atlas. -/
structure HolomorphicOnBase : Prop where
  vectors (i : Fin n) : Regular (E := B) A (fun s : O => b.basis s i)
  covectors (i : Fin n) : Regular (E := B) (dualFrames A) (fun s : O => (b.basis s).coord i)

variable {b A} (h : HolomorphicOnBase b A)

namespace HolomorphicOnBase

variable (A O) in
instance cotangentSectionModule : Module R ΩO :=
  sectionModule (𝟙 (TopCat.of S)) Ω O (fun a s =>
    regular_smul_pull (𝟙 (TopCat.of S)) (dualFrames A) mdifferentiable_id a
      (s := s.val) s.property)

def cotangentCoordinates (a : ΩO) (i : Fin n) : R :=
  ⟨fun s => a.val s (b.basis s i), scalarRegular_pair A a.property (h.vectors i)⟩

private def coframe (i : Fin n) : ΩO := ⟨fun s => (b.basis s).coord i,h.covectors i⟩

private def formEval (s : O) (w : TangentSpace 𝓘(ℂ,B) s.val) : ΩO →+ ℂ where
  toFun a := a.val s w
  map_zero' := rfl
  map_add' _ _ := rfl

private def actForm (r : R) (q : ΩO) : ΩO := (cotangentSectionModule (A := A) (O := O)).smul r q

private def actField (r : R) (v : k.verticalFields.sections (pre O)) :
    k.verticalFields.sections (pre O) := (fieldSectionModule k O).smul r v

private def combine (a : Fin n → R) : ΩO := ∑ i, actForm (a i) (h.coframe i)

private theorem combine_apply (a : Fin n → R) (s : O) (w : TangentSpace 𝓘(ℂ,B) s.val) :
    (h.combine a).val s w = ∑ i, (a i).val s * (b.basis s).repr w i := by
  change formEval (A := A) s w (∑ i, actForm (a i) (h.coframe i)) = _
  rw [map_sum]
  rfl

def cotangentCoordinatesEquiv : ΩO ≃ₗ[R] (Fin n → R) where
  toFun := h.cotangentCoordinates
  invFun := h.combine
  left_inv a := by
    apply Subtype.ext
    funext s
    apply (b.basis s).ext
    intro j
    rw [h.combine_apply]
    simp [cotangentCoordinates,Finsupp.single_apply]
  right_inv a := by
    funext j
    apply Subtype.ext
    funext s
    change (h.combine a).val s (b.basis s j) = _
    rw [h.combine_apply]
    simp [Finsupp.single_apply]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Actual holomorphic base one-forms and the actual direct image of vertical fields,
tensored over the holomorphic functions on this framed open. -/
def cotangentProjectionFormula :
    ΩO ⊗[R] (k.verticalFields.sections (pre O)) ≃ₗ[R]
      k.holomorphicSequence.coefficient.sections (pre O) :=
  TensorProduct.congr (h.cotangentCoordinatesEquiv ≪≫ₗ (Pi.basisFun R (Fin n)).constr R)
    (LinearEquiv.refl R _) ≪≫ₗ b.projectionFormula

/-- On pure tensors the projection formula is evaluation of the base one-form
times the vertical field at each point in its inverse image. -/
theorem cotangentProjectionFormula_tmul (q : ΩO) (v : k.verticalFields.sections (pre O))
    (x : pre O) (w : TangentSpace 𝓘(ℂ,B) (f x.val)) :
    ((h.cotangentProjectionFormula (q ⊗ₜ[R] v)).val x) w =
      q.val ⟨f x.val,x.property⟩ w • v.val x := by
  have col (i : Fin n) : b.column (h.cotangentProjectionFormula (q ⊗ₜ[R] v)) i =
      actField (h.cotangentCoordinates q i) v := by
    unfold cotangentProjectionFormula
    rw [LinearEquiv.trans_apply, TensorProduct.congr_tmul, column_projectionFormula,
      dualTensorHom_apply, LinearEquiv.trans_apply, Module.Basis.constr_basis]
    rfl
  have he : (h.cotangentProjectionFormula (q ⊗ₜ[R] v)).val x =
      (q.val ⟨f x.val,x.property⟩).smulRight (v.val x) := by
    apply (b.basis ⟨f x.val,x.property⟩).ext
    intro i
    exact congrArg (fun s : k.verticalFields.sections (pre O) => s.val x) (col i)
  exact congrArg (fun L => L w) he

/-- The local contraction is independent of the chosen holomorphic tangent frame. -/
theorem cotangentProjectionFormula_independent {m : ℕ} {c : BaseTangentFrame k O m}
    (hc : HolomorphicOnBase c A)
    (t : ΩO ⊗[R] (k.verticalFields.sections (pre O))) :
    h.cotangentProjectionFormula t = hc.cotangentProjectionFormula t := by
  induction t using TensorProduct.induction_on with
  | zero => exact h.cotangentProjectionFormula.map_zero.trans hc.cotangentProjectionFormula.map_zero.symm
  | tmul q v =>
    apply Subtype.ext
    funext x
    apply LinearMap.ext
    intro w
    rw [h.cotangentProjectionFormula_tmul, hc.cotangentProjectionFormula_tmul]
  | add a c ha hcg => rw [h.cotangentProjectionFormula.map_add,hc.cotangentProjectionFormula.map_add,ha,hcg]

include h in
theorem transitionCoefficient_regular {c : BaseTangentFrame k O n}
    (hc : HolomorphicOnBase c A) (i j : Fin n) :
    ScalarRegular (B := B) O (fun s => (b.basis s).repr (c.basis s j) i) :=
  scalarRegular_pair A (h.covectors i) (hc.vectors j)

/-- Restrict both holomorphicity tests to a smaller base open. -/
def restrict {D : Opens S} (j : D ≤ O) : HolomorphicOnBase (b.restrict j) A where
  vectors i := regular_restrict A j _ (h.vectors i)
  covectors i := regular_restrict (dualFrames A) j _ (h.covectors i)

end HolomorphicOnBase

/-- The actual tensor of section modules on a framed open. -/
abbrev localTensor (k : Atlas (E := E) (B := B) f U V)
    (A : Frames (X := TopCat.of S) T (fun s => TangentSpace 𝓘(ℂ,B) s) B) (O : Opens S) :=
  (regularSections (E := B) (dualFrames A)).sections O ⊗[holomorphicScalars B O]
    k.verticalFields.sections (framePreimage k O)

/-- Compatible tensors on a cover by framed opens glue uniquely in the direct image Hom sheaf.
Compatibility is tested at each point of the inverse image of a pairwise overlap. -/
theorem glue_localTensors {J : Type u} (D : J → Opens S) (incl : ∀ j, D j ≤ O)
    (cover : O ≤ iSup D) (frames : ∀ j, BaseTangentFrame k (D j) n)
    (baseHol : ∀ j, HolomorphicOnBase (frames j) A)
    (t : ∀ j, localTensor k A (D j))
    (agree : ∀ i j (x : X) (xi : f x ∈ D i) (xj : f x ∈ D j),
      ((baseHol i).cotangentProjectionFormula (t i)).val ⟨x,xi⟩ =
      ((baseHol j).cotangentProjectionFormula (t j)).val ⟨x,xj⟩) :
    ∃! a : k.holomorphicSequence.coefficient.sections (pre O), ∀ j,
      k.holomorphicSequence.coefficient.presheaf.map
        (homOfLE (show pre (D j) ≤ pre O from fun _ hy => incl j hy)).op a =
      (baseHol j).cotangentProjectionFormula (t j) := by
  let F : TopCat.Sheaf AddCommGrpCat (TopCat.of S) :=
    (BaseObstruction.directImage (frameBaseMap k)).obj k.holomorphicSequence.coefficient.sheaf
  apply F.existsUnique_gluing' D O (fun j => homOfLE (incl j)) cover
    (fun j => (baseHol j).cotangentProjectionFormula (t j))
  intro i j
  apply Subtype.ext
  funext x
  exact agree i j x.val x.property.1 x.property.2

end NonlinearHodge.PaperGeometry.AdaptedFrames.Atlas.BaseTangentFrame
