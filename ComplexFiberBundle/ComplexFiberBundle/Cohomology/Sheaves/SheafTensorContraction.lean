import ComplexFiberBundle.Cohomology.TensorProducts.FramedProjectionFormula

/-! # Tensor contraction of holomorphic sections on the total space

Over each open set the ring is the holomorphic functions on that open of X.
Pointwise contraction is balanced over this ring before any local tangent
basis is chosen.
-/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 100000

open CategoryTheory TopologicalSpace
open scoped Manifold TensorProduct

namespace NonlinearHodge.PaperGeometry.AdaptedFrames.Atlas

open CoverDolbeault HolomorphicFrames

universe u
variable {X S E B V ι : Type u}
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℂ V]
  [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace S] [ChartedSpace B S]
  {f : X → S} {U : OpenCover X ι} (k : Atlas (E := E) (B := B) f U V)

local notation "df" => TangentSequence.projection (E := E) (B := B) f

/-- Sections of the pulled-back cotangent bundle in the dual base frames on X. -/
def pulledCotangent :=
  regularSections (E := E) (dualFrames k.baseFrame)

variable (O : Opens X)

local notation "R" => ↥(holomorphicScalars E O)
local notation "Ω" => (k.pulledCotangent.sections O)
local notation "T" => (k.verticalFields.sections O)
local notation "H" => (k.holomorphicSequence.coefficient.sections O)

instance pulledCotangentSectionModule : Module R Ω :=
  sectionModule (𝟙 (TopCat.of X)) k.pulledCotangent O (fun a s =>
    regular_smul_pull (𝟙 (TopCat.of X)) (dualFrames k.baseFrame) mdifferentiable_id a s.property)

instance verticalSectionModule : Module R T :=
  sectionModule (𝟙 (TopCat.of X)) k.verticalFields O (fun a s =>
    regular_smul_pull (𝟙 (TopCat.of X)) k.totalFrame mdifferentiable_id a
      (s := fun x => (s.val x).val) s.property)

instance coefficientSectionModule : Module R H :=
  sectionModule (𝟙 (TopCat.of X)) k.holomorphicSequence.coefficient O (fun a s =>
    regular_smul_pull (𝟙 (TopCat.of X)) (homFrames k.baseFrame k.totalFrame) mdifferentiable_id a
      (s := fun x => TangentSheaves.inclusionAt df x.val (s.val x)) s.property)

/-- The algebraic tensor of the two section modules on an arbitrary open of X. -/
abbrev sectionTensor := Ω ⊗[R] T

private def rankOneSection (q : Ω) (v : T) : H :=
  ⟨fun x => (q.val x).smulRight (v.val x),
    regular_rankOne k.totalFrame k.baseFrame (a := fun x => (v.val x).val) q.property v.property⟩

private abbrev moduleOnLinearMaps (R' M N : Type*) [CommRing R'] [AddCommGroup M] [AddCommGroup N]
    [Module R' M] [Module R' N] : Module R' (M →ₗ[R'] N) := inferInstance

local instance contractTensorModuleOnMaps : Module R (T →ₗ[R] H) := moduleOnLinearMaps R T H

/-- The balanced O_X(O)-bilinear map (q,v) ↦ (w ↦ q(w) v). -/
def sectionPairing : Ω →ₗ[R] T →ₗ[R] H where
  toFun q :=
    { toFun := k.rankOneSection O q
      map_add' a b := by
        apply Subtype.ext
        funext x
        apply LinearMap.ext
        intro w
        exact smul_add (q.val x w) (a.val x) (b.val x)
      map_smul' r v := by
        apply Subtype.ext
        funext x
        apply LinearMap.ext
        intro w
        exact smul_comm (q.val x w) (r.val x) (v.val x) }
  map_add' a b := by
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    funext x
    apply LinearMap.ext
    intro w
    exact add_smul (a.val x w) (b.val x w) (v.val x)
  map_smul' r a := by
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    funext x
    apply LinearMap.ext
    intro w
    exact mul_smul (r.val x) (a.val x w) (v.val x)

/-- Pointwise tensor contraction, linear over the holomorphic functions on O. -/
def contractTensor : k.sectionTensor O →ₗ[R] H :=
  TensorProduct.lift (k.sectionPairing O)

@[simp] theorem contractTensor_tmul (q : Ω) (v : T) (x : O)
    (w : TangentSpace 𝓘(ℂ,B) (f x.val)) :
    (k.contractTensor O (q ⊗ₜ[R] v)).val x w = q.val x w • v.val x := rfl

/-- Restriction of contraction on generators, for an arbitrary inclusion of opens. -/
theorem contractTensor_tmul_restrict {D : Opens X} (h : D ≤ O) (q : Ω) (v : T) :
    k.holomorphicSequence.coefficient.presheaf.map (homOfLE h).op
      (k.contractTensor O (q ⊗ₜ[R] v)) =
    k.contractTensor D ((k.pulledCotangent.presheaf.map (homOfLE h).op q) ⊗ₜ[↥(holomorphicScalars E D)]
      (k.verticalFields.presheaf.map (homOfLE h).op v)) := rfl

end NonlinearHodge.PaperGeometry.AdaptedFrames.Atlas
