import ComplexFiberBundle.Geometry.ComplexBundles.FiberProductCharts
import ComplexFiberBundle.Geometry.ComplexBundles.FiberHolomorphicAtlas

/-! # Anchor-free Kodaira–Spencer homomorphism of each fiber -/

noncomputable section
open CategoryTheory TopologicalSpace
open scoped Manifold

namespace NonlinearHodge.PaperGeometry.AdaptedFrames.Calculus
open CoverDolbeault

universe u
variable {X S E B V ι : Type u}
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V]
  [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace S] [ChartedSpace B S]
  {f : X → S} {U : OpenCover X ι} [FiniteDimensional ℂ B] [FiniteDimensional ℂ V]
  {k : Atlas (E := E) (B := B) f U V} (C : Calculus k) (s : S)
local notation "F" => TopCat.of (Atlas.Fiber f s)

/-- Vector fields on the fiber which are holomorphic in all slice charts.
The predicate also makes sense when the fiber is empty. -/
def fiberTangentSections (hinv : k.InverseHolomorphic) :
    TangentSheaves.RegularSections (X := F) (SliceTangent (k := k) s) where
  pred {O} t := ∀ a : Atlas.Fiber f s, (sliceTangentSections s a hinv).pred t
  res i t ht a := (sliceTangentSections s a hinv).res i t (ht a)
  locality t ht a := by
    apply (sliceTangentSections s a hinv).locality
    intro x
    obtain ⟨R,hR,j,h⟩ := ht x
    exact ⟨R,hR,j,h a⟩
  zero_mem O a := (sliceTangentSections s a hinv).zero_mem O
  add_mem h₁ h₂ a := (sliceTangentSections s a hinv).add_mem (h₁ a) (h₂ a)
  neg_mem h a := (sliceTangentSections s a hinv).neg_mem (h a)

/-- An arbitrary point of a nonempty fiber induces the identity
isomorphism on the sheaves of holomorphic tangent fields. -/
def fiberTangentSectionsIso (hinv : k.InverseHolomorphic) (a : Atlas.Fiber f s) :
    (sliceTangentSections s a hinv).sheaf ≅ (fiberTangentSections s hinv).sheaf where
  hom := (sliceTangentSections s a hinv).map _ (fun _ => AddMonoidHom.id _)
    (fun _ h _ => h)
  inv := (fiberTangentSections s hinv).map _ (fun _ => AddMonoidHom.id _)
    (fun _ h => h a)
  hom_inv_id := by ext; rfl
  inv_hom_id := by ext; rfl

local instance : HasExt.{u+1} (SheafComparison.AbSheaf.{u,u} F) :=
  SheafComparison.standardHasExt F

def toFiberTangentH1 (hinv : k.InverseHolomorphic) (a : Atlas.Fiber f s) :
    Sheaf.H.{u+1} (sliceTangentSections s a hinv).sheaf 1 ≃+
      Sheaf.H.{u+1} (fiberTangentSections s hinv).sheaf 1 :=
  ((CategoryTheory.Abelian.extFunctorObj (SheafComparison.IntegerSheaf.{u,u} F) 1).mapIso
    (fiberTangentSectionsIso s hinv a)).addCommGroupIsoToAddEquiv

/-- The map sending a base tangent direction to its constant section of
the restricted base tangent bundle is additive. -/
def constantBaseHom (a : Atlas.Fiber f s) :
    TangentSpace 𝓘(ℂ,B) s →+ (fiberTangentSequence (k := k) s a).base.sections ⊤ where
  toFun := constantBaseVector (k := k) s a
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Additivity of the connecting morphism and functoriality of the
coefficient sheaf produce the Kodaira–Spencer additive homomorphism. -/
def kodairaSpencerHomAt (a : Atlas.Fiber f s) :
    TangentSpace 𝓘(ℂ,B) s →+ Sheaf.H.{u+1} (fiberTangentSections s C.inverseHol).sheaf 1 :=
  (toFiberTangentH1 s C.inverseHol a).toAddMonoidHom.comp
    ((toSliceTangentH1 s a C.inverseHol).toAddMonoidHom.comp
      ((SignedDolbeaultClass.boundaryHom.{u,u+1} (C.fiberTangentSequence_shortExact s a)).comp
        (constantBaseHom (k := k) s a)))

theorem kodairaSpencerHomAt_apply (a : Atlas.Fiber f s) (v : TangentSpace 𝓘(ℂ,B) s) :
    C.kodairaSpencerHomAt s a v = toFiberTangentH1 s C.inverseHol a
      (C.intrinsicKodairaSpencerAt s a v) := rfl

open scoped Classical in
/-- The base point s determines a homomorphism even for an empty fiber.
For a nonempty fiber all local choices give the same homomorphism. -/
def fiberKodairaSpencer :
    TangentSpace 𝓘(ℂ,B) s →+ Sheaf.H.{u+1} (fiberTangentSections s C.inverseHol).sheaf 1 :=
  if h : Nonempty (Atlas.Fiber f s) then C.kodairaSpencerHomAt s h.some else 0

theorem fiberKodairaSpencer_eq (a : Atlas.Fiber f s) :
    C.fiberKodairaSpencer s = C.kodairaSpencerHomAt s a := by
  rw [fiberKodairaSpencer, dif_pos ⟨a⟩]
  rfl

/-- The relative holomorphicity conclusion of Theorem 1.1 is the
vanishing of the entire homomorphism at every base point. -/
theorem fiberKodairaSpencer_eq_zero (smooth : k.SmoothCoordinateMatrices (M := C.smoothHom) C.inverseHol)
    (nabla : C.PureConnection) (relative : C.RelativelyHolomorphic nabla) :
    C.fiberKodairaSpencer s = 0 := by
  classical
  by_cases h : Nonempty (Atlas.Fiber f s)
  · obtain ⟨a⟩ := h
    rw [C.fiberKodairaSpencer_eq s a]
    ext v
    rw [C.kodairaSpencerHomAt_apply, C.intrinsicKodairaSpencerAt_eq_zero s a smooth nabla relative v,
      map_zero]
    rfl
  · rw [fiberKodairaSpencer, dif_neg h]

/-- Product compatibility along a fiber annihilates the actual
anchor-free homomorphism, including when the fiber is empty. -/
theorem fiberKodairaSpencer_eq_zero_of_productCharts (h : ProductChartsAlong (k := k) s) :
    C.fiberKodairaSpencer s = 0 := by
  classical
  by_cases hex : Nonempty (Atlas.Fiber f s)
  · obtain ⟨a⟩ := hex
    rw [C.fiberKodairaSpencer_eq s a]
    ext v
    rw [C.kodairaSpencerHomAt_apply,
      C.intrinsicKodairaSpencerAt_eq_zero_of_productCharts s a h v, map_zero]
    rfl
  · rw [fiberKodairaSpencer, dif_neg hex]

end NonlinearHodge.PaperGeometry.AdaptedFrames.Calculus
