import ComplexFiberBundle.Geometry.AdaptedFrames.AtlasRegularIndependence
import ComplexFiberBundle.Geometry.AtiyahClass.AdaptedCurvatureImage

/-! # The intrinsic extension class and independence of the adapted atlas -/

noncomputable section
open CategoryTheory TopologicalSpace
open scoped Manifold
namespace NonlinearHodge.PaperGeometry
universe u

namespace TangentSheaves.RegularSections
/-- Equality of the local section predicates identifies the sheaves with
the same underlying families of vector spaces. -/
theorem eq_of_pred_iff {X : TopCat.{u}} {F : X → Type u} [∀ x, AddCommGroup (F x)]
    (P Q : RegularSections F) (h : ∀ (O : Opens X) (s : (x : O) → F x),
      P.pred s ↔ Q.pred s) : P = Q := by
  obtain ⟨⟨⟨p, pr⟩, pl⟩, pz, pa, pn⟩ := P
  obtain ⟨⟨⟨q, qr⟩, ql⟩, qz, qa, qn⟩ := Q
  have e : @p = @q := by funext O s; exact propext (h O s)
  cases e
  rfl
end TangentSheaves.RegularSections

namespace AdaptedFrames.Atlas
open CoverDolbeault
variable {X S E B V ι κ : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V]
  [FiniteDimensional ℂ B] [FiniteDimensional ℂ V]
  [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace S] [ChartedSpace B S]
  {f : X → S} {U : OpenCover X ι} {W : OpenCover X κ}
  (k : Atlas (E := E) (B := B) f U V) (l : Atlas (E := E) (B := B) f W V)

/-- Two adapted atlases for the same differential define the same
holomorphic tangent sequence: all its holomorphic section spaces agree
on every open. No overlap equality between sheaves is assumed. -/
theorem holomorphicSequence_eq_of_atlas (hk : k.InverseHolomorphic) (hl : l.InverseHolomorphic) :
    k.holomorphicSequence = l.holomorphicSequence := by
  have ha : k.holomorphicSequence.ambient = l.holomorphicSequence.ambient :=
    TangentSheaves.RegularSections.eq_of_pred_iff _ _ (fun O s =>
      ⟨k.regular_tangentHom_of_atlas l hk hl, l.regular_tangentHom_of_atlas k hl hk⟩)
  have hb : k.holomorphicSequence.base = l.holomorphicSequence.base :=
    TangentSheaves.RegularSections.eq_of_pred_iff _ _ (fun O s =>
      ⟨k.regular_baseEnd_of_atlas l hk hl, l.regular_baseEnd_of_atlas k hl hk⟩)
  have extensionality (P Q : TangentConnecting.Sequence (E := E) (B := B) f)
      (ep : P.ambient = Q.ambient) (eb : P.base = Q.base) : P = Q := by
    cases P
    cases Q
    cases ep
    cases eb
    rfl
  exact extensionality _ _ ha hb

local instance atlasComparisonHasExt : HasExt.{u+1} (SheafComparison.AbSheaf.{u,u} X) := SheafComparison.standardHasExt X
local instance atlasComparisonFiniteTangent : ∀ x : X, FiniteDimensional ℂ (TangentSpace 𝓘(ℂ,B) (f x)) :=
  fun _ => (inferInstance : FiniteDimensional ℂ B)

private abbrev Seq := TangentConnecting.Sequence (E := E) (B := B) f
private abbrev H (D : Seq (E := E) (B := B) (f := f)) := Sheaf.H.{u+1} D.tensorCoefficient.sheaf 1

/-- Identification of the degree-one tensor-coefficient groups by the
proven equality of the two underlying sheaf sequences. -/
def transportTensorClass (hk : k.InverseHolomorphic) (hl : l.InverseHolomorphic)
    (v : H k.holomorphicSequence) : H l.holomorphicSequence :=
  cast (congrArg H (k.holomorphicSequence_eq_of_atlas l hk hl)) v

omit [NormedSpace ℝ B] [IsScalarTower ℝ ℂ B] in
private theorem transport_boundary (D D' : Seq (E := E) (B := B) (f := f)) (e : D = D')
    (h : D.shortComplex.ShortExact) (h' : D'.shortComplex.ShortExact) :
    cast (congrArg H e)
      (D.toTensorH1 (SheafComparison.boundaryOfSection.{u,u,u+1} h D.identity)) =
      D'.toTensorH1 (SheafComparison.boundaryOfSection.{u,u,u+1} h' D'.identity) := by
  cases e
  rfl

/-- The holomorphic tangent sequence is short exact on the given atlas
before any smooth forms or connection are chosen. -/
theorem intrinsicTangentSequence_shortExact (hk : k.InverseHolomorphic) :
    k.holomorphicSequence.shortComplex.ShortExact :=
  TangentConnecting.shortExact k.holomorphicSequence
    (k.splittings k.holomorphicHomForms (k.standardRegular (k.homFrameTransitions hk)))
    k.regularPrecomposition

/-- The tensor-valued extension class of the holomorphic tangent sequence
without any choice of Dolbeault calculus. -/
def atlasAtiyahClass (hk : k.InverseHolomorphic) : H k.holomorphicSequence :=
  k.holomorphicSequence.toTensorH1
    (SheafComparison.boundaryOfSection.{u,u,u+1} (k.intrinsicTangentSequence_shortExact hk)
      k.holomorphicSequence.identity)

theorem atlasAtiyahClass_eq (hk : k.InverseHolomorphic) (hl : l.InverseHolomorphic) :
    k.transportTensorClass l hk hl (k.atlasAtiyahClass hk) = l.atlasAtiyahClass hl :=
  transport_boundary _ _ (k.holomorphicSequence_eq_of_atlas l hk hl)
    (k.intrinsicTangentSequence_shortExact hk) (l.intrinsicTangentSequence_shortExact hl)

variable {k l}
variable (C : Calculus k) (D : Calculus l)

theorem atlasAtiyahClass_eq_extensionClass : k.atlasAtiyahClass C.inverseHol = C.extensionClass := rfl

/-- The identity section and the sheaf connecting map determine the class
independently of either choice of adapted atlas or analytic calculus. -/
theorem extensionClass_independent_of_atlas :
    k.transportTensorClass l C.inverseHol D.inverseHol C.extensionClass = D.extensionClass :=
  transport_boundary k.holomorphicSequence l.holomorphicSequence
    (k.holomorphicSequence_eq_of_atlas l C.inverseHol D.inverseHol)
    (TangentConnecting.shortExact k.holomorphicSequence C.presentation.sigma k.regularPrecomposition)
    (TangentConnecting.shortExact l.holomorphicSequence D.presentation.sigma l.regularPrecomposition)

/-- The curvature classes calculated from independently chosen connections,
atlases and Dolbeault models agree in the intrinsic coefficient cohomology. -/
theorem curvatureClass_independent_of_atlas
    (hC : C.ImageAnalysis) (hD : D.ImageAnalysis) (n : C.PureConnection) (m : D.PureConnection) :
    k.transportTensorClass l C.inverseHol D.inverseHol (C.curvatureClassViaImage hC n) =
      D.curvatureClassViaImage hD m := by
  rw [← C.theorem_3_5_image hC n, ← D.theorem_3_5_image hD m]
  exact extensionClass_independent_of_atlas C D

end AdaptedFrames.Atlas
end NonlinearHodge.PaperGeometry
