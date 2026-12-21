import NonlinearBKNMorphism.Geometry.AtiyahClass.ClosedCurvature
import NonlinearBKNMorphism.Geometry.DolbeaultOperators.GlobalDolbeault
import NonlinearBKNMorphism.Cohomology.KodairaSpencer.SplittingCochains
import NonlinearBKNMorphism.Geometry.ComplexBundles.TangentForms

/-!
# Theorem 3.5 in the total complex of the tangent sequence

The (0,1)-form is singled out by its independently computed curvature
components in the local frames. Its existence, global regularity and
closedness are consequences. The independence statements compare classes
for the same presentation of the complex.
-/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000

namespace NonlinearHodge.PaperGeometry.Theorem35

open TopologicalSpace CoverDolbeault SplittingCochains
open scoped Manifold

universe u

variable {X S E B V ι A : Type u}
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V]
  [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace S] [ChartedSpace B S]

/-- A presentation of the smooth and holomorphic sections, the bundle
Dolbeault operators, and a cover with local holomorphic lifts of df.
The geometric one- and two-form fibers are fixed in the type. -/
structure Presentation (f : X → S) (U : OpenCover X ι) (V A : Type u) [TopologicalSpace V] where
  smoothHom : Forms (Ambient (E := E) (B := B) f)
  holHom : Forms (Ambient (E := E) (B := B) f)
  holSmooth : ∀ O, holHom.regular O ≤ smoothHom.regular O
  sigma : LocalSplittings (E := E) (B := B) (f := f) U holHom
  oneForms : Forms (TangentForms.Omega01 (E := E) (B := B) f)
  twoForms : Forms (TangentForms.Omega02 (E := E) (B := B) f)
  dbar : DolbeaultData (verticalForms (E := E) (B := B) (f := f) smoothHom) oneForms twoForms
  holKernel : KillsHolomorphic dbar holHom
  locality : GlobalDolbeault.LocalRegularity U oneForms
  frames : CurvatureRepresentative.Frames U (TangentSequence.Coefficient (E := E) (B := B) f)
    (TangentForms.Omega01 (E := E) (B := B) f) B V A

namespace Presentation

variable {f : X → S} {U : OpenCover X ι}
variable (P : Presentation (E := E) (B := B) f U V A)

abbrev Connection := SmoothConnection (E := E) (B := B) (f := f) P.smoothHom

abbrev cechExtension := extensionClass P.holSmooth P.sigma P.dbar P.holKernel

variable (nabla : P.Connection) (slope : (i : ι) → U.U i → B → V)

/-- A tensor has the chartwise KS and horizontal curvature components of
Proposition 2.27, with the holomorphic 1-form moved to the right. -/
abbrev IsCurvature (r : GlobalDolbeault.Closed P.dbar) : Prop :=
  P.frames.Represents (correction P.holSmooth P.sigma nabla) slope
    (fun x => r.val.val ⟨x, trivial⟩)

variable (chartRule : P.frames.Compatible P.dbar)
include chartRule

theorem existsUnique_closedCurvature :
    ∃! r : GlobalDolbeault.Closed P.dbar, P.IsCurvature nabla slope r := by
  let γ := correction P.holSmooth P.sigma nabla
  have glue := CurvatureRepresentative.Frames.glues_of_splitting_cocycle P.dbar γ
    (cocycle P.holSmooth P.sigma) (delta_correction P.holSmooth P.sigma nabla)
    (cocycle_holomorphic P.holSmooth P.sigma P.dbar P.holKernel)
  exact P.frames.existsUnique_closed_global chartRule γ slope glue P.locality

/-- The unique closed form with the specified curvature components. -/
def curvatureForm : GlobalDolbeault.Closed P.dbar :=
  Classical.choose (P.existsUnique_closedCurvature nabla slope chartRule)

theorem curvatureForm_spec :
    P.IsCurvature nabla slope (P.curvatureForm nabla slope chartRule) :=
  (Classical.choose_spec (P.existsUnique_closedCurvature nabla slope chartRule)).1

/-- Independence from any choice of construction of the field with these components. -/
theorem eq_curvatureForm {r : GlobalDolbeault.Closed P.dbar} (h : P.IsCurvature nabla slope r) :
    r = P.curvatureForm nabla slope chartRule :=
  (Classical.choose_spec (P.existsUnique_closedCurvature nabla slope chartRule)).2 r h

/-- The class of the global tensor in the ordinary global Dolbeault quotient. -/
def curvatureClass : GlobalDolbeault.H1 P.dbar :=
  GlobalDolbeault.classOf P.dbar (P.curvatureForm nabla slope chartRule)

/-- The Čech class of the actual tangent splittings equals the natural image
of the global Dolbeault curvature class. No comparison with derived sheaf
cohomology enters this identity. -/
theorem in_total :
    P.cechExtension = GlobalDolbeault.globalToTotal U P.dbar
      (P.curvatureClass nabla slope chartRule) := by
  let r := P.curvatureForm nabla slope chartRule
  have spec := P.curvatureForm_spec nabla slope chartRule
  have localForm : (bicomplex U P.dbar).dbar0 (correction P.holSmooth P.sigma nabla) =
      GlobalDolbeault.toCover U P.oneForms r.val :=
    P.frames.toCover_of_represents chartRule (r := r) spec
  exact class_eq_curvature P.holSmooth P.sigma nabla P.dbar P.holKernel _ localForm

end Presentation
end NonlinearHodge.PaperGeometry.Theorem35
