import ComplexFiberBundle.Geometry.AtiyahClass.TangentCurvatureClass

/-! # Change of the global curvature form under a change of connection -/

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

namespace Presentation

variable {f : X → S} {U : OpenCover X ι}
variable (P : Presentation (E := E) (B := B) f U V A)
local notation "M" => verticalForms (E := E) (B := B) (f := f) P.smoothHom

/-- The global vertical-valued difference of two smooth lifts. -/
def connectionDifference (n m : P.Connection) : Section M ⊤ :=
  ⟨fun x => Splittings.difference (n.lift x.val) (m.lift x.val), by
    exact (P.smoothHom.regular ⊤).sub_mem m.regular n.regular⟩

omit [NormedSpace ℝ B] [IsScalarTower ℝ ℂ B] [NormedSpace ℝ V] [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V] in
theorem restrict_connectionDifference (n m : P.Connection) (i : ι) :
    restrict M (show U.U i ≤ ⊤ from le_top) (P.connectionDifference n m) =
      correction P.holSmooth P.sigma m i - correction P.holSmooth P.sigma n i := by
  apply Subtype.ext
  funext x
  apply LinearMap.ext
  intro b
  apply Subtype.ext
  change (m.lift x.val).val b - (n.lift x.val).val b =
    ((m.lift x.val).val b - (P.sigma.lift i x).val b) -
    ((n.lift x.val).val b - (P.sigma.lift i x).val b)
  abel

/-- Translate a smooth splitting by a global smooth vertical tensor. -/
def translateConnection (n : P.Connection) (t : Section M ⊤) : P.Connection where
  lift x := Splittings.translate (n.lift x) (t.val ⟨x, trivial⟩)
  regular := (P.smoothHom.regular ⊤).add_mem t.property n.regular

omit [NormedSpace ℝ B] [IsScalarTower ℝ ℂ B] [NormedSpace ℝ V] [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V] in
theorem difference_translateConnection (n : P.Connection) (t : Section M ⊤) :
    P.connectionDifference n (P.translateConnection n t) = t := by
  apply Subtype.ext
  funext x
  exact Splittings.difference_translate _ _

/-- Proposition 2.27, transgression at the level of forms for two arbitrary
choices of connection and horizontal coframe. -/
theorem curvature_transgression (n m : P.Connection)
    (a b : (i : ι) → U.U i → B → V) (rule : P.frames.Compatible P.dbar) :
    P.dbar.d0 ⊤ (P.connectionDifference n m) =
      (P.curvatureForm m b rule).val - (P.curvatureForm n a rule).val := by
  apply GlobalDolbeault.toCover_injective U P.oneForms
  funext i
  change restrict P.oneForms _ (P.dbar.d0 ⊤ _) = _
  rw [P.dbar.restrict_d0, P.restrict_connectionDifference, map_sub]
  have hn := P.frames.toCover_of_represents rule (P.curvatureForm_spec n a rule)
  have hm := P.frames.toCover_of_represents rule (P.curvatureForm_spec m b rule)
  exact ((P.dbar.d0 (U.U i)).map_sub (correction P.holSmooth P.sigma m i)
    (correction P.holSmooth P.sigma n i)).trans
    (congrArg₂ HSub.hSub (congrFun hm i) (congrFun hn i))

theorem globalCurvatureClass_independent (n m : P.Connection)
    (a b : (i : ι) → U.U i → B → V) (rule : P.frames.Compatible P.dbar) :
    P.curvatureClass n a rule = P.curvatureClass m b rule :=
  (GlobalDolbeault.class_eq_iff _ _ _).2 ⟨_, P.curvature_transgression n m a b rule⟩

end Presentation
end NonlinearHodge.PaperGeometry.Theorem35
