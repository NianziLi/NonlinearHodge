import ComplexFiberBundle.Cohomology.Dolbeault.CanonicalImageTheorem

/-! # Comparing image curvature and ordinary Dolbeault curvature -/

noncomputable section

open TopologicalSpace Filter CategoryTheory
open scoped Manifold ContDiff Topology

namespace NonlinearHodge.PaperGeometry.AdaptedFrames.Atlas

open CoverDolbeault SplittingCochains HolomorphicKernel

universe u
variable {X S E B V ι : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V]
  [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace S] [ChartedSpace B S]
  {f : X → S} {U : OpenCover X ι} [FiniteDimensional ℂ B] [FiniteDimensional ℂ V]
  (k : Atlas (E := E) (B := B) f U V)

local notation "Amb" => Ambient (E := E) (B := B) f
local notation "hf" => HolomorphicFrames.homFrames k.baseFrame k.totalFrame

local notation "P" => verticalForms (E := E) (B := B) (f := f) k.smoothHomForms
local notation "Coeff" => TangentSequence.Coefficient (E := E) (B := B) f
local notation "Ω" => TangentForms.Omega01 (E := E) (B := B) f
local notation "df" => TangentSequence.projection (E := E) (B := B) f
local notation "W" => (B →L[ℂ] B × V)

variable (hinv : k.InverseHolomorphic)

set_option maxHeartbeats 1200000

/-- The two raw horizontal lifts can be used with any full calculus having
the same smooth sections of the ambient Hom bundle. -/
def fullConnection (C : Calculus k) (hm : C.smoothHom = k.smoothHomForms)
    (n : (k.imageCalculus hinv).PureConnection) : C.PureConnection where
  oneZero := ⟨n.oneZero.lift, by rw [hm]; exact n.oneZero.regular⟩
  conjugateZeroOne := ⟨n.conjugateZeroOne.lift, by rw [hm]; exact n.conjugateZeroOne.regular⟩

/-- The scalar coefficient of the smooth correction is determined entirely
by the raw horizontal lift and the standard coordinate splitting. -/
theorem gamma_eq_of_lifts (C D : Calculus k) (n : C.PureConnection) (m : D.PureConnection)
    (same : ∀ x, n.oneZero.lift x = m.oneZero.lift x) (i : ι) (a : B × Module.Dual ℂ V) :
    C.gamma n i a = D.gamma m i a := by
  funext z
  classical
  unfold Calculus.gamma CurvatureRepresentative.Frames.coefficient
  split
  · rename_i hz
    let y : U.U i := ⟨(k.frames.chart i).symm z, by
      change (k.frames.chart i).symm z ∈ (U.U i : Set X)
      rw [← k.frames.source i]
      exact (k.frames.chart i).map_target hz⟩
    change k.frames.component i y a (Splittings.difference (k.standardSplitting i y) (n.oneZero.lift y.val)) =
      k.frames.component i y a (Splittings.difference (k.standardSplitting i y) (m.oneZero.lift y.val))
    rw [same]
  · rfl

/-- Any two adapted calculi with the same horizontal lift compute the same
global curvature form, including the ordinary full positive-degree calculus. -/
theorem curvature_eq_of_lifts (C D : Calculus k) (n : C.PureConnection) (m : D.PureConnection)
    (same : ∀ x, n.oneZero.lift x = m.oneZero.lift x) :
    (C.curvature n).val.val = (D.curvature m).val.val := by
  funext x
  obtain ⟨i,hi⟩ := U.covers x.val
  let y : U.U i := ⟨x.val,hi⟩
  apply k.frames.separates i y
  intro a v
  let hc := k.compatible_of_law C.dbar C.inverseHol C.coordinateLaw C.smoothCoefficients
  let hd := k.compatible_of_law D.dbar D.inverseHol D.coordinateLaw D.smoothCoefficients
  have ec := C.presentation.curvatureForm_spec n.oneZero (C.slope n) hc i y a v
  have ed := D.presentation.curvatureForm_spec m.oneZero (D.slope m) hd i y a v
  refine ec.trans (Eq.trans ?_ ed.symm)
  refine (k.frames.componentCurvature_eq hc (C.correctionCochain n) (C.slope n) i y a v).trans ?_
  refine Eq.trans ?_ (k.frames.componentCurvature_eq hd (D.correctionCochain m) (D.slope m) i y a v).symm
  change LocalDolbeault.dbar (C.gamma n i a) (k.chart i x.val) v =
    LocalDolbeault.dbar (D.gamma m i a) (k.chart i x.val) v
  rw [k.gamma_eq_of_lifts C D n m same]

/-- The image-complex curvature is equal pointwise to the actual closed
curvature computed in any full calculus using the same smooth Hom sections. -/
theorem imageCurvature_eq_full (C : Calculus k) (hm : C.smoothHom = k.smoothHomForms)
    (n : (k.imageCalculus hinv).PureConnection) :
    ((k.imageCalculus hinv).curvature n).val.val = (C.curvature (k.fullConnection hinv C hm n)).val.val :=
  k.curvature_eq_of_lifts _ _ _ _ (fun _ => rfl)

local instance imageExteriorComparisonHasExt : HasExt.{u+1} (SheafComparison.AbSheaf.{u,u} X) :=
  SheafComparison.standardHasExt X

/-- The image-complex curvature defines the same sheaf H¹ class as the
closed representative computed with ordinary degree-one forms. -/
theorem imageCurvatureClass_eq_full (C : Calculus k) (hm : C.smoothHom = k.smoothHomForms)
    (h : C.ImageAnalysis) (n : (k.imageCalculus hinv).PureConnection) :
    (k.imageCalculus hinv).curvatureClassViaImage (k.imageCalculusAnalysis hinv) n =
      C.curvatureClassViaImage h (k.fullConnection hinv C hm n) :=
  (k.theorem_3_5_canonical_image hinv n).symm.trans (C.theorem_3_5_image h _)

end NonlinearHodge.PaperGeometry.AdaptedFrames.Atlas
