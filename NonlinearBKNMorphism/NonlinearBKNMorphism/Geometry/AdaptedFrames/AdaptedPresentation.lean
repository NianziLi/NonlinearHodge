import NonlinearBKNMorphism.Geometry.AdaptedFrames.AdaptedFrames
import NonlinearBKNMorphism.Geometry.AtiyahClass.TangentCurvatureClass
import NonlinearBKNMorphism.Geometry.ComplexBundles.HolomorphicFrames
import NonlinearBKNMorphism.Cohomology.KodairaSpencer.TangentConnecting

/-! # The common adapted atlas for both representatives of Theorem 3.5 -/

noncomputable section

namespace NonlinearHodge.PaperGeometry.AdaptedFrames.Atlas

open CoverDolbeault SplittingCochains
open scoped Manifold

universe u
variable {X S E B V ι : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup B] [NormedSpace ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℂ V]
  [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace S] [ChartedSpace B S]
  {f : X → S} {U : OpenCover X ι}

/-- The same standard splitting, now as a section on each member of the cover. -/
def splittings (k : Atlas (E := E) (B := B) f U V) (H : Forms (SplittingCochains.Ambient (E := E) (B := B) f))
    (regular : ∀ i, (fun x : U.U i => (k.standardSplitting i x).val) ∈ H.regular (U.U i)) :
    SplittingCochains.LocalSplittings (f := f) U H :=
  ⟨k.standardSplitting, regular⟩


/-- The scalar component that is differentiated in Theorem 3.5 is the
vertical Jacobian-coordinate coefficient Γ of the given connection. -/
theorem coefficient_of_connection (k : Atlas (E := E) (B := B) f U V)
    {M H : Forms (Ambient (E := E) (B := B) f)} (hHM : ∀ O, H.regular O ≤ M.regular O)
    (regular : ∀ i, (fun x : U.U i => (k.standardSplitting i x).val) ∈ H.regular (U.U i))
    (n : SmoothConnection (E := E) (B := B) (f := f) M)
    (i : ι) (x : U.U i) (a : B × Module.Dual ℂ V) :
    k.frames.coefficient i ((correction hHM (k.splittings H regular) n) i) a (k.chart i x.val) =
      a.2 ((k.totalD i x ((n.lift x.val).val ((k.baseD i x).symm a.1))).2) := by
  have hx : x.val ∈ (k.chart i).source := (k.source i).symm ▸ x.property
  have ht : k.chart i x.val ∈ (k.frames.chart i).target := (k.chart i).map_source hx
  unfold CurvatureRepresentative.Frames.coefficient
  rw [dif_pos ht]
  have hx' : (k.frames.chart i).symm (k.chart i x.val) = x.val := (k.chart i).left_inv hx
  have hp : (⟨(k.frames.chart i).symm (k.chart i x.val),
      by rw [hx']; exact x.property⟩ : U.U i) = x := Subtype.ext hx'
  change k.coefficientEval i _ a ((correction hHM (k.splittings H regular) n i).val _) = _
  rw [hp]
  exact k.correction_component i x (n.lift x.val) a

/-- Both the Čech splitting and the scalar evaluations of the curvature
come from the same adapted chart Jacobian. The input `regular` concerns the
holomorphicity of its inverse horizontal column as a section over the chart. -/
def presentation (k : Atlas (E := E) (B := B) f U V)
    (M H : Forms (Ambient (E := E) (B := B) f))
    (hHM : ∀ O, H.regular O ≤ M.regular O)
    (regular : ∀ i, (fun x : U.U i => (k.standardSplitting i x).val) ∈ H.regular (U.U i))
    (Q : Forms (TangentForms.Omega01 (E := E) (B := B) f))
    (T : Forms (TangentForms.Omega02 (E := E) (B := B) f))
    (D : DolbeaultData (verticalForms (E := E) (B := B) (f := f) M) Q T)
    (hol : KillsHolomorphic D H) (locality : GlobalDolbeault.LocalRegularity U Q) :
    Theorem35.Presentation (E := E) (B := B) f U V (B × Module.Dual ℂ V) where
  smoothHom := M
  holHom := H
  holSmooth := hHM
  sigma := k.splittings H regular
  oneForms := Q
  twoForms := T
  dbar := D
  holKernel := hol
  locality := locality
  frames := k.frames


/-- Tangent and base coordinate changes are the Jacobians of the same atlas
as the curvature calculation. These frames also determine actual sheaves. -/
def totalFrame (k : Atlas (E := E) (B := B) f U V) :
    HolomorphicFrames.Frames (X := TopCat.of X) U
      (fun x => TangentSpace 𝓘(ℂ,E) x) (B × V) where
  coord i x := (k.totalD i x).toLinearEquiv

def baseFrame (k : Atlas (E := E) (B := B) f U V) :
    HolomorphicFrames.Frames (X := TopCat.of X) U
      (fun x => TangentSpace 𝓘(ℂ,B) (f x)) B where
  coord i x := (k.baseD i x).toLinearEquiv

variable [FiniteDimensional ℂ B]

/-- Holomorphic Hom sections are tested via the coordinate functions of
the bundle map in actual Jacobian frames. -/
def holomorphicHomForms (k : Atlas (E := E) (B := B) f U V) :
    Forms (Ambient (E := E) (B := B) f) :=
  HolomorphicFrames.asForms (E := E) (HolomorphicFrames.homFrames k.baseFrame k.totalFrame)

/-- The sequence of sheaves on X attached to df, using the same sections
as the Čech calculation. The first-coordinate projection is constant. -/
def holomorphicSequence (k : Atlas (E := E) (B := B) f U V) :
    TangentSheaves.HolomorphicSequence (X := TopCat.of X)
      (TangentSequence.projection (E := E) (B := B) f) :=
  HolomorphicFrames.holomorphicSequence (E := E) k.totalFrame k.baseFrame _
    (fun _ => ContinuousLinearMap.fst ℂ B V) (fun i x v => (k.base_block i x v).symm)

/-- For a holomorphic Hom atlas, the standard splitting is a holomorphic
section: its coordinate matrix in its own chart is the constant inclusion
of the base directions. -/
theorem standardRegular (k : Atlas (E := E) (B := B) f U V)
    (transitions : HolomorphicFrames.HolomorphicTransitions (E := E)
      (HolomorphicFrames.homFrames k.baseFrame k.totalFrame)) (i : ι) :
    (fun x : U.U i => (k.standardSplitting i x).val) ∈ k.holomorphicHomForms.regular (U.U i) := by
  let J := HolomorphicFrames.homFrames k.baseFrame k.totalFrame
  have eq : (fun x : U.U i => (k.standardSplitting i x).val) =
    HolomorphicFrames.frameSection J i (ContinuousLinearMap.inl ℂ B V) := by
    funext x
    apply (J.coord i x).injective
    change (J.coord i x) (k.standardSplitting i x).val =
      (J.coord i x) ((J.coord i x).symm (ContinuousLinearMap.inl ℂ B V))
    rw [LinearEquiv.apply_symm_apply]
    apply ContinuousLinearMap.ext
    intro w
    change k.totalD i x ((k.standardSplitting i x).val ((k.baseD i x).symm w)) = (w, 0)
    rw [k.standard_coordinates, ContinuousLinearEquiv.apply_symm_apply]
  rw [eq]
  exact transitions i (ContinuousLinearMap.inl ℂ B V)


/-- Both the sheaf and the Čech construction use the same predicate.
Holomorphicity of composition is supplied by the actual coordinate matrix
calculus in the Hom frames. -/
theorem regularPrecomposition (k : Atlas (E := E) (B := B) f U V) :
    TangentConnecting.RegularPrecomposition k.holomorphicHomForms k.holomorphicSequence where
  ambient _ := Iff.rfl
  precomp _ a b := HolomorphicFrames.regular_comp (E := E)
    k.totalFrame k.baseFrame k.baseFrame a.property b.property

end NonlinearHodge.PaperGeometry.AdaptedFrames.Atlas
