import NonlinearBKNMorphism.Geometry.AdaptedFrames.AdaptedPresentation
import NonlinearBKNMorphism.Geometry.DolbeaultOperators.HolomorphicKernel

/-!
# A single Dolbeault coordinate law for the adapted tangent atlas

The germ of a scalar component of a vertical Hom section may be computed
either in the ambient Hom frame or directly in the coefficient fiber.
The two constructions agree on the common chart target. Consequently an
all-open Dolbeault coordinate formula supplies both the chart formula in
the curvature proof and the vanishing on holomorphic sections used for the
Čech representative.
-/

noncomputable section

open Filter TopologicalSpace
open scoped Manifold Topology

namespace NonlinearHodge.PaperGeometry.AdaptedFrames.Atlas

open CoverDolbeault SplittingCochains

universe u
variable {X S E B V ι : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V]
  [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace S] [ChartedSpace B S]
  {f : X → S} {U : OpenCover X ι} [FiniteDimensional ℂ B] [FiniteDimensional ℂ V]

variable (k : Atlas (E := E) (B := B) f U V)

/-- Holomorphicity of the inverse chart on its target, in the normed
coordinate-space model. -/
def InverseHolomorphic : Prop :=
  ∀ i (x : U.U i), MDifferentiableAt 𝓘(ℂ, B × V) 𝓘(ℂ,E) (k.chart i).symm (k.chart i x.val)

/-- The scalar component of an ambient coordinate matrix is obtained by
evaluating at the base direction, projecting vertically, and applying the
chosen vertical functional. -/
def tests (hinv : k.InverseHolomorphic) :
    HolomorphicKernel.CoordinateTests (X := TopCat.of X) (E := E)
      U (B →L[ℂ] (B × V)) (B × V) (B × Module.Dual ℂ V)
      (TangentForms.Omega01 (E := E) (B := B) f) where
  chart := k.chart
  source := k.source
  inverseHolomorphic := hinv
  component _ a := (LinearMap.toContinuousLinearMap a.2).comp
    ((ContinuousLinearMap.snd ℂ B V).comp (ContinuousLinearMap.apply ℂ (B × V) a.1))
  test := k.frames.form
  separatesZero := by
    intro i x q h
    apply k.frames.separates i x
    intro a v
    rw [h a v, map_zero]

variable {M : Forms (Ambient (E := E) (B := B) f)}
  {Q : Forms (TangentForms.Omega01 (E := E) (B := B) f)}
  {Z : X → Type u} [∀ x, AddCommGroup (Z x)] [∀ x, Module ℂ (Z x)] {T : Forms Z}
  (D : DolbeaultData (verticalForms (E := E) (B := B) (f := f) M) Q T)

/-- The coordinate rule on each open of the site, in this very same adapted
atlas and ambient Hom frame. -/
abbrev SiteDolbeaultLaw (hinv : k.InverseHolomorphic) : Prop :=
  HolomorphicKernel.CoordinateLaw (k.tests hinv)
    (HolomorphicFrames.homFrames k.baseFrame k.totalFrame) D

theorem killsHolomorphic_of_law (hinv : k.InverseHolomorphic)
    (law : k.SiteDolbeaultLaw D hinv) : KillsHolomorphic D k.holomorphicHomForms :=
  HolomorphicKernel.killsHolomorphic_of_coordinateLaw (k.tests hinv)
    (HolomorphicFrames.homFrames k.baseFrame k.totalFrame) D law

omit [NormedSpace ℝ B] [IsScalarTower ℝ ℂ B] [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V] in
/-- On the whole chart target, the ambient-frame component and the vertical
Hom component give the same scalar. Their zero extensions away from the chart
can therefore be used interchangeably in derivatives at interior points. -/
theorem coefficient_germ (hinv : k.InverseHolomorphic)
    (i : ι) (s : Section (verticalForms (E := E) (B := B) (f := f) M) (U.U i))
    (x : U.U i) (a : B × Module.Dual ℂ V) :
    HolomorphicKernel.coefficient (k.tests hinv)
      (HolomorphicFrames.homFrames k.baseFrame k.totalFrame) (U.U i) s i a
        =ᶠ[𝓝 (k.chart i x.val)] k.frames.coefficient i s a := by
  have hx : x.val ∈ (k.chart i).source := (k.source i).symm ▸ x.property
  filter_upwards [(k.chart i).open_target.mem_nhds ((k.chart i).map_source hx)] with z hz
  have hs : (k.chart i).symm z ∈ (U.U i : Set X) := (k.source i) ▸ (k.chart i).map_target hz
  classical
  simp only [HolomorphicKernel.coefficient, CurvatureRepresentative.Frames.coefficient, tests,
    frames]
  erw [dite_eq_left hz, dite_eq_left (And.intro hs hs)]
  rfl

/-- The analytic regularity input on smooth sections used to compute the
two partial derivatives of their coefficients. -/
def SmoothChartCoefficients : Prop :=
  ∀ i (s : Section (verticalForms (E := E) (B := B) (f := f) M) (U.U i))
    (x : U.U i) a, DifferentiableAt ℝ (k.frames.coefficient i s a) (k.chart i x.val)

theorem compatible_of_law (hinv : k.InverseHolomorphic)
    (law : k.SiteDolbeaultLaw D hinv) (smooth : k.SmoothChartCoefficients (M := M)) :
    k.frames.Compatible D where
  smoothAt := smooth
  inFrame := by
    intro i s x a v
    have h := law (U.U i) s i x x.property a v
    change k.frames.form i x a v ((D.d0 (U.U i) s).val x) =
      LocalDolbeault.dbar _ (k.chart i x.val) v at h
    rw [LocalDolbeault.dbar_congr_germ (k.coefficient_germ hinv i s x a)] at h
    exact h

end NonlinearHodge.PaperGeometry.AdaptedFrames.Atlas
