import ComplexFiberBundle.Geometry.PrincipalBundles.PrincipalTangentSplitting
import ComplexFiberBundle.Geometry.WeilCriterion.WeilConnectionForms

/-! # Realizing affine connection forms in principal tangent charts -/

noncomputable section

open TopologicalSpace
open scoped Manifold

namespace NonlinearHodge.PaperGeometry.FlatCharts.PrincipalGeometry

universe u v

variable {X B G : ComplexManifold.{u}} [Group G.carrier] (P : PrincipalGeometry X B G)
  {ι : Type v} {E L : Type u}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E B.carrier]
  [NormedAddCommGroup L] [NormedSpace ℂ L]
  [Module (MonoidAlgebra ℂ G.carrier) L]
  {O : ι → Opens B.carrier} {transition : ι → ι → B.carrier → G.carrier}
  {baseChange : ι → ι → B.carrier → E →L[ℂ] E} {shift : ι → ι → B.carrier → E → L}

/-- Compatibility of the coordinates used for the affine connection forms
with the actual principal bundle and its differential transition maps. -/
structure FormCoordinates (O : ι → Opens B.carrier)
    (transition : ι → ι → B.carrier → G.carrier)
    (baseChange : ι → ι → B.carrier → E →L[ℂ] E)
    (shift : ι → ι → B.carrier → E → L) where
  index : B.carrier → ι
  contains (i b) : b ∈ (P.chart i).baseSet → b ∈ O (index i)
  baseFrame : B.carrier → B.carrier → B.model ≃L[ℂ] E
  lieFrame : L ≃L[ℂ] G.model
  principalTransition (i j b) : b ∈ (P.chart i).baseSet → b ∈ (P.chart j).baseSet →
    transition (index i) (index j) b = P.frameTransition i j b
  baseTransition (i j b) : b ∈ (P.chart i).baseSet → b ∈ (P.chart j).baseSet →
    ∀ v, baseChange (index i) (index j) b (baseFrame i b v) = baseFrame j b v
  adjoint (g : G.carrier) (v : L) :
    lieFrame (MonoidAlgebra.of ℂ G.carrier g • v) = adjointTangent G g (lieFrame v)
  logDerivative (i j b) : b ∈ (P.chart i).baseSet → b ∈ (P.chart j).baseSet →
    ∀ v, lieFrame (shift (index i) (index j) b (baseFrame i b v)) =
      rightLogDerivative G (P.frameTransition i j) b v

variable (C : P.FormCoordinates O transition baseChange shift)

/-- Transport the affine change law for the connection forms into the
native Lie algebra and base tangent coordinates. -/
def coefficientsOfForms (a : Weil.ConnectionForms O transition baseChange shift) :
    P.ConnectionCoefficients where
  coefficient i b :=
    C.lieFrame.toContinuousLinearMap.comp ((a.coeff (C.index i) b).comp (C.baseFrame i b).toContinuousLinearMap)
  overlap i j b hi hj v := by
    have overlap := a.overlap (C.index i) (C.index j) b (C.contains i b hi) (C.contains j b hj)
      (C.baseFrame i b v)
    rw [C.baseTransition i j b hi hj v] at overlap
    change C.lieFrame (a.coeff (C.index j) b (C.baseFrame j b v)) =
      adjointTangent G (P.frameTransition i j b) (C.lieFrame (a.coeff (C.index i) b (C.baseFrame i b v))) +
        rightLogDerivative G (P.frameTransition i j) b v
    rw [overlap, map_add, C.adjoint, C.principalTransition i j b hi hj, C.logDerivative i j b hi hj v]

/-- The right-invariant tangent splitting constructed from the affine
connection forms in the original principal bundle. -/
def tangentLiftOfForms (a : Weil.ConnectionForms O transition baseChange shift) (x : X.carrier) :
    TangentSequence.HorizontalLift (E := X.model) (B := B.model) P.projection.toFun x :=
  ConnectionCoefficients.tangentLift P (P.coefficientsOfForms C a) x

/-- The horizontal lift has exactly the given connection form in each chart,
after changing tangent coordinates and translating on the right. -/
theorem tangentLiftOfForms_coordinates
    (a : Weil.ConnectionForms O transition baseChange shift) {i : B.carrier} {x : X.carrier}
    (hi : x ∈ (P.chart i).source) (v : B.model) :
    mfderiv 𝓘(ℂ,X.model) (𝓘(ℂ,B.model).prod 𝓘(ℂ,G.model))
      (P.chart i) x ((P.tangentLiftOfForms C a x).val v) =
      (v, rightTangent G (P.chart i x).2
        (C.lieFrame (a.coeff (C.index i) (P.projection.toFun x) (C.baseFrame i (P.projection.toFun x) v)))) :=
  ConnectionCoefficients.tangentLift_coordinates P (P.coefficientsOfForms C a) hi v

theorem tangentLiftOfForms_invariant (a : Weil.ConnectionForms O transition baseChange shift) :
    P.Invariant (P.tangentLiftOfForms C a) :=
  ConnectionCoefficients.tangentLift_invariant P (P.coefficientsOfForms C a)

end NonlinearHodge.PaperGeometry.FlatCharts.PrincipalGeometry
