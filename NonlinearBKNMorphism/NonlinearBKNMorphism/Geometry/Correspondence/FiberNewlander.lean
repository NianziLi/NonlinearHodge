import NonlinearBKNMorphism.Geometry.Correspondence.FiberLinearCoordinates
import NonlinearBKNMorphism.Geometry.ParallelTransport.VerticalComplexCoordinates

/-!
Vertical complex coordinates on finite-dimensional normed models. The
base is fixed and both smoothness assertions concern all variables.
-/

noncomputable section
open Set Filter
open scoped Topology ContDiff

namespace NonlinearBKNMorphism.FiberNewlander

set_option maxHeartbeats 1500000

variable {B V : Type*}
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
    [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V]
    [IsScalarTower ℝ ℂ V] [FiniteDimensional ℂ V]

/-- The smooth family version of the Newlander–Nirenberg theorem in
arbitrary finite-dimensional complex models. -/
theorem verticalComplexCoordinates {U : Set (B × V)} {J : B × V → V →L[ℝ] V} {p : B × V}
    (ho : IsOpen U) (hp : p ∈ U) (hJ : ContDiffOn ℝ ∞ J U)
    (hs : ∀ q ∈ U, ∀ v, J q (J q v) = -v)
    (hn : ∀ q ∈ U, ∀ v w, verticalNijenhuis J q v w = 0) :
    ∃ e : OpenPartialHomeomorph (B × V) (B × V), p ∈ e.source ∧
      e.source ⊆ U ∧ ∀ x ∈ e.source, (e x).1 = x.1 ∧ ContDiffAt ℝ ∞ e x ∧
        ContDiffAt ℝ ∞ e.symm (e x) ∧ ∀ w : V,
        fderiv ℝ e x (0,J x w) = (0,Complex.I • (fderiv ℝ e x (0,w)).2) := by
  have h : Solvable B V := by
    apply of_euclidean
    intro n m W K q hW hq hK hsq hnq
    exact NzLean.HolomorphicConnections.RealBundleTransport.Beltrami.verticalComplexCoordinates
      hW hq hK hsq hnq
  exact h ho hp hJ hs hn

end NonlinearBKNMorphism.FiberNewlander
