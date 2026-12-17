import ComplexFiberBundle.Geometry.PeriodMaps.StalkPeriods
import Mathlib.LinearAlgebra.FreeModule.PID

noncomputable section
open Filter Topology TopologicalSpace Set
open scoped Manifold ContDiff ComplexConjugate
open ComplexFiberBundle.Geometry.PeriodMaps.SingularPath
open NzLean.HolomorphicConnections.TangentExtensionEvaluation
open NzLean.HolomorphicConnections.TangentExtensionEvaluation.GeometricLeray
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates

namespace ComplexFiberBundle.Geometry.PeriodMaps.FlatPeriods.CechPeriod
open DirectImage RealPeriod Cohomology

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
variable {X : Type} [TopologicalSpace X]

theorem realToComplex (X : Type) [TopologicalSpace X] :
    MapsCoeff (realCoeff X) (complexCoeff X) Complex.ofRealHom.toAddMonoidHom := by
  rintro x u ⟨a,ha⟩
  exact ⟨a,ha.mono fun _ h => congrArg Complex.ofReal h⟩

/-- The projection kills no nonzero conjugation-fixed class, by the
injectivity of the map from the real constant sheaf to the structure sheaf. -/
theorem real_projection_injective {n : ℕ} [ChartedSpace (Coord n) X]
    [IsManifold 𝓘(ℂ, Coord n) ∞ X] [CompactSpace X] (u : TopOne X)
    (hu : conjugation X u = u) (hp : projection n X u = 0) : u = 0 := by
  obtain ⟨p,rfl⟩ := exists_code _ u
  let r := (part X (2 • Complex.reCLM.toLinearMap.toAddMonoidHom)).mapCode p
  let q := (realToComplex X).mapCode r
  have hq : cls _ q = cls _ p + conjugation X (cls _ p) := by
    change cls _ q = cls _ p + cls _ ((conjugate X).mapCode p)
    rw [← cls_add]
    apply cls_ext
    intro x y
    change ((2 • (p.rep x y).re : ℝ) : ℂ) = p.rep x y + conj (p.rep x y)
    rw [Complex.add_conj,two_smul,Complex.ofReal_add,two_mul,Complex.ofReal_add]
  rw [hu,← two_smul ℂ] at hq
  let zr := unrestricted (realCoeff X) ⊤ 0
  have hr : clQ r = clQ zr := by
    apply realToOx_injective (Coord n) X
    change projection n X (cls _ q) = cls (oxCoeff (Coord n) X) (unrestricted _ ⊤ 0)
    rw [hq,map_smul,hp,smul_zero,cls_zero]
  have hz : cls _ q = 0 := by
    refine Eq.trans ?_ (cls_zero (complexCoeff X))
    exact congrArg ((realToComplex X).mapHOne ⊤) hr
  rw [hq] at hz
  exact (smul_eq_zero.mp hz).resolve_left two_ne_zero

end ComplexFiberBundle.Geometry.PeriodMaps.FlatPeriods.CechPeriod
end
