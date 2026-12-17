import ComplexFiberBundle.Geometry.HodgeVariation.MeasuredDeRhamDescent
import ComplexFiberBundle.Geometry.HodgeVariation.CharacterSurjective

noncomputable section
open Set Filter
open scoped Topology ContDiff
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open NonlinearHodge.PaperGeometry
open NonlinearHodge.PaperGeometry.SemisimpleEnergy

namespace ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison

set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 250000
universe u
variable {U : ComplexManifold.{u}} {D : HiggsMorphisms.Object U}
    {X G : Type*} [TopologicalSpace X]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {d : ℕ} {e : OpenPartialHomeomorph G (Coord d)}
    {f : X → U.carrier} {A : SmoothProjectiveCurves f}
    {L : ComplexLieChart e} {s t : U.carrier}
    {W V P Q : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q]


theorem projected_velocity (x : D.total.carrier) (v : D.total.model) :
    HasDerivAt (fun t : ℝ => chartAt U.model (D.projection x)
      (D.projection (centeredPath D x v t))) (holDerivative D.projection x v) 0 := by
  let i := chartAt D.total.model x
  let g : ℝ → D.total.model := fun t => i x + t • v
  have e : g 0 = i x := by simp [g]
  have dg : HasDerivAt g v 0 := by
    simpa only [one_smul] using! (((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add (i x))
  have h := (holDerivative_chart D.projection x).restrictScalars ℝ
  change HasFDerivAt _ _ (i x) at h
  rw [← e] at h
  exact h.comp_hasDerivAt (0 : ℝ) dg

/-- The matrix of the comparison differential is read by the actual
curves in the marked de Rham coordinates, including the base velocity. -/
theorem comparison_derivative
    (H : ∀ y, FiberSpace L (curveCoordinates A) (D.projection y))
    (x : D.total.carrier) (N : MarkedNeighborhood A s)
    {k : CharacterChart D P W} (B : FiberFrame L A s k.fiberA)
    (hk : ReadsComparison H x N k B) (v : D.total.model) :
    ∃ p : ℝ → W, p 0 = 0 ∧
      HasDerivAt (fun t : ℝ => (chartAt U.model (D.projection x)
        (D.projection (centeredPath D x v t)),p t)) (k.differential x v) 0 ∧
      ∀ᶠ t in 𝓝 0, ∃ h : D.projection (centeredPath D x v t) ∈ N.domain,
        B.point (p t) = fiberCoordinate N L ⟨_,h⟩ (H _) := by
  obtain ⟨p,hp,dp,h⟩ := hk v
  exact ⟨p,hp,(projected_velocity x v).prodMk dp,h⟩

/-- A statement on the actual comparison derivatives and the
fiberwise isometric twist in a marked de Rham chart. -/
def TwistInChart (k : CharacterChart D P W) (x : D.total.carrier)
    (r : NativeReconstruction D x) : Prop :=
  Function.Bijective (k.differential x) ∧
  (∀ μ : U.model, k.differential x (r.gm.val μ) = (μ,0)) ∧
  (∀ v : D.total.model, k.differential x (r.totalA v) =
    (Complex.I • (k.differential x v).1,k.fiberA 0 (k.differential x v).2)) ∧
  ∃ β : W ≃ₗ[ℝ] NativeVertical D x,
    (∀ w, β (k.fiberA 0 w) = Complex.I • β w) ∧
    (∀ v, β (k.vertical x v) = (Real.sqrt 2)⁻¹ • (v + r.A (Complex.I • v))) ∧
    ∀ v w, r.metric (β v) (β w) = k.form v (k.fiberA 0 w)

open ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation.Connection.Product.JointTangent

theorem twist_chart {k : CharacterChart D P W} {x : D.total.carrier}
    (h : HasLocalModel D x k) {r : NativeReconstruction D x} (hr : r.Laws) (hk : k.Reads r) :
    TwistInChart k x r := by
  have hs := h.surjective
  refine ⟨k.differential_bijective r hk hr hs,k.horizontal r hk,
    k.differential_complex r hk,k.beta r hr hk hs,k.beta_complex r hr hk hs,
    ?_,k.beta_metric r hr hk hs⟩
  intro v
  rw [k.beta_vertical,← hr.dolbeault]
  rfl

end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison
end