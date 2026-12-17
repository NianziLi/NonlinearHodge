import ComplexFiberBundle.Geometry.HodgeVariation.DeRhamVelocity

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


open ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation.Connection.Product.JointTangent

universe u₁ u₂ u₃
variable {ι : Type u₁} {B : ι → Type u₂} {Y : ι → Type u₃}
    [∀ i, NormedAddCommGroup (B i)] [∀ i, NormedSpace ℝ (B i)]
    [∀ i, NormedAddCommGroup (Y i)] [∀ i, InnerProductSpace ℝ (Y i)]

namespace Measured
variable (m : Measured L A D ι B Y)

def MeasuredTwist (r : ∀ x, NativeReconstruction D x) : Prop :=
  (∀ x, (r x).Laws) ∧ ∀ i x (hx : x ∈ m.dom i),
    let k := m.chart i x hx
    let N := m.marking i
    let B := m.frame i x hx
    k.Reads (r x) ∧ TwistInChart k x (r x) ∧
    ∀ v : D.total.model, ∃ p : ℝ → Y i, p 0 = 0 ∧
      HasDerivAt (fun t : ℝ => (chartAt U.model (D.projection x)
        (D.projection (centeredPath D x v t)),p t)) (k.differential x v) 0 ∧
      ∀ᶠ t in 𝓝 0, ∃ h : D.projection (centeredPath D x v t) ∈ N.domain,
        B.point (p t) = fiberCoordinate N L ⟨_,h⟩ (m.comparison _)

/-- Theorem 6.32 on relative tangent spaces with the geometric models
specified. This uses the actual marked de Rham coordinates. No
bijectivity of the comparison derivative or identification of its
complex structures is assumed. To apply it to an arbitrary family
one still needs the models and the global smooth comparison. -/
theorem twisted_derivative
    (genus : ∀ r, ∃ g : ℕ, 2 ≤ g ∧ HasGenus (CurveFiber f r) g)
    (h : ∀ i x (hx : x ∈ m.dom i), HasLocalModel D x (m.chart i x hx)) :
    ∃! r, m.MeasuredTwist r := by
  obtain ⟨r,⟨hl,hk⟩,hu⟩ := m.deRham_tangent_descent genus h
  refine ⟨r,⟨hl,?_⟩,?_⟩
  · intro i x hx
    exact ⟨hk i x hx,twist_chart (h i x hx) (hl x) (hk i x hx),
      comparison_derivative m.comparison x (m.marking i) (m.frame i x hx) (m.speed i x hx)⟩
  · intro s hs
    exact hu s ⟨hs.1,fun i x hx => (hs.2 i x hx).1⟩

end Measured
end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison
end