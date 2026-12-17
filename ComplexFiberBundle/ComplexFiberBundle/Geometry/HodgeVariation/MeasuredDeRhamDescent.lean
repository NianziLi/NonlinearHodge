import ComplexFiberBundle.Geometry.HodgeVariation.ActualComparisonRates
import ComplexFiberBundle.Geometry.HodgeVariation.MarkedTangentDescent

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

/-- The flat comparison and energy are measured in one marking at
a time. There are no overlap conditions in this definition. -/
structure Measured (L : ComplexLieChart e) (A : SmoothProjectiveCurves f)
    (D : HiggsMorphisms.Object U) (ι : Type u₁)
    (B : ι → Type u₂) (Y : ι → Type u₃)
    [∀ i, NormedAddCommGroup (B i)] [∀ i, NormedSpace ℝ (B i)]
    [∀ i, NormedAddCommGroup (Y i)] [∀ i, InnerProductSpace ℝ (Y i)] where
  comparison : ∀ x, FiberSpace L (curveCoordinates A) (D.projection x)
  energy : ∀ u, FiberSpace L (curveCoordinates A) u → ℝ
  dom : ι → Set D.total.carrier
  opened : ∀ i, IsOpen (dom i)
  cover : ∀ x, ∃ i, x ∈ dom i
  base : ι → U.carrier
  marking : ∀ i, MarkedNeighborhood A (base i)
  located : ∀ i x, x ∈ dom i → D.projection x ∈ (marking i).domain
  chart : ∀ i x, x ∈ dom i → CharacterChart D (B i) (Y i)
  frame : ∀ i x (hx : x ∈ dom i), FiberFrame L A (base i) (chart i x hx).fiberA
  speed : ∀ i x (hx : x ∈ dom i),
    ReadsComparison comparison x (marking i) (chart i x hx) (frame i x hx)
  agrees : ∀ i x (hx : x ∈ dom i),
    ReadsEnergy (k := chart i x hx) (marking i) ⟨D.projection x,located i x hx⟩
      (frame i x hx) (energy (D.projection x))

namespace Measured
variable (m : Measured L A D ι B Y)
    (genus : ∀ r, ∃ g : ℕ, 2 ≤ g ∧ HasGenus (CurveFiber f r) g)

def atlas : CharacterChart.Atlas D ι B Y where
  domain := m.dom
  isOpen := m.opened
  cover := m.cover
  chart := m.chart
  overlap i j x hi hj := by
    let a : ↥((m.marking i).domain ∩ (m.marking j).domain) :=
      ⟨D.projection x,m.located i x hi,m.located j x hj⟩
    exact common_rates_change (m.marking i) (m.marking j) a (m.frame i x hi) (m.frame j x hj)
      genus (common_rates_of_comparison m.comparison x _ _ a.property _ _
        (m.speed i x hi) (m.speed j x hj)) (m.energy _) (m.agrees i x hi) (m.agrees j x hj)

include genus in
/-- Tangent reconstruction for Theorem 6.32 on the smooth semisimple
locus in the presence of the marked models. All overlap laws are
deduced from the actual de Rham marking changes. Construction of the
models for an arbitrary relative moduli problem is a separate step. -/
theorem deRham_tangent_descent
    (h : ∀ i x (hx : x ∈ m.dom i), HasLocalModel D x (m.chart i x hx)) :
    ∃! r : ∀ x, NativeReconstruction D x,
      (∀ x, (r x).Laws) ∧ ∀ i x (hx : x ∈ m.dom i), (m.chart i x hx).Reads (r x) :=
  marked_tangent_descent (m.atlas genus) h

end Measured
end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison
end