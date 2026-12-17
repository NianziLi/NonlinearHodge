import ComplexFiberBundle.Geometry.HodgeVariation.CTWLevelLabels
open ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
noncomputable section
open Filter Set
open scoped Topology ContDiff
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison.Isom
open ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation.Connection.Product
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential

open ComplexFiberBundle.Geometry.HodgeVariation
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open ComplexFiberBundle.Geometry.Energy

namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {P E S G ι κ η α Z F Q D ν δ U : Type*}
    [TopologicalSpace P] [TopologicalSpace S] [Group G] [TopologicalSpace G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    [TopologicalSpace Q] [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup U]
    {A : Atlas P E S G ι} {B : Atlas Q D S G ν}
    {C : Charts S (Fin 2 → ℝ) α} {H : Charts G Z η} {e : η}
    {j : CurveAtlas S κ} {u u₀ : FixedTensor ι E Z} {c : δ → OpenPartialHomeomorph S ℂ}


variable [ChartedSpace SurfaceMarking.Plane S] [T2Space S] [CompactSpace S]
    {o : SurfaceOrientation S} {g : ℕ}
    {b : U → δ → OpenPartialHomeomorph S ℂ}
    {f : U → FixedTensor ι E Z}
    {x : ∀ y, stableClasses B (b y) H e F}

/-- Choose lifts over the specified classifying change of marking.
They need not depend continuously on the parameter. -/
theorem ctw_lifts (hg : HasGenus S g) (h₂ : 2 ≤ g)
    (hc : ∀ᶠ y in 𝓝 0, InCurveCharts.Regular (b y))
    (v : ∀ y, Subtype (stablePair B (b y) H e F))
    (hv : ∀ᶠ y in 𝓝 0, Quot.mk _ (v y) = x y)
    (a : U → DirectDiffeo o)
    (ha : ∀ᶠ y in 𝓝 0,
      isotopyClass o (a y) = isotopyClass o (MarkedMaps.unitMark o) ∧
      CTWLabel o (markedCurveCharts (MarkedAtlas.surfaceHomeo (a y)) (b y)) A (f y) (x y)) :
    ∃ r : U → P ≃ₜ Q, ∀ᶠ y in 𝓝 0,
      (∀ p, B.π (r y p) = MarkedAtlas.surfaceHomeo (a y) (A.π p)) ∧
      (∀ p g, r y (A.R g p) = B.R g (r y p)) ∧
      Isom.tensor A B (f y) (v y).val (r y) ∧
      Isom.tensor B A (v y).val (f y) (r y).symm := by
  classical
  let T (y : U) (r : P ≃ₜ Q) :=
    (∀ p, B.π (r p) = MarkedAtlas.surfaceHomeo (a y) (A.π p)) ∧
    (∀ p g, r (A.R g p) = B.R g (r p)) ∧
    Isom.tensor A B (f y) (v y).val r ∧
    Isom.tensor B A (v y).val (f y) r.symm
  have h : ∀ᶠ y in 𝓝 0, ∃ r, T y r := by
    filter_upwards [hc,hv,ha] with y hy hy' h
    exact (labels_iff_lift (v y) hy').mp ((ctwLabel_iff hy hg h₂ h.1).mp h.2)
  let r (y : U) : P ≃ₜ Q := if ht : ∃ g, T y g then ht.choose else h.self_of_nhds.choose
  refine ⟨r,?_⟩
  filter_upwards [h] with y hy
  change T y (r y)
  unfold r
  split
  · exact hy.choose_spec
  · contradiction

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked
end
