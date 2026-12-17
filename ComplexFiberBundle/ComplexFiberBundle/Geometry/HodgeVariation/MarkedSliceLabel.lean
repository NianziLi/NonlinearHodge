import ComplexFiberBundle.Geometry.HodgeVariation.MarkedFiberBiholomorphism

noncomputable section
open Set Filter
open scoped Topology ContDiff
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison
open ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {G E R Z ι ν κ η : Type*} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup R] [NormedSpace ℝ R]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    {S T P Q : Type*} [TopologicalSpace S] [TopologicalSpace T]
    [TopologicalSpace P] [TopologicalSpace Q]
    {H : Charts G Z η} {e : η}

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {A : Atlas P E S G ι} {B : Atlas Q R S G ν}
    {c : κ → OpenPartialHomeomorph S ℂ} [ChartedSpace SurfaceMarking.Plane S]
    {o : SurfaceOrientation S} {u v : FixedTensor ι E Z} {x y : stableClasses B c H e F}

/-- Marked equivalence of the slice tensors and a stable point. The
surface isomorphism may be any change of marking in the identity class.
The bundle isomorphism is independent of all other parameter values. -/
def CTWLabel (o : SurfaceOrientation S) (d : κ → OpenPartialHomeomorph S ℂ)
    (A : Atlas P E S G ι) (u : FixedTensor ι E Z) (x : stableClasses B c H e F) : Prop :=
  ∃ b : DirectDiffeo o, isotopyClass o b = isotopyClass o (MarkedMaps.unitMark o) ∧
    InCurveCharts.Analytic d c (MarkedAtlas.surfaceHomeo b) ∧
    InCurveCharts.Analytic c d (MarkedAtlas.surfaceHomeo b).symm ∧
    Labels (MarkedAtlas.surfaceHomeo b) A u x

variable [T2Space S] [CompactSpace S] {g : ℕ} {a : DirectDiffeo o}

/-- The change of marking obtained from the Teichmüller classifier is
forced by rigidity even when the orbit relation was witnessed by a
different isotopy and no particular bundle lift was specified. -/
theorem ctwLabel_iff (hc : InCurveCharts.Regular c) (hg : HasGenus S g) (h2 : 2 ≤ g)
    (ha : isotopyClass o a = isotopyClass o (MarkedMaps.unitMark o)) :
    CTWLabel o (markedCurveCharts (MarkedAtlas.surfaceHomeo a) c) A u x ↔
      Labels (MarkedAtlas.surfaceHomeo a) A u x := by
  constructor
  · rintro ⟨b,hb,hf,_,hl⟩
    have he := InCurveCharts.unique hc hg h2 (respects_surfaceHomeo a ha)
      (respects_surfaceHomeo b hb) hf
    rw [he] at hl
    exact hl
  · obtain ⟨_,hf,hi⟩ := hc.pull (MarkedAtlas.surfaceHomeo a)
    exact fun hl => ⟨a,ha,hf,hi,hl⟩

theorem CTWLabel.eq_iff_gauge (hc : InCurveCharts.Regular c) (hg : HasGenus S g) (h2 : 2 ≤ g)
    (ha : isotopyClass o a = isotopyClass o (MarkedMaps.unitMark o))
    (hu : CTWLabel o (markedCurveCharts (MarkedAtlas.surfaceHomeo a) c) A u x)
    (hv : CTWLabel o (markedCurveCharts (MarkedAtlas.surfaceHomeo a) c) A v y) :
    x = y ↔ Isom.gauge A A u v :=
  ((ctwLabel_iff hc hg h2 ha).mp hu).eq_iff_gauge ((ctwLabel_iff hc hg h2 ha).mp hv)

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked
end
