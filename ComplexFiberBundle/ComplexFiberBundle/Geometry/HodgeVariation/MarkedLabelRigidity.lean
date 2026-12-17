import ComplexFiberBundle.Geometry.HodgeVariation.MarkedClassLabels
import ComplexFiberBundle.Geometry.HodgeVariation.MarkedIsotopyRigidity
import ComplexFiberBundle.Geometry.HodgeVariation.RemarkingFamily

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
  {M : Type*} [NormedAddCommGroup M] [NormedSpace ℂ M]
  {A : Atlas P E S G ι} {B : Atlas Q R T G ν} {c : κ → OpenPartialHomeomorph T ℂ}

variable {a b : S ≃ₜ T} {u v : FixedTensor ι E Z} {x y : stableClasses B c H e F}

/-- Equality of quotient labels in one marking is exactly smooth gauge
equivalence of the raw pairs. -/
theorem Labels.eq_iff_gauge (hu : Labels a A u x) (hv : Labels a A v y) :
    x = y ↔ Isom.gauge A A u v := by
  obtain ⟨z,rfl⟩ := Quot.exists_rep y
  rw [labels_mk] at hv
  constructor
  · rintro rfl
    exact ((labels_mk _).mp hu).trans hv.symm
  · intro h
    exact hu.unique ((labels_mk _).mpr (h.trans hv))

section Marking
variable {U : Type*} [TopologicalSpace U] [ChartedSpace SurfaceMarking.Plane U] {o : SurfaceOrientation U}
    [ChartedSpace ℂ S] [ChartedSpace ℂ T] {m : U ≃ₜ S} {n : U ≃ₜ T}

/-- The marked orbit allows the comparison of the two curves to vary
through all biholomorphisms respecting their markings. -/
def OrbitLabel (o : SurfaceOrientation U) (m : U ≃ₜ S) (n : U ≃ₜ T)
    (A : Atlas P E S G ι) (u : FixedTensor ι E Z) (x : stableClasses B c H e F) : Prop :=
  ∃ b : S ≃ₜ T, HolomorphicMap b ∧ HolomorphicMap b.symm ∧
    MarkedMaps.Respects o m n b ∧ Labels b A u x

variable [T2Space S] [CompactSpace S] {g : ℕ}

/-- A marked orbit condition can be read in the chosen comparison
without adding any compatibility requirement on the lift. -/
theorem orbitLabel_iff (hc : ComplexAtlas S) (hg : HasGenus U g) (h2 : 2 ≤ g)
    (ha : HolomorphicMap a) (hi : HolomorphicMap a.symm) (hr : MarkedMaps.Respects o m n a) :
    OrbitLabel o m n A u x ↔ Labels a A u x := by
  constructor
  · rintro ⟨b,hb,_,rb,h⟩
    have he := MarkedMaps.unique hc hg h2 m n b a hb hi rb hr
    subst b
    exact h
  · exact fun h => ⟨a,ha,hi,hr,h⟩

theorem OrbitLabel.eq_iff_gauge (hc : ComplexAtlas S) (hg : HasGenus U g) (h2 : 2 ≤ g)
    (hu : OrbitLabel o m n A u x) (hv : OrbitLabel o m n A v y) :
    x = y ↔ Isom.gauge A A u v := by
  obtain ⟨a,ha,hi,hr,h⟩ := hu
  exact h.eq_iff_gauge ((orbitLabel_iff hc hg h2 ha hi hr).mp hv)

end Marking

theorem respects_surfaceHomeo [ChartedSpace SurfaceMarking.Plane S] {o : SurfaceOrientation S}
    (d : DirectDiffeo o) (hd : isotopyClass o d = isotopyClass o (MarkedMaps.unitMark o)) :
    MarkedMaps.Respects o (Homeomorph.refl S) (Homeomorph.refl S)
      (MarkedAtlas.surfaceHomeo d) :=
  ⟨d,hd,fun _ => rfl⟩

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked
end
