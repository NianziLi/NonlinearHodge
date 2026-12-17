import ComplexFiberBundle.Geometry.HodgeVariation.CenteredGroupCoordinates
import ComplexFiberBundle.Geometry.HodgeVariation.RelativeHolomorphicCoefficient
import ComplexFiberBundle.Geometry.HodgeVariation.MarkedHiggsStability

noncomputable section

open Filter Set Topology
open scoped ContDiff
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {G Z η : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup Z] [NormedSpace ℂ Z] {H : Charts G Z η} {e : η}

namespace ComplexSemisimple

theorem subgroup_velocity (h : ComplexSemisimple H e) (L : Subgroup G) (g : L)
    {v : Z} (hv : v ∈ subgroupVelocities H e L) :
    adjointAt H e (g : G) v ∈ subgroupVelocities H e L := by
  obtain ⟨γ,h0,hc,hm,hd⟩ := hv
  refine ⟨fun t => g.val * γ t * g.val⁻¹,by simp [h0],
    (continuousAt_const.mul hc).mul continuousAt_const,?_,?_⟩
  · exact hm.mono fun t ht => L.mul_mem (L.mul_mem g.property ht) (L.inv_mem g.property)
  have hD := (h.conjugate_derivative g.val).restrictScalars ℝ
  rw [← h0] at hD
  apply (hD.comp_hasDerivAt 0 hd).congr_of_eventuallyEq
  filter_upwards [hc ((H.c e).open_source.mem_nhds (h0.symm ▸ h.identityChart))] with t ht
  simp only [Function.comp_apply,conjugateChart,(H.c e).left_inv ht]

theorem subgroup_lie (h : ComplexSemisimple H e) (L : Subgroup G) (g : L)
    (v : Z) (hv : v ∈ subgroupLie H e L) :
    adjointAt H e (g : G) v ∈ subgroupLie H e L := by
  apply (show subgroupLie H e L ≤ (subgroupLie H e L).comap
    (adjointAt H e (g : G)).toLinearMap from ?_) hv
  exact Submodule.span_le.mpr fun _ hw => Submodule.subset_span (h.subgroup_velocity L g hw)

def subgroupAd (h : ComplexSemisimple H e) (L : Subgroup G) :
    L →* Module.End ℂ (subgroupLie H e L) where
  toFun g := (adjointAt H e g.val).toLinearMap.restrict (h.subgroup_lie L g)
  map_one' := by
    ext v
    change adjointAt H e 1 v = _
    rw [h.adjoint_unit]
    rfl
  map_mul' a b := by
    ext v
    change adjointAt H e (a.val*b.val) v = _
    rw [h.adjoint_product]
    rfl

def determinantCharacter (h : ComplexSemisimple H e) (L : Subgroup G) :
    L →* Units ℂ := (LinearMap.det.comp (h.subgroupAd L)).toHomUnits

theorem determinantCharacter_spec (h : ComplexSemisimple H e) (L : Subgroup G) :
    ParabolicDeterminant H e L (h.determinantCharacter L) :=
  fun g => ⟨h.subgroupAd L g,fun _ => rfl,rfl⟩

end ComplexSemisimple

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect
end
