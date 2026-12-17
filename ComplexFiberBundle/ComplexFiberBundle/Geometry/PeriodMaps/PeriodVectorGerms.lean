import Mathlib.Order.Filter.Germ.Basic
import ComplexFiberBundle.Geometry.PeriodMaps.PolarizedPeriodCharts

noncomputable section
open Filter
open scoped Topology

namespace NzLean.VariationNonabelianHodgeStructure.PeriodCharts

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {T : Type*} [NormedAddCommGroup T] [NormedSpace ℂ T]

/-- Germs admitting a holomorphic representative near the marked point. -/
def vectorGerms (t : T) (M : Type*) [NormedAddCommGroup M] [NormedSpace ℂ M] :
    AddSubgroup (Germ (𝓝 t) M) where
  carrier := {x | ∃ b : T → M, Germ.ofFun b = x ∧ ∀ᶠ u in 𝓝 t, DifferentiableAt ℂ b u}
  zero_mem' := ⟨fun _ => 0,rfl,Eventually.of_forall (fun _ => differentiableAt_const _)⟩
  add_mem' := by
    rintro _ _ ⟨b,rfl,hb⟩ ⟨c,rfl,hc⟩
    exact ⟨fun u => b u + c u,rfl,(hb.and hc).mono fun _ h => h.1.add h.2⟩
  neg_mem' := by
    rintro _ ⟨b,rfl,hb⟩
    exact ⟨fun u => -b u,rfl,hb.mono fun _ h => h.neg⟩

end NzLean.VariationNonabelianHodgeStructure.PeriodCharts
end
