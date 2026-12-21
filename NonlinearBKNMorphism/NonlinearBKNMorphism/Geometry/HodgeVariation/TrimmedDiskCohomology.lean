import NonlinearBKNMorphism.Geometry.HodgeVariation.ObserveOverlapCocycles
import NonlinearBKNMorphism.Geometry.HodgeVariation.DiskCocycleParameters
import NonlinearBKNMorphism.Geometry.PeriodMaps.DiskAlgebraEstimate

noncomputable section
open Filter Topology Set Metric
open scoped ContDiff
open ComplexFiberBundle.Geometry.PeriodMaps.CechEstimate
namespace ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix

set_option maxHeartbeats 2400000

variable {ι : Type} [Fintype ι]

namespace TrimmedAtlas
variable (T : TrimmedAtlas ι)


def SharedWeights : Prop :=
  ∀ i j k z, z ∈ T.K i j → T.χ i k z = T.χ j k (T.w i j z)

def weightedLift (i : ι) : Patching ↥T.cocycles :=
  (Patching.family (fun k => (T.piece i k).patch) Finset.univ).choose

def weightedValue (u : ↥T.cocycles) (i : ι) (z : ℂ) : ℂ :=
  ∑ k, T.get i k z u.val * T.χ i k z

theorem weighted_formula (u : ↥T.cocycles) (i : ι) (z : ↥Disk) :
    (T.weightedLift i).A u z = T.weightedValue u i z := by
  have h : (T.weightedLift i).A = ∑ k, (T.piece i k).patch.A :=
    (Patching.family (fun k => (T.piece i k).patch) Finset.univ).choose_spec
  rw [h,sum_apply,ContinuousMap.sum_apply]
  apply Finset.sum_congr rfl
  intro k _
  exact congrArg (· * T.χ i k z) (T.observe_eq i k z u)

theorem weighted_smooth (u : ↥T.cocycles) (i : ι) {z : ℂ} (hz : ‖z‖ < 1) :
    ContDiffAt ℝ ∞ (T.weightedValue u i) z := by
  apply ContDiffAt.sum
  intro k _
  by_cases h : z ∈ tsupport (T.χ i k)
  · have ha := (u.property.1 i k).analyticOnNhd isOpen_interior z (T.in_open i k hz h)
    exact (ha.contDiffAt.restrict_scalars ℝ).mul (T.smooth i k).contDiffAt
  · apply (contDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp h] with y hy
    simp [hy]

theorem weighted_solution (hχ : T.SharedWeights) (u : ↥T.cocycles)
    (i j : ι) {z : ℂ} (hz : z ∈ T.K i j) :
    T.weightedValue u i z - T.g i j z * T.weightedValue u j (T.w i j z) =
      T.get i j z u.val := by
  unfold weightedValue
  rw [Finset.mul_sum,← Finset.sum_sub_distrib]
  calc
    _ = ∑ k, T.get i j z u.val * T.χ i k z := by
      apply Finset.sum_congr rfl
      intro k _
      rw [← hχ i j k z hz]
      by_cases h : T.χ i k z = 0
      · simp [h]
      have ht := u.property.2 i j k z hz
        (T.contains i k (T.sub i j hz) (subset_tsupport _ h))
      change T.get i j z u.val - T.get i k z u.val +
        T.g i j z * T.get j k (T.w i j z) u.val = 0 at ht
      linear_combination -T.χ i k z * ht
    _ = _ := by rw [← Finset.mul_sum,T.unity i z (T.sub i j hz),mul_one]

/-- The analytic first cohomology space of the trimmed disk atlas. -/
abbrev H1 := ↥T.cocycles ⧸ LinearMap.range T.delta.toLinearMap

theorem finite_cohomology : FiniteDimensional ℂ T.H1 :=
  (finite_cocycles T.delta (fun p : ι × ι => T.row p.1 p.2) T.piece T.unity
    (fun p => T.equation p.1 p.2) (fun p => T.compatibility p.1 p.2)
    (fun _ => le_rfl)).2

/-- The spaces and operators have been constructed from transition and
cutoff data. The finite complementary directions give the full range. -/
theorem complementary_parameters :
    ∃ V : Submodule ℂ ↥T.cocycles, FiniteDimensional ℂ V ∧
      IsCompl (LinearMap.range T.delta.toLinearMap) V ∧
      Function.Surjective (fun z : (ι → DiskAlgebra) × V => T.delta z.1 + z.2.val) ∧
      (Function.Injective T.delta → ∃ L : ((ι → DiskAlgebra) × V) ≃L[ℂ] ↥T.cocycles,
        ∀ z, L z = T.delta z.1 + z.2.val) :=
  disk_parameters T.delta (fun p : ι × ι => T.row p.1 p.2) T.piece T.unity
    (fun p => T.equation p.1 p.2) (fun p => T.compatibility p.1 p.2)
    (fun _ => le_rfl)

end TrimmedAtlas

end ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix
end
