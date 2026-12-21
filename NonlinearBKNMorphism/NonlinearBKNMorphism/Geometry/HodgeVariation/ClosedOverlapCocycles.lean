import NonlinearBKNMorphism.Geometry.HodgeVariation.DiskCocycleParameters
import NonlinearBKNMorphism.Geometry.PeriodMaps.DiskAlgebraEstimate

noncomputable section
open Filter Topology Set Metric
open scoped ContDiff
open ComplexFiberBundle.Geometry.PeriodMaps.CechEstimate
namespace ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix

set_option maxHeartbeats 2400000

variable {ι : Type} [Fintype ι]

/-- On the i-th unit disk the compact set K i j records points
whose j-th coordinates lie in the smaller target chart.
The source is allowed to meet its disk boundary. -/
structure TrimmedAtlas (ι : Type) [Fintype ι] where
  K : ι → ι → Set ℂ
  compact : ∀ i j, IsCompact (K i j)
  sub : ∀ i j, K i j ⊆ Disk
  w : ι → ι → ℂ → ℂ
  g : ι → ι → ℂ → ℂ
  inner : ∀ i j z, z ∈ K i j → ‖w i j z‖ < 1
  hw : ∀ i j z, z ∈ K i j → AnalyticAt ℂ (w i j) z
  hg : ∀ i j z, z ∈ K i j → AnalyticAt ℂ (g i j) z
  triple : ∀ i j k z, z ∈ K i j → z ∈ K i k →
    w i j z ∈ K j k ∧ w j k (w i j z) = w i k z ∧ g i j z * g j k (w i j z) = g i k z
  χ : ι → ι → ℂ → ℂ
  smooth : ∀ i k, ContDiff ℝ ∞ (χ i k)
  unity : ∀ i z, z ∈ Disk → ∑ k, χ i k z = 1
  on_support : ∀ i k z, z ∈ Disk → z ∈ tsupport (χ i k) → K i k ∈ 𝓝[Disk] z
  inner_support : ∀ i j k z, z ∈ K i j → z ∈ tsupport (χ i k) → w i j z ∈ interior (K j k)

namespace TrimmedAtlas
variable (T : TrimmedAtlas ι)

instance (i j : ι) : CompactSpace ↥(T.K i j) := isCompact_iff_compactSpace.mp (T.compact i j)

abbrev Cochains := ∀ p : ι × ι, C(↥(T.K p.1 p.2),ℂ)

def read (i j : ι) : T.Cochains →L[ℂ] C(↥(T.K i j),ℂ) :=
  ContinuousLinearMap.proj (R := ℂ) (φ := fun p : ι × ι => C(↥(T.K p.1 p.2),ℂ)) (i,j)

def get (i j : ι) (z : ℂ) := lookup (T.read i j) z

theorem get_mem (i j : ι) {z : ℂ} (hz : z ∈ T.K i j) (u : T.Cochains) :
    T.get i j z u = u (i,j) ⟨z,hz⟩ :=
  lookup_mem _ hz _

def jumpMap (i j k : ι) (z : ℂ) : T.Cochains →L[ℂ] ℂ :=
  T.get i j z - T.get i k z + T.g i j z • T.get j k (T.w i j z)

/-- The two conditions are holomorphicity on the interiors
and the actual weighted cocycle equations on all triple overlaps. -/
def cocycles : Submodule ℂ T.Cochains where
  carrier := {u | (∀ i j, DifferentiableOn ℂ (fun z => T.get i j z u) (interior (T.K i j))) ∧
    ∀ i j k z, z ∈ T.K i j → z ∈ T.K i k → T.jumpMap i j k z u = 0}
  zero_mem' := by
    simp only [mem_ofPred_eq,map_zero]
    exact ⟨fun _ _ => differentiableOn_const _,fun _ _ _ _ _ _ => trivial⟩
  add_mem' := by
    rintro u v ⟨hu,hu'⟩ ⟨hv,hv'⟩
    refine ⟨fun i j => ?_,fun i j k z hj hk => ?_⟩
    · simp only [map_add]
      exact (hu i j).add (hv i j)
    · rw [map_add,hu' i j k z hj hk,hv' i j k z hj hk,add_zero]
  smul_mem' := by
    rintro c u ⟨hu,hu'⟩
    refine ⟨fun i j => ?_,fun i j k z hj hk => ?_⟩
    · simp only [map_smul]
      exact (hu i j).const_smul c
    · rw [map_smul,hu' i j k z hj hk,smul_zero]

theorem cocycles_closed : IsClosed (T.cocycles : Set T.Cochains) := by
  apply isClosed_iff_frequently.mpr
  intro u hu
  let S : Set T.Cochains := T.cocycles
  have : (𝓝[S] u).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (mem_closure_iff_frequently.mpr hu)
  refine ⟨fun i j => ?_,fun i j k z hj hk => ?_⟩
  · have ht : TendstoUniformlyOn (fun v z => T.get i j z v)
        (fun z => T.get i j z u) (𝓝[S] u) (interior (T.K i j)) := by
      apply Metric.tendstoUniformlyOn_iff.mpr
      intro ε hε
      filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds u hε)] with v hv z hz
      rw [T.get_mem _ _ (interior_subset hz),T.get_mem _ _ (interior_subset hz)]
      refine (ContinuousMap.dist_apply_le_dist _).trans_lt ?_
      exact (dist_le_pi_dist _ _ (i,j)).trans_lt (by rw [dist_comm];exact hv)
    exact ht.tendstoLocallyUniformlyOn.differentiableOn
      (eventually_mem_nhdsWithin.mono fun _ h => h.1 i j) isOpen_interior
  · have ht := (T.jumpMap i j k z).continuous.continuousWithinAt (x := u) (s := S)
    exact tendsto_nhds_unique ht (tendsto_const_nhds.congr'
      (eventually_mem_nhdsWithin.mono fun _ h => (h.2 i j k z hj hk).symm))

instance : CompleteSpace ↥T.cocycles :=
  @IsClosed.completeSpace_coe _ _ _ _ T.cocycles_closed

end TrimmedAtlas

end ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix
end
