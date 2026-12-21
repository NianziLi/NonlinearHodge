import NonlinearBKNMorphism.Geometry.HodgeVariation.ClosedOverlapCocycles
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


def coord (i j : ι) : C(↥(T.K i j),ℂ) :=
  ⟨fun z => T.w i j z,continuousOn_iff_continuous_domRestrict.mp
    fun z hz => (T.hw i j z hz).continuousAt.continuousWithinAt⟩

def factor (i j : ι) : C(↥(T.K i j),ℂ) :=
  ⟨fun z => T.g i j z,continuousOn_iff_continuous_domRestrict.mp
    fun z hz => (T.hg i j z hz).continuousAt.continuousWithinAt⟩

def source (i j : ι) : C(↥(T.K i j),↥Disk) :=
  ⟨fun z => ⟨z.val,T.sub i j z.property⟩,continuous_subtype_val.subtype_mk _⟩

def target (i j : ι) : C(↥(T.K i j),↥Disk) :=
  ⟨fun z => ⟨T.w i j z,mem_closedBall_zero_iff.mpr (T.inner i j z z.property).le⟩,
    (T.coord i j).continuous.subtype_mk _⟩

def component (i : ι) : (ι → DiskAlgebra) →L[ℂ] C(↥Disk,ℂ) :=
  diskSpace.subtypeL.comp (ContinuousLinearMap.proj i)

def diff (i j : ι) : (ι → DiskAlgebra) →L[ℂ] C(↥(T.K i j),ℂ) :=
  (ContinuousMap.compCLM ℂ ℂ (T.source i j)).comp (component i) -
  (ContinuousLinearMap.mul ℂ _ (T.factor i j)).comp
    ((ContinuousMap.compCLM ℂ ℂ (T.target i j)).comp (component j))

def coboundary : (ι → DiskAlgebra) →L[ℂ] T.Cochains :=
  ContinuousLinearMap.pi fun p => T.diff p.1 p.2

theorem formula (u : ι → DiskAlgebra) (i j : ι) {z : ℂ} (hz : z ∈ T.K i j) :
    T.get i j z (T.coboundary u) =
      eval z (u i) - T.g i j z * eval (T.w i j z) (u j) := by
  rw [T.get_mem _ _ hz,eval_mem (T.sub i j hz),
    eval_mem (mem_closedBall_zero_iff.mpr (T.inner i j z hz).le)]
  rfl

theorem is_cocycle (u : ι → DiskAlgebra) : T.coboundary u ∈ T.cocycles := by
  refine ⟨fun i j => ?_,fun i j k z hj hk => ?_⟩
  · have h (z : ℂ) (hz : z ∈ interior (T.K i j)) : z ∈ ball (0:ℂ) 1 := by
      rw [← interior_closedBall' (0:ℂ) 1]
      exact interior_mono (T.sub i j) hz
    have hs := (disk_hol (u i)).mono (show interior (T.K i j) ⊆ ball (0:ℂ) 1 from h)
    have hg : DifferentiableOn ℂ (T.g i j) (interior (T.K i j)) :=
      fun z hz => (T.hg i j z (interior_subset hz)).differentiableAt.differentiableWithinAt
    have hw : DifferentiableOn ℂ (T.w i j) (interior (T.K i j)) :=
      fun z hz => (T.hw i j z (interior_subset hz)).differentiableAt.differentiableWithinAt
    have ht := (disk_hol (u j)).comp hw (fun z hz =>
      mem_ball_zero_iff.mpr (T.inner i j z (interior_subset hz)))
    exact (hs.sub (hg.mul ht)).congr (fun z hz => T.formula u i j (interior_subset hz))
  · obtain ⟨hjk,hw,hg⟩ := T.triple i j k z hj hk
    simp only [jumpMap,add_apply,sub_apply,
      smul_apply,smul_eq_mul,T.formula u _ _ hj,T.formula u _ _ hk,
      T.formula u _ _ hjk,hw,← hg]
    ring

/-- The actual coboundary with range in the closed cocycle subspace. -/
def delta : (ι → DiskAlgebra) →L[ℂ] ↥T.cocycles :=
  T.coboundary.codRestrict T.cocycles T.is_cocycle

end TrimmedAtlas

end ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix
end
