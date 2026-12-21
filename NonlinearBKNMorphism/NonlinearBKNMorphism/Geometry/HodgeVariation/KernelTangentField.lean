import NonlinearBKNMorphism.Geometry.HodgeVariation.CompatibleTangentFrames
import NonlinearBKNMorphism.Geometry.HodgeVariation.TangentDiskSystem
import NonlinearBKNMorphism.Geometry.HodgeVariation.NoInfinitesimalAutomorphisms
import NonlinearBKNMorphism.Geometry.HodgeVariation.AnalyticMarkingRigidity

noncomputable section
open Filter Topology Set Metric
open scoped ContDiff
open ComplexFiberBundle.Geometry.PeriodMaps.CechEstimate
namespace ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix

open SurfaceMarking
set_option maxHeartbeats 2400000

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] {ι : Type} [Fintype ι]

namespace CurveDisks
variable (D : CurveDisks X ι)
open SurfaceMarking.MarkedOrbit


def index (x : X) := (D.cover x).choose

omit [Fintype ι] in
theorem center (x : X) : x ∈ (D.d (D.index x)).inner (1/4) := (D.cover x).choose_spec

omit [Fintype ι] in
theorem smaller (x : X) : x ∈ (D.d (D.index x)).core (3/4) :=
  ⟨(D.center x).1,ball_subset_closedBall
    (ball_subset_ball (by norm_num : (1:ℝ)/4 ≤ 3/4) (D.center x).2)⟩

omit [Fintype ι] in
theorem larger (x : X) : x ∈ (D.d (D.index x)).inner 1 :=
  ⟨(D.center x).1,ball_subset_ball (by norm_num : (1:ℝ)/4 ≤ 1)
    (show D.e (D.index x) x ∈ ball (0:ℂ) (1/4) from (D.center x).2)⟩

def field (u : ι → DiskAlgebra) (a x : X) :=
  coef (chartAt ℂ a) (D.e (D.index x)) x * eval (D.e (D.index x) x) (u (D.index x))

variable [T2Space X]

theorem kernel_match {u : ι → DiskAlgebra} (hu : D.tangentAtlas.delta u = 0)
    {i j : ι} {x : X} (hi : x ∈ (D.d i).core 1) (hj : x ∈ (D.d j).core (3/4)) :
    eval (D.e i x) (u i) = D.frame i j x * eval (D.e j x) (u j) := by
  have hz : D.e i x ∈ D.overlap i j :=
    ⟨hi.2,show (D.e i).symm (D.e i x) ∈ (D.d j).core (3/4) from by
      rw [(D.e i).left_inv hi.1];exact hj⟩
  have h : D.tangentAtlas.coboundary u = 0 := congrArg Subtype.val hu
  have ht := D.tangentAtlas.formula u i j hz
  rw [h,map_zero] at ht
  change (0:ℂ) = eval (D.e i x) (u i) - D.frame i j ((D.e i).symm (D.e i x)) *
    eval (D.e j ((D.e i).symm (D.e i x))) (u j) at ht
  rw [(D.e i).left_inv hi.1] at ht
  exact sub_eq_zero.mp ht.symm

theorem field_local (h : ComplexAtlas X) {u : ι → DiskAlgebra}
    (hu : D.tangentAtlas.delta u = 0) {a x : X} {i : ι}
    (ha : x ∈ (chartAt ℂ a).source) (hi : x ∈ (D.d i).core 1) :
    D.field u a x = coef (chartAt ℂ a) (D.e i) x * eval (D.e i x) (u i) := by
  have hj : x ∈ (D.e (D.index x)).source := (D.center x).1
  have he : coef (chartAt ℂ a) (D.e i) x * D.frame i (D.index x) x =
      coef (chartAt ℂ a) (D.e (D.index x)) x :=
    coef_comp (b := D.e i) hi.1 hj ((D.d i).to_chart h hi.1 ha)
      (D.analytic _ _ hj hi.1)
  rw [D.kernel_match hu hi (D.smaller x),← mul_assoc,he]
  rfl

theorem field_holomorphic (h : ComplexAtlas X) {u : ι → DiskAlgebra}
    (hu : D.tangentAtlas.delta u = 0) : HolomorphicField (D.field u) := by
  constructor
  · intro a x ha
    let i := D.index x
    have hi : x ∈ (D.d i).inner 1 := D.larger x
    let c := chartAt ℂ a
    have ht : AnalyticAt ℂ (deriv (c ∘ (D.e i).symm)) (D.e i x) :=
      ((D.d i).to_chart h hi.1 ha).deriv
    have hv := (disk_hol (u i)).analyticOnNhd isOpen_ball (D.e i x) hi.2
    have hp := ht.mul hv
    have he : (D.e i ∘ c.symm) (c x) = D.e i x := congrArg (D.e i) (c.left_inv ha)
    rw [← he] at hp
    apply (hp.comp ((D.d i).from_chart h hi.1 ha)).congr
    have hm : (D.d i).inner 1 ∈ 𝓝 (c.symm (c x)) := by
      rw [c.left_inv ha]
      exact ((D.d i).open_inner 1).mem_nhds hi
    filter_upwards [(c.continuousAt_symm (c.map_source ha)).preimage_mem_nhds hm,
      c.open_target.mem_nhds (c.map_source ha)] with z hz hz'
    exact (D.field_local h hu (c.map_target hz')
      (i := i) ⟨hz.1,ball_subset_closedBall hz.2⟩).symm
  · intro a b x ha hb
    let i := D.index x
    have hi : x ∈ (D.e i).source := (D.center x).1
    unfold field
    change coef (chartAt ℂ b) (chartAt ℂ a) x *
      (coef (chartAt ℂ a) (D.e i) x * eval (D.e i x) (u i)) = _
    rw [← mul_assoc,coef_comp ha hi (h a b x ha hb) ((D.d i).to_chart h hi ha)]

end CurveDisks

end ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix
end
