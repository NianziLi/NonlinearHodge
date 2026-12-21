import NonlinearBKNMorphism.Geometry.HodgeVariation.DiskAtlasCoboundary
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


def observe (i j : ι) : ↥T.cocycles →L[ℂ] C(↥(T.K i j),ℂ) :=
  (T.read i j).comp T.cocycles.subtypeL

theorem observe_eq (i j : ι) (z : ℂ) (u : ↥T.cocycles) :
    lookup (T.observe i j) z u = T.get i j z u.val := by
  unfold get lookup
  split <;> rfl

theorem observe_neg (i j : ι) (z : ℂ) (u : ↥T.cocycles) :
    lookup (-T.observe i j) z u = -T.get i j z u.val := by
  unfold get lookup
  split
  · rfl
  · simp

def row (i j : ι) : Row ι ↥T.cocycles where
  i := i
  j := j
  K := T.K i j
  sub := T.sub i j
  w := T.coord i j
  inner := fun z => T.inner i j z z.property
  g := T.factor i j
  read := T.observe i j
  hol := by
    intro u
    simp_rw [T.observe_eq]
    exact u.property.1 i j

def negative (i j : ι) : Row ι ↥T.cocycles :=
  { i := i
    j := j
    K := T.K i j
    sub := T.sub i j
    w := T.coord i j
    inner := fun z => T.inner i j z z.property
    g := T.factor i j
    read := -T.observe i j
    hol := by
      intro u
      simp_rw [T.observe_neg]
      exact (u.property.1 i j).neg }

theorem equation (i j : ι) : (T.row i j).Equation T.delta := by
  intro u z
  have hz : z.val ∈ T.K i j := z.property
  have h := T.formula u i j hz
  rw [T.get_mem _ _ hz] at h
  exact h

theorem contains (i k : ι) {z : ℂ} (hz : z ∈ Disk) (h : z ∈ tsupport (T.χ i k)) :
    z ∈ T.K i k := mem_of_mem_nhdsWithin hz (T.on_support i k z hz h)

theorem in_open (i k : ι) {z : ℂ} (hz : ‖z‖ < 1) (h : z ∈ tsupport (T.χ i k)) :
    z ∈ interior (T.K i k) := by
  have hd : Disk ∈ 𝓝 z := closedBall_mem_nhds_of_mem (mem_ball_zero_iff.mpr hz)
  apply mem_interior_iff_mem_nhds.mpr
  rw [← nhdsWithin_eq_nhds.mpr hd]
  exact T.on_support i k z (mem_of_mem_nhds hd) h

/-- Weighted observations come directly from the cocycle rows. -/
def piece (i k : ι) : Piece ↥T.cocycles where
  χ := T.χ i k
  smooth := T.smooth i k
  data := lookup (T.observe i k)
  bound := by
    refine ⟨1,zero_le_one,fun z hz hs => ?_⟩
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro u
    rw [one_mul,T.observe_eq,T.get_mem _ _ (T.contains i k hz hs)]
    exact (ContinuousMap.norm_coe_le_norm _ _).trans (norm_le_pi_norm u.val (i,k))
  cont := by
    intro u z hz hs
    simp_rw [T.observe_eq]
    have h : ContinuousOn (fun x => T.get i k x u.val) (T.K i k) := by
      apply continuousOn_iff_continuous_domRestrict.mpr
      exact (u.val (i,k)).continuous.congr fun t => (T.get_mem _ _ t.property u.val).symm
    exact (h z (T.contains i k hz hs)).mono_of_mem_nhdsWithin (T.on_support i k z hz hs)
  hol := by
    intro u z hz hs
    simp_rw [T.observe_eq]
    exact (u.property.1 i k).analyticOnNhd isOpen_interior z (T.in_open i k hz hs)

theorem compatibility (i j k : ι) : (T.row i j).Compatible (T.piece i k) := by
  intro z hz
  have hj : z.val ∈ T.K i j := z.property
  have h := T.on_support i k z (T.sub i j hj) hz
  refine ⟨T.negative j k,T.inner_support i j k z hj hz,?_⟩
  have ht : Tendsto (fun y : ↥(T.K i j) => y.val) (𝓝 z) (𝓝[Disk] z.val) :=
    tendsto_nhdsWithin_iff.mpr ⟨continuous_subtype_val.tendsto _,Eventually.of_forall
      (fun y => T.sub i j y.property)⟩
  filter_upwards [ht.eventually h] with y hy u
  change u.val (i,j) y - lookup (T.observe i k) y.val u =
    T.g i j y * lookup (-T.observe j k) (T.w i j y) u
  rw [T.observe_eq,T.observe_neg,mul_neg]
  have he : T.get i j y.val u.val - T.get i k y.val u.val =
      -(T.g i j y * T.get j k (T.w i j y) u.val) :=
    eq_neg_of_add_eq_zero_left (u.property.2 i j k y y.property hy)
  rw [T.get_mem i j y.property] at he
  exact he

end TrimmedAtlas

end ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix
end
