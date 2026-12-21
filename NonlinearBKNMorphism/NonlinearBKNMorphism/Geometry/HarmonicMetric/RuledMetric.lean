import NonlinearBKNMorphism.Geometry.HarmonicMetric.RuledLineBundle
import NonlinearBKNMorphism.Cohomology.Sections.LineAtlas
import NonlinearBKNMorphism.Geometry.Subfibrations.HolomorphicRegularity
import NonlinearBKNMorphism.Geometry.Correspondence.SuspensionMorphism
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# A Hermitian metric on the theta-twisted hyperplane line

The line bundle core sends coordinates in frame p to coordinates in
frame q by multiplication by lineFactor p q. Hence the multiplier for
the frame identity eⱼ = gᵢⱼ eᵢ is lineFactor j i. The squared length of
each frame is assembled from local squared norms by a smooth partition
of unity over the projective total space.
-/

noncomputable section
namespace NonlinearBKNMorphism.Polarized.Jumping.Ruled

open Filter Set Topology Examples DegreeChange
open scoped Manifold ContDiff NonlinearBKNMorphism.Examples.Square

local notation "J" => 𝓘(ℂ,ℂ)
local notation "F" => (ℂ × ℂ)

local notation "M" => ((ℂ × ℂ) × ℂ)
variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]

namespace Atlas
variable (A : Atlas S)

variable [IsManifold J ∞ S]
local notation "R" => 𝓘(ℝ,M)

theorem lineFactor_regular (p q : LineIndex S) {x : A.Projective}
    (hp : x ∈ A.lineDomain p) (hq : x ∈ A.lineDomain q) :
    Bochner.Line.Regular (B := M) (A.lineFactor p q) x := by
  have h := A.lineFactor_hol p q hp hq
  have hr := Subfibrations.smoothAt_of_complex h
  exact ⟨hr, (Graphs.Suspension.complex_iff x (hr.mdifferentiableAt (by simp))).mp
    (h.mdifferentiableAt (by simp))⟩

variable [T2Space S] [CompactSpace S]

def lineWeights :
    {ρ : SmoothPartitionOfUnity (LineIndex S) R A.Projective univ //
      ρ.IsSubordinate A.lineDomain} := by
  let _ := Subfibrations.realAtlasOfComplex M A.Projective
  exact Classical.indefiniteDescription _
    (SmoothPartitionOfUnity.exists_isSubordinate R isClosed_univ A.lineDomain
      A.lineDomain_open (fun x _ => mem_iUnion.mpr (A.lineDomain_cover x)))

/-- Squared length of frame p, defined for every label of the line bundle core. -/
def lineMetric (p : LineIndex S) (x : A.Projective) : ℝ :=
  ∑ q ∈ A.lineWeights.val.finsupport x, A.lineWeights.val q x * ‖A.lineFactor p q x‖ ^ 2

theorem lineMetric_pos (p : LineIndex S) {x : A.Projective} (hp : x ∈ A.lineDomain p) :
    0 < A.lineMetric p x := by
  let ρ := A.lineWeights.val
  apply Finset.sum_pos
  · intro q hq
    have h := A.lineWeights.property q
      ((ρ.mem_fintsupport_iff _ _).mp (ρ.finsupport_subset_fintsupport _ hq))
    have hn : ρ q x ≠ 0 := (ρ.mem_finsupport x).mp hq
    exact mul_pos (lt_of_le_of_ne (ρ.nonneg q x) hn.symm)
      (pow_pos (norm_pos_iff.mpr (A.lineFactor_ne p q hp h)) _)
  · by_contra hempty
    have h := ρ.sum_finsupport x (mem_univ x)
    rw [Finset.not_nonempty_iff_eq_empty.mp hempty,Finset.sum_empty] at h
    exact zero_ne_one h

theorem lineMetric_smooth (p : LineIndex S) {x : A.Projective} (hp : x ∈ A.lineDomain p) :
    ContMDiffAt R 𝓘(ℝ,ℝ) ∞ (A.lineMetric p) x := by
  let ρ := A.lineWeights.val
  have he : A.lineMetric p =ᶠ[𝓝 x]
      fun y => ∑ q ∈ ρ.fintsupport x, ρ q y * ‖A.lineFactor p q y‖ ^ 2 := by
    filter_upwards [ρ.eventually_finsupport_subset x] with y hy
    apply Finset.sum_subset hy
    intro q _ hq
    rw [SmoothPartitionOfUnity.mem_finsupport,Function.mem_support] at hq
    rw [not_ne_iff.mp hq,zero_mul]
  refine ContMDiffAt.congr_of_eventuallyEq ?_ he
  apply ContMDiffAt.sum
  intro q hq
  have h := A.lineWeights.property q ((ρ.mem_fintsupport_iff _ _).mp hq)
  have hd : ContDiff ℝ ∞ (fun z : ℂ => ‖z‖ ^ 2) := contDiff_id.norm_sq ℂ
  exact ((ρ q).contMDiff x).mul
    ((hd.contMDiff _).comp x (A.lineFactor_regular p q hp h).1)

theorem lineMetric_change (p q : LineIndex S) {x : A.Projective}
    (hp : x ∈ A.lineDomain p) (hq : x ∈ A.lineDomain q) :
    A.lineMetric q x = A.lineMetric p x * ‖A.lineFactor q p x‖ ^ 2 := by
  let ρ := A.lineWeights.val
  unfold lineMetric
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro r hr
  have h := A.lineWeights.property r
    ((ρ.mem_fintsupport_iff _ _).mp (ρ.finsupport_subset_fintsupport _ hr))
  rw [← A.lineFactor_comp q p r hq hp h,norm_mul,mul_pow,mul_assoc]

/-- The Bochner line atlas of the actual holomorphic line bundle, with a smooth metric. -/
def metricAtlas : Bochner.Line.Atlas M A.Projective where
  U i := A.lineDomain (A.lineCore.indexAt i)
  opened _ := A.lineDomain_open _
  center i := A.lineCore.mem_baseSet_at i
  g i j := A.lineFactor (A.lineCore.indexAt j) (A.lineCore.indexAt i)
  reg _ _ _ hi hj := A.lineFactor_regular _ _ hj hi
  diag _ _ hi := A.lineFactor_self _ hi
  cocycle _ _ _ _ hi hj hk := A.lineFactor_comp _ _ _ hk hj hi
  h i := A.lineMetric (A.lineCore.indexAt i)
  pos _ _ hi := A.lineMetric_pos _ hi
  smooth _ _ hi := A.lineMetric_smooth _ hi
  metric _ _ _ hi hj := A.lineMetric_change _ _ hi hj

theorem metricAtlas_U (i : A.Projective) :
    A.metricAtlas.U i = A.lineDomain (A.lineCore.indexAt i) := rfl

theorem metricAtlas_g (i j : A.Projective) :
    A.metricAtlas.g i j = A.lineFactor (A.lineCore.indexAt j) (A.lineCore.indexAt i) := rfl

theorem metricAtlas_h (i : A.Projective) :
    A.metricAtlas.h i = A.lineMetric (A.lineCore.indexAt i) := rfl

theorem metricAtlas_transition (i j : A.Projective) {x : A.Projective}
    (hi : x ∈ A.metricAtlas.U i) (hj : x ∈ A.metricAtlas.U j) (z : ℂ) :
    (A.lineCore.localTriv (A.lineCore.indexAt j)).coordChangeL ℂ
      (A.lineCore.localTriv (A.lineCore.indexAt i)) x z = A.metricAtlas.g i j x * z :=
  A.line_local_change _ _ hj hi z

end Atlas
end NonlinearBKNMorphism.Polarized.Jumping.Ruled
