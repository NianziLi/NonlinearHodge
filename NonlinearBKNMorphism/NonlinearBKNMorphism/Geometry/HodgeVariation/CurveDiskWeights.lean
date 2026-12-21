import NonlinearBKNMorphism.Geometry.HodgeVariation.LargeCurveCoordinates
import NonlinearBKNMorphism.Geometry.HodgeVariation.FiniteCohomologyOfDiskTransitions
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

def smallBump : ContDiffBump (0:ℂ) := ⟨1/4,1/2,by norm_num,by norm_num⟩
def outerBump : ContDiffBump (0:ℂ) := ⟨1,3/2,by norm_num,by norm_num⟩

open Classical in
def bump (i : ι) (x : X) :=
  if x ∈ (D.d i).e.source then smallBump ((D.d i).e x) else 0

def total (x : X) := ∑ i, D.bump i x

def ρ (k : ι) (x : X) : ℂ := ↑(D.bump k x / D.total x)

def weight (i k : ι) (z : ℂ) : ℂ := (outerBump z : ℂ) * D.ρ k ((D.d i).e.symm z)

theorem total_pos (x : X) : 0 < D.total x := by
  obtain ⟨i,hi⟩ := D.cover x
  refine Finset.sum_pos' (fun k _ => ?_) ⟨i,Finset.mem_univ _,?_⟩
  · unfold bump
    split
    · exact smallBump.nonneg
    · exact le_rfl
  · rw [bump,ite_eq_left hi.1,smallBump.one_of_mem_closedBall (ball_subset_closedBall hi.2)]
    exact zero_lt_one

theorem unity (i : ι) (z : ℂ) (hz : z ∈ Disk) : ∑ k, D.weight i k z = 1 := by
  unfold weight ρ
  rw [← Finset.mul_sum,outerBump.one_of_mem_closedBall hz,Complex.ofReal_one,one_mul,
    ← Complex.ofReal_sum,← Finset.sum_div]
  exact (congrArg Complex.ofReal (div_self (D.total_pos ((D.d i).e.symm z)).ne')).trans
    Complex.ofReal_one

omit [Fintype ι] in
theorem outside {k : ι} {x : X} (hx : x ∉ (D.d k).core (1/2)) :
    D.bump k x = 0 := by
  unfold bump
  split
  · rename_i hs
    have h : (D.d k).e x ∉ closedBall 0 (1/2) := fun he => hx ⟨hs,he⟩
    exact smallBump.zero_of_le_dist (le_of_not_ge (fun he => h (mem_closedBall.mpr he)))
  · rfl

variable [T2Space X]

omit [Fintype ι] in
theorem bump_smooth (i k : ι) {z : ℂ} (hz : z ∈ (D.d i).e.target) :
    ContDiffAt ℝ ∞ (D.bump k ∘ (D.d i).e.symm) z := by
  let x := (D.d i).e.symm z
  have ht := (D.d i).e.continuousAt_symm hz
  by_cases h : x ∈ (D.d k).e.source
  · have ha := (D.d i).transition (D.d k) ((D.d i).e.map_target hz) h
    rw [(D.d i).e.right_inv hz] at ha
    have hd : ContDiffAt ℝ ∞ (smallBump ∘ ((D.d k).e ∘ (D.d i).e.symm)) z :=
      smallBump.contDiff.contDiffAt.comp z (ha.contDiffAt.restrict_scalars ℝ)
    apply hd.congr_of_eventuallyEq
    filter_upwards [ht.preimage_mem_nhds ((D.d k).e.open_source.mem_nhds h)] with t hs
    exact ite_eq_left hs
  have hc : x ∉ (D.d k).core (1/2) := fun hx => h hx.1
  apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
  filter_upwards [ht.preimage_mem_nhds (((D.d k).compact_core (by norm_num : (1:ℝ)/2 ≤ 2)).isClosed.isOpen_compl.mem_nhds hc)] with t hs
  exact D.outside hs

theorem smooth (i k : ι) : ContDiff ℝ ∞ (D.weight i k) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases h : z ∈ closedBall (0:ℂ) 2
  · have ht := (D.d i).large h
    have hs (j : ι) := D.bump_smooth i j ht
    have hsum : ContDiffAt ℝ ∞ (D.total ∘ (D.d i).e.symm) z := by
      change ContDiffAt ℝ ∞ (fun t => ∑ j, D.bump j ((D.d i).e.symm t)) z
      exact ContDiffAt.sum (fun j _ => hs j)
    have hr := (hs k).div hsum (D.total_pos ((D.d i).e.symm z)).ne'
    exact (Complex.ofRealCLM.contDiff.contDiffAt.comp z outerBump.contDiff.contDiffAt).mul
      (Complex.ofRealCLM.contDiff.contDiffAt.comp z hr)
  apply (contDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq
  filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds h] with y hy
  have h2 : 2 < dist y (0:ℂ) := lt_of_not_ge (fun hle => hy (mem_closedBall.mpr hle))
  have hh : outerBump y = 0 :=
    outerBump.zero_of_le_dist (le_trans (by norm_num : (3:ℝ)/2 ≤ 2) h2.le)
  simp [weight,hh]

theorem inside_core (i k : ι) {z : ℂ} (hz : z ∈ Disk) (h : z ∈ tsupport (D.weight i k)) :
    (D.d i).e.symm z ∈ (D.d k).core (1/2) := by
  by_contra hn
  apply notMem_tsupport_iff_eventuallyEq.mpr _ h
  have ht := (D.d i).e.continuousAt_symm ((D.d i).domain hz)
  filter_upwards [ht.preimage_mem_nhds (((D.d k).compact_core
    (by norm_num : (1:ℝ)/2 ≤ 2)).isClosed.isOpen_compl.mem_nhds hn)] with t hs
  simp [weight,ρ,D.outside hs]

end CurveDisks

end ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix
end
