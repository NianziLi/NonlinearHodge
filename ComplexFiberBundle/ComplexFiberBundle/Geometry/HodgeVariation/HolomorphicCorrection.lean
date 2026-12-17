import ComplexFiberBundle.Geometry.HodgeVariation.LocalPotential

noncomputable section
open Filter Topology Set Metric
open scoped ContDiff Classical
open NonlinearHodge.PaperGeometry NonlinearHodge.PaperGeometry.CauchyTransform
open ComplexFiberBundle.Geometry.PeriodMaps.CechEstimate
namespace ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix
open LocalDolbeault

namespace DiskMotion.LocalDirections

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] {ι : Type}
  {D : CurveDisks X ι} {J : Type} [Fintype J] {P : LocalDirections D J}
  {T : P.cover.Embeddings} {u : J → ℂ} {v : ι ⊕ J → X → ℂ}


/-- Subtract the global infinitesimal discrepancy from the disk
potentials before passing to the Čech coboundary. -/
def correction (P : LocalDirections D J) (u : J → ℂ) (v : ι ⊕ J → X → ℂ)
    (i : ι) (z : ℂ) :=
  (∑ k, u k * extend (D.potential (P.a k) i) z) - P.field u v i ((D.e i).symm z)

theorem Trivial.hol_correction (h : P.Trivial T u v) (i : ι) {z : ℂ}
    (hz : z ∈ ball (0:ℂ) 1) : DifferentiableAt ℂ (P.correction u v i) z := by
  let x := (D.e i).symm z
  obtain ⟨r,(hr : x ∈ P.domain r)⟩ := P.cover.all x
  let j := P.center r
  have hi := D.domain i (ball_subset_closedBall hz)
  have hj : x ∈ (D.e j).source := center_source _ hr
  have hw := D.analytic i j ((D.e i).map_target hi) hj
  rw [(D.e i).right_inv hi] at hw
  have hg : AnalyticAt ℂ (D.g i j) z :=
    (D.analytic j i hj ((D.e i).map_target hi)).deriv.comp (f := D.w i j) hw
  have hv : AnalyticAt ℂ (v r ∘ (D.e j).symm) (D.w i j z) := h.hol r x hr
  have ha : DifferentiableAt ℂ (fun t => D.g i j t *
      v r ((D.e j).symm (D.w i j t))) z :=
    hg.differentiableAt.mul (hv.differentiableAt.comp z hw.differentiableAt)
  have hb : DifferentiableAt ℂ (fun t => ∑ k, u k *
      (extend (D.potential (P.a k) i) t -
        D.g i j t * P.localPotential r k (D.w i j t))) z :=
    DifferentiableAt.fun_sum fun k _ => (differentiableAt_const _).mul (local_difference hz hr k)
  apply (hb.add ha).congr_of_eventuallyEq
  filter_upwards [(D.e i).open_target.mem_nhds hi,
    ((D.e i).continuousAt_symm hi).preimage_mem_nhds ((P.cover.op r).mem_nhds hr)] with t ht ht'
  let y := (D.e i).symm t
  have hy : (D.e j).symm (D.w i j t) = y := (D.e j).left_inv (center_source _ ht')
  have hs : ∑ k, u k * (D.g i j t * P.localPotential r k (D.w i j t)) =
      D.g i j t * P.cover.velocity r y u := by
    rw [← P.sum_potential r u y,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    exact mul_left_comm _ _ _
  unfold correction
  simp only [Pi.add_apply]
  rw [h.local_field ((D.e i).map_target ht) (show y ∈ P.domain r from ht'),hy]
  simp only [mul_sub,Finset.sum_sub_distrib]
  rw [hs]
  change _ - D.g i j t * (P.cover.velocity r y u - v r y) = _
  ring

def Trivial.diskCorrection (h : P.Trivial T u v) (i : ι) : DiskAlgebra := by
  have hc : ContinuousOn (P.correction u v i) Disk := by
    intro z hz
    have hi := D.domain i hz
    have hp := h.continuous_field i _ ((D.e i).map_target hi)
    have hh : ContinuousWithinAt (fun t => ∑ k, u k * extend (D.potential (P.a k) i) t)
        Disk z :=
      (show Continuous (fun t => ∑ k, u k * extend (D.potential (P.a k) i) t) from
        continuous_finsetSum _ fun k _ => continuous_const.mul (extend_continuous _)).continuousWithinAt
    exact hh.sub (hp.comp (f := (D.e i).symm) ((D.e i).continuousAt_symm hi)).continuousWithinAt
  let f : C(↥Disk,ℂ) := ⟨fun z => P.correction u v i z,
    continuousOn_iff_continuous_domRestrict.mp hc⟩
  refine ⟨f,holomorphic_on_disk ?_⟩
  intro t ht
  apply DifferentiableAt.differentiableWithinAt
  exact (h.hol_correction i ht).congr_of_eventuallyEq
    (extend_eq_at _ _ (fun _ => rfl) (mem_ball_zero_iff.mp ht))

theorem Trivial.eval_diskCorrection (h : P.Trivial T u v) (i : ι) {z : ℂ} (hz : z ∈ Disk) :
    eval z (h.diskCorrection i) = P.correction u v i z := by
  rw [eval_mem hz]
  rfl

end DiskMotion.LocalDirections

end ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix
end
