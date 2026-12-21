import NonlinearBKNMorphism.Geometry.HodgeVariation.CompactCauchyCorrection
import NonlinearBKNMorphism.Geometry.HodgeVariation.SolveHolomorphicOverlapEquations
import NonlinearBKNMorphism.Cohomology.Dolbeault.DolbeaultKernelCriterion
import NonlinearBKNMorphism.Geometry.PeriodMaps.DiskAlgebraEstimate

noncomputable section
open Filter Topology Set Metric MeasureTheory
open scoped ContDiff Convolution
open NonlinearHodge.PaperGeometry NonlinearHodge.PaperGeometry.CauchyTransform
open ComplexFiberBundle.Geometry.PeriodMaps.CechEstimate
namespace ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix



variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

variable {K : Set ℂ} [CompactSpace ↥K]

open Classical in
def lookup (R : E →L[ℂ] C(↥K,ℂ)) (z : ℂ) : E →L[ℂ] ℂ :=
  if h : z ∈ K then evaluation R ⟨z,h⟩ else 0

omit [CompactSpace ↥K] in
theorem lookup_mem (R : E →L[ℂ] C(↥K,ℂ)) {z : ℂ} (hz : z ∈ K) (u : E) :
    lookup R z u = R u ⟨z,hz⟩ := by
  rw [lookup,dite_eq_left hz]
  rfl

def InteriorHol (R : E →L[ℂ] C(↥K,ℂ)) := ∀ u,
  DifferentiableOn ℂ (fun z => lookup R z u) (interior K)

omit [CompactSpace ↥K] in
theorem continuous_lookup {R : E →L[ℂ] C(↥K,ℂ)} (h : InteriorHol R)
    {x : ℂ} (hx : x ∈ interior K) : ContinuousAt (lookup R) x := by
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hx)
  let a : ℂ := (r/2 : ℝ)
  have har : ‖a‖ = r/2 := by rw [show a = ↑(r/2) from rfl,Complex.norm_real,Real.norm_of_nonneg (half_pos hr).le]
  have ha : a ≠ 0 := norm_pos_iff.mp (by rw [har];exact half_pos hr)
  let f := fun z : ℂ => x + a*z
  have hf : Differentiable ℂ f := (differentiable_const _).add ((differentiable_const _).mul differentiable_id)
  have hD (z : ℂ) (hz : z ∈ Disk) : f z ∈ interior K := by
    apply hsub
    rw [mem_ball,dist_eq_norm]
    change ‖x+a*z-x‖ < r
    rw [add_sub_cancel_left,norm_mul,har]
    exact (mul_le_of_le_one_right (half_pos hr).le (mem_closedBall_zero_iff.mp hz)).trans_lt
      (half_lt_self hr)
  let e : C(↥Disk,↥K) := ⟨fun z => ⟨f z.val,interior_subset (hD z z.property)⟩,
    (hf.continuous.comp continuous_subtype_val).subtype_mk _⟩
  let A := (ContinuousMap.compCLM ℂ ℂ e).comp R
  have hA (u : E) : A u ∈ diskSpace := by
    apply holomorphic_on_disk
    intro z hz
    have h₁ := hD z (ball_subset_closedBall hz)
    have h₂ := ((h u).differentiableAt (isOpen_interior.mem_nhds h₁)).comp z (hf z)
    exact (h₂.congr_of_eventuallyEq
      (extend_eq_at _ _ (fun t => (lookup_mem R (interior_subset (hD t t.property)) u).symm)
        (mem_ball_zero_iff.mp hz))).differentiableWithinAt
  let T := A.codRestrict diskSpace hA
  let g := fun z => (z-x)/a
  have hc : Continuous g := (continuous_id.sub continuous_const).div_const _
  have hg : ‖g x‖ < 1 := by simp [g]
  have hh := (eval_hol hg).continuousAt.comp (f := g) hc.continuousAt
  have hT : ContinuousAt (fun z => (eval (g z)).comp T) x :=
    hh.clm_comp continuousAt_const
  apply hT.congr_of_eventuallyEq
  filter_upwards [(hc.tendsto x) (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hg))] with t ht
  have ht' : g t ∈ Disk := ball_subset_closedBall ht
  ext u
  change lookup R t u = eval (g t) (T u)
  rw [eval_mem ht']
  have he : f (g t) = t := by simp [f,g,mul_div_cancel₀ _ ha]
  have h₁ := lookup_mem R (interior_subset (hD _ ht')) u
  exact (congrArg (fun y => lookup R y u) he.symm).trans h₁

end ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix
end
