import ComplexFiberBundle.Geometry.HodgeVariation.CurveDolbeaultClasses
import ComplexFiberBundle.Geometry.HodgeVariation.DisjointClassRepresentatives
import ComplexFiberBundle.Cohomology.Dolbeault.DolbeaultKernelCriterion
import ComplexFiberBundle.Geometry.PeriodMaps.DiskAlgebraEstimate

noncomputable section
open Filter Topology Set Metric MeasureTheory
open scoped ContDiff Convolution
open NonlinearHodge.PaperGeometry NonlinearHodge.PaperGeometry.CauchyTransform
open ComplexFiberBundle.Geometry.PeriodMaps.CechEstimate
namespace ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix

open LocalDolbeault
set_option maxHeartbeats 2400000


variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] {ι : Type} [Fintype ι]

namespace CurveDisks
variable (D : CurveDisks X ι)

/-- A smooth cutoff in a specified preferred disk. -/
structure Cutoff (j : ι) (θ : X → ℂ) : Prop where
  small : tsupport θ ⊆ (D.d j).inner 1
  smooth : ∀ i z, z ∈ (D.e i).target → ContDiffAt ℝ ∞ (θ ∘ (D.e i).symm) z

variable [T2Space X]

omit [Fintype ι] in
theorem cutoff_exists (x : X) {U : Set X} (hu : U ∈ 𝓝 x) :
    ∃ θ : X → ℂ, D.Cutoff (D.index x) θ ∧ tsupport θ ⊆ U ∧ θ =ᶠ[𝓝 x] (fun _ => 1) := by
  classical
  let j := D.index x
  let c := D.e j
  have hx := D.larger x
  have hs : x ∈ c.source := hx.1
  have hn : c.target ∩ c.symm ⁻¹' (U ∩ (D.d j).inner 1) ∈ 𝓝 (c x) := by
    refine inter_mem (c.open_target.mem_nhds (c.map_source hs)) ?_
    apply (c.continuousAt_symm (c.map_source hs)).preimage_mem_nhds
    rw [c.left_inv hs]
    exact inter_mem hu (((D.d j).open_inner _).mem_nhds hx)
  obtain ⟨r,hr,hr'⟩ := nhds_basis_closedBall.mem_iff.mp hn
  let χ : ContDiffBump (c x) := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
  let θ := fun y => if y ∈ c.source then (χ (c y) : ℂ) else 0
  let K := c.symm '' closedBall (c x) r
  have hc : IsClosed K :=
    ((isCompact_closedBall _ _).image_of_continuousOn (c.symm.continuousOn.mono
      (fun _ h => (hr' h).1))).isClosed
  have hk : K ⊆ U ∩ (D.d j).inner 1 := by
    rintro _ ⟨z,hz,rfl⟩
    exact (hr' hz).2
  have ht : tsupport θ ⊆ K := by
    refine closure_minimal ?_ hc
    intro y hy
    by_cases hy' : y ∈ c.source
    · refine ⟨c y,?_,c.left_inv hy'⟩
      by_contra hf
      have hle : r ≤ dist (c y) (c x) := le_of_not_ge (fun h => hf (mem_closedBall.mpr h))
      apply hy
      simp [θ,hy',χ.zero_of_le_dist hle]
    · exact (hy (by simp [θ,hy'])).elim
  refine ⟨θ,⟨fun _ hy => (hk (ht hy)).2,?_⟩,fun _ hy => (hk (ht hy)).1,?_⟩
  · intro i z hz
    by_cases h : (D.e i).symm z ∈ c.source
    · have ha := D.analytic i j ((D.e i).map_target hz) h
      rw [(D.e i).right_inv hz] at ha
      have hθ : ContDiffAt ℝ ∞ (fun t => (χ (D.w i j t) : ℂ)) z :=
        Complex.ofRealCLM.contDiff.contDiffAt.comp z
          (χ.contDiff.contDiffAt.comp z (ha.contDiffAt.restrict_scalars ℝ))
      apply hθ.congr_of_eventuallyEq
      filter_upwards [((D.e i).continuousAt_symm hz).preimage_mem_nhds
        (c.open_source.mem_nhds h)] with t hh
      exact ite_eq_left hh
    have h₀ : (D.e i).symm z ∉ tsupport θ := fun hh => h (hk (ht hh)).2.1
    apply (contDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq
    exact ((D.e i).continuousAt_symm hz).eventually (notMem_tsupport_iff_eventuallyEq.mp h₀)
  · filter_upwards [c.open_source.mem_nhds hs,(c.continuousAt hs).preimage_mem_nhds
      (closedBall_mem_nhds (c x) χ.rIn_pos)] with y hy hy'
    simp [θ,hy,χ.one_of_mem_closedBall hy']

omit [Fintype ι] [T2Space X] in
theorem Cutoff.multiply {D : CurveDisks X ι} {j : ι} {θ : X → ℂ}
    (h : D.Cutoff j θ) (a : ↥D.forms) : θ * a.val ∈ D.forms := by
  intro i z hz
  have eq : D.localForm (θ * a.val) i =
      fun t => θ ((D.e i).symm t) * D.localForm a.val i t := by
    funext t
    simp only [localForm,Pi.mul_apply]
    ring
  rw [eq]
  exact (h.smooth i z (D.domain i (ball_subset_closedBall hz))).mul (a.property i z hz)

end CurveDisks

end ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix
end
