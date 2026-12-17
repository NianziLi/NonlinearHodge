import ComplexFiberBundle.Geometry.HodgeVariation.CutoffTangentFields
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

variable {j : ι} {θ : X → ℂ} {f : ℂ → ℂ} (h : D.Cutoff j θ)
    (hf : ∀ t ∈ ball (0:ℂ) 1, ContDiffAt ℝ ∞ f t)

omit [Fintype ι] in
theorem induced_support : tsupport (D.induced (D.cutVector h hf)) ⊆ tsupport θ := by
  refine closure_minimal ?_ (isClosed_tsupport _)
  intro x hx
  by_contra hs
  let i := D.index x
  have hi : x ∈ (D.e i).source := (D.center x).1
  have hθ : θ =ᶠ[𝓝 ((D.e i).symm (D.e i x))] 0 := by
    rw [(D.e i).left_inv hi]
    exact notMem_tsupport_iff_eventuallyEq.mp hs
  have hz : extend (D.cutVector h hf i) =ᶠ[𝓝 (D.e i x)] (fun _ => 0) := by
    refine (D.cut_agrees h hf i (D.larger x).2).trans ?_
    filter_upwards [((D.e i).continuousAt_symm ((D.e i).map_source hi)).eventually hθ] with t ht
    simp [cutoffField,ht]
  apply hx
  change dbar (extend (D.cutVector h hf i)) (D.e i x) 1 = 0
  rw [dbar_congr_germ hz,dbar_eq_zero_of_differentiableAt (differentiableAt_const (0:ℂ))]
  rfl

omit [Fintype ι] in
theorem agrees_near {x : X} (hx : x ∈ (D.e j).source)
    (hθ : θ =ᶠ[𝓝 x] (fun _ => 1)) (hx' : D.e j x ∈ ball (0:ℂ) 1) :
    extend (D.cutVector h hf j) =ᶠ[𝓝 (D.e j x)] f := by
  refine (D.cut_agrees h hf j hx').trans ?_
  have hm := (D.e j).map_source hx
  have he : θ =ᶠ[𝓝 ((D.e j).symm (D.e j x))] (fun _ => 1) := by
    rwa [(D.e j).left_inv hx]
  filter_upwards [((D.e j).continuousAt_symm hm).eventually he,
    (D.e j).open_target.mem_nhds hm] with z hz ht
  unfold cutoffField g w
  rw [hz,D.frame_self _ ((D.e j).map_target ht),Function.comp_apply,
    (D.e j).right_inv ht,one_mul,one_mul]

omit [Fintype ι] in
theorem value_ext {a b : X → ℂ} {x : X} (hx : x ∈ (D.e j).source)
    (he : D.localForm a j (D.e j x) = D.localForm b j (D.e j x)) : a x = b x := by
  have hi : x ∈ (D.e (D.index x)).source := (D.center x).1
  have ht : D.twist j (D.index x) x * D.twist (D.index x) j x = 1 := by
    rw [D.twist_comp _ _ _ hx hi hx,twist,D.frame_self _ hx,star_one,one_mul]
  simp only [localForm,(D.e j).left_inv hx] at he
  exact mul_left_cancel₀ (left_ne_zero_of_mul (ht.trans_ne one_ne_zero)) he

variable [T2Space X]

theorem kernel_germ (a : ↥D.forms) (x : X) (U : Set X) (hu : U ∈ 𝓝 x) :
    ∃ b : ↥D.forms, D.classMap b = 0 ∧ tsupport b.val ⊆ U ∧ b.val =ᶠ[𝓝 x] a.val := by
  obtain ⟨φ,hφ,hU,h1⟩ := D.cutoff_exists x hu
  let i := D.index x
  have ha := D.potential_is_primitive a
  let F := D.cutVector hφ (ha.smooth i)
  have h0 : D.difference F = 0 := D.cut_zero hφ (ha.smooth i)
  have hm : D.difference F ∈ D.tangentAtlas.cocycles := h0.symm ▸ D.tangentAtlas.cocycles.zero_mem
  have hs : SmoothInside F := D.cut_smooth hφ (ha.smooth i)
  let b : ↥D.forms := ⟨_,D.induced_mem hs hm⟩
  refine ⟨b,?_,(D.induced_support hφ (ha.smooth i)).trans hU,?_⟩
  · have hb := D.induced_class hs hm
    rw [show (⟨D.difference F,hm⟩ : ↥D.tangentAtlas.cocycles) = 0 from Subtype.ext h0,
      map_zero] at hb
    exact hb
  · have hn := ((D.d i).open_inner 1).mem_nhds (D.larger x)
    filter_upwards [hn,eventually_eventually_nhds.mpr h1] with y hy hey
    have hj : D.e i y ∈ ball (0:ℂ) 1 := hy.2
    apply D.value_ext (j := i) hy.1
    exact (D.induced_eq hs hm i hj).symm.trans
      ((congrArg (fun A : ℂ →L[ℝ] ℂ => A 1)
        (dbar_congr_germ (D.agrees_near hφ (ha.smooth i) hy.1 hey hj))).trans
          (ha.deriv i _ hj))

end CurveDisks

end ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix
end
