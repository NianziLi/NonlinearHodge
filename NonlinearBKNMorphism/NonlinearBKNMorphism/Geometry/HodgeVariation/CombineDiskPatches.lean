import NonlinearBKNMorphism.Geometry.HodgeVariation.ProjectDiskPatching
import NonlinearBKNMorphism.Cohomology.Dolbeault.DolbeaultKernelCriterion
import NonlinearBKNMorphism.Geometry.PeriodMaps.DiskAlgebraEstimate

noncomputable section
open Filter Topology Set Metric MeasureTheory
open scoped ContDiff Convolution
open NonlinearHodge.PaperGeometry NonlinearHodge.PaperGeometry.CauchyTransform
open ComplexFiberBundle.Geometry.PeriodMaps.CechEstimate
namespace ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix


open LocalDolbeault


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem extend_eq_at (q : C(↥Disk,ℂ)) (v : ℂ → ℂ)
    (he : ∀ z : ↥Disk, q z = v z.val) {x : ℂ} (hx : ‖x‖ < 1) :
    extend q =ᶠ[𝓝 x] v := by
  filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hx)] with z hz
  have ht : z ∈ Disk := ball_subset_closedBall hz
  exact (extend_coe q ⟨z,ht⟩).trans (he _)

namespace Patching

theorem dbar_add {f g : ℂ → ℂ} {x : ℂ} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) :
    dbar (fun z => f z + g z) x 1 = dbar f x 1 + dbar g x 1 := by
  unfold dbar
  rw [fderiv_fun_add hf hg]
  simp only [antiPart_apply,add_apply,smul_eq_mul]
  ring

def plus (P Q : Patching E) : Patching E where
  A := P.A + Q.A
  B := P.B + Q.B
  smooth := by
    intro u z hz
    have hp := P.smooth u z hz
    have hq := Q.smooth u z hz
    constructor
    · exact (hp.1.add hq.1).congr_of_eventuallyEq (extend_eq_at _ _ (fun w => by
        simp only [Pi.add_apply,extend_coe]; rfl) hz)
    · exact (hp.2.add hq.2).congr_of_eventuallyEq (extend_eq_at _ _ (fun w => by
        simp only [extend_coe]; rfl) hz)
  deriv := by
    intro u z hz
    have he (R T : E →L[ℂ] C(↥Disk,ℂ)) :
        extend ((R + T) u) =ᶠ[𝓝 z] fun t => extend (R u) t + extend (T u) t :=
      extend_eq_at _ _ (fun w => by rw [extend_coe,extend_coe]; rfl) hz
    rw [dbar_congr_germ (he P.A Q.A),dbar_add (P.smooth u z hz).1 (Q.smooth u z hz).1,
      P.deriv u z hz,Q.deriv u z hz,(he P.B Q.B).self_of_nhds]

def zero (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] : Patching E where
  A := 0
  B := 0
  smooth := by
    intro u z hz
    have he : extend 0 = fun _ => 0 := by ext; simp [extend]
    simp only [zero_apply,he]
    exact ⟨differentiableAt_const _,contDiffAt_const⟩
  deriv := by
    intro u z hz
    have he : extend 0 = fun _ => 0 := by ext; simp [extend]
    simp only [zero_apply,he]
    rw [dbar_eq_zero_of_differentiableAt (differentiableAt_const _)]
    rfl

theorem family {ι : Type*} (P : ι → Patching E) (J : Finset ι) :
    ∃ Q : Patching E, Q.A = ∑ i ∈ J, (P i).A := by
  classical
  induction J using Finset.induction_on with
  | empty => exact ⟨zero _,by rw [Finset.sum_empty]; rfl⟩
  | @insert i J hi ih =>
    obtain ⟨Q,hQ⟩ := ih
    exact ⟨(P i).plus Q,by rw [Finset.sum_insert hi,← hQ];rfl⟩

theorem recovers (P : Patching E) {u : E} {v : DiskAlgebra} (ha : P.A u = v.val) :
    P.project u = v := by
  apply P.project_eq u v ha
  have hc : IsClosed {z | extend (P.B u) z = 0} :=
    isClosed_eq (extend_continuous _) continuous_const
  have h₁ : ball (0:ℂ) 1 ⊆ {z | extend (P.B u) z = 0} := by
    intro z hz
    have hz' := mem_ball_zero_iff.mp hz
    have hd : DifferentiableAt ℂ (extend (P.A u)) z :=
      ((disk_hol v).differentiableAt (isOpen_ball.mem_nhds hz)).congr_of_eventuallyEq
        (extend_eq_at _ _ (fun w => by rw [ha];exact (eval_mem w.property v).symm) hz')
    change extend (P.B u) z = 0
    rw [← P.deriv u z hz',dbar_eq_zero_of_differentiableAt hd]
    rfl
  have hh := closure_minimal h₁ hc
  rw [closure_ball (0:ℂ) (by norm_num : (1:ℝ) ≠ 0)] at hh
  ext z
  exact (extend_coe (P.B u) z).symm.trans (hh z.property)

end Patching

end ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix
end
