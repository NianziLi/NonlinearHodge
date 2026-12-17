import ComplexFiberBundle.Geometry.HodgeVariation.ChernVelocity
import ComplexFiberBundle.Geometry.HodgeVariation.SmoothIntoGroup

noncomputable section
open Set Filter
open scoped ContDiff Topology ComplexConjugate
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts
open ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential

namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked.FramedAtlas

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {S G κ η Z : Type*} [TopologicalSpace S] [Group G] [TopologicalSpace G]
  [NormedAddCommGroup Z] [NormedSpace ℂ Z] {H : Charts G Z η} {e : η}
  {j : CurveAtlas S κ}

variable [IsTopologicalGroup G] [FiniteDimensional ℂ Z] {f : ℂ → G} {z : ℂ}
open ProductChart


theorem rightVelocity_joint (hg : ComplexSemisimple H e) (hf : Into H f z) :
    ContDiffAt ℝ ∞ (fun p : ℂ × ℂ => H.c e (f p.1 * (f p.2)⁻¹)) (z,z) := by
  have h₁ : Into H (fun p : ℂ × ℂ => f p.1) (z,z) :=
    ⟨hf.1.comp continuousAt_fst,fun i hi => (hf.2 i hi).comp (f := Prod.fst) (z,z) contDiffAt_fst⟩
  have h₂ : Into H (fun p : ℂ × ℂ => f p.2) (z,z) :=
    ⟨hf.1.comp continuousAt_snd,fun i hi => (hf.2 i hi).comp (f := Prod.snd) (z,z) contDiffAt_snd⟩
  have h := ProductChart.Into.mul hg h₁ (ProductChart.Into.inv hg h₂)
  exact h.2 e (by simpa using hg.identityChart)

theorem rightChart_smooth (hg : ComplexSemisimple H e) (hf : Into H f z) :
    ContDiffAt ℝ ∞ (fun x => H.c e (f x * (f z)⁻¹)) z := by
  exact (rightVelocity_joint hg hf).comp (f := fun x => (x,z)) z
    (show ContDiffAt ℝ ∞ (fun x : ℂ => (x,z)) z from contDiffAt_id.prodMk contDiffAt_const)

/-- Differentiate the joint ratio in the first variable and restrict to
the diagonal. This avoids differentiating a moving choice of charts. -/
theorem rightVelocity_smooth (hg : ComplexSemisimple H e) (hf : Into H f z) (d : ℂ) :
    ContDiffAt ℝ ∞ (fun x => rightVelocity H e f x d) z := by
  let R := fun p : ℂ × ℂ => H.c e (f p.1 * (f p.2)⁻¹)
  have hR : ContDiffAt ℝ ∞ R (z,z) := rightVelocity_joint hg hf
  have hd : ContDiffAt ℝ ∞ (fderiv ℝ R) (z,z) := hR.fderiv_right (by simp)
  have hΔ : ContDiffAt ℝ ∞ (fun x : ℂ => (x,x)) z := contDiffAt_id.prodMk contDiffAt_id
  have h : ContDiffAt ℝ ∞ (fun x : ℂ => fderiv ℝ R (x,x) (d,0)) z :=
    (hd.comp (f := fun x => (x,x)) z hΔ).clm_apply contDiffAt_const
  apply h.congr_of_eventuallyEq
  filter_upwards [hΔ.continuousAt.eventually
    ((hR.of_le (show (1:ℕ∞ω) ≤ ∞ by simp)).eventually (by simp))] with x hx
  have hr := (hx.differentiableAt (by simp)).hasFDerivAt
  have hs := hr.comp (f := fun w => (w,x)) x ((hasFDerivAt_id (𝕜 := ℝ) x).prodMk (hasFDerivAt_const (𝕜 := ℝ) x x))
  exact congrArg (fun T : ℂ →L[ℝ] Z => T d) hs.fderiv

theorem rightOne_smooth (hg : ComplexSemisimple H e) (hf : Into H f z) :
    ContDiffAt ℝ ∞ (rightOne H e f) z :=
  contDiffAt_const.smul ((rightVelocity_smooth hg hf 1).sub
    (contDiffAt_const.smul (rightVelocity_smooth hg hf Complex.I)))

theorem rightBar_smooth (hg : ComplexSemisimple H e) (hf : Into H f z) :
    ContDiffAt ℝ ∞ (rightBar H e f) z :=
  contDiffAt_const.smul ((rightVelocity_smooth hg hf 1).add
    (contDiffAt_const.smul (rightVelocity_smooth hg hf Complex.I)))

theorem adjoint_real_velocity (hg : ComplexSemisimple H e) (hf : Into H f z) (a : Z) :
    DifferentiableAt ℝ (fun x => adjointAt H e (f x) a) z ∧
    ∀ d, fderiv ℝ (fun x => adjointAt H e (f x) a) z d =
      tangentBracket H e (rightVelocity H e f z d) (adjointAt H e (f z) a) := by
  let A := adjointAt H e (f z)
  let u := fun x => H.c e (f x * (f z)⁻¹)
  have hu : DifferentiableAt ℝ u z := (rightChart_smooth hg hf).differentiableAt (by simp)
  have h : DifferentiableAt ℂ (ComplexSemisimple.actionCurve H e (A a)) (u z) := by
    rw [show u z = H.c e 1 by simp [u]]
    exact hg.actionCurve_diff _
  have hv := (h.hasFDerivAt.restrictScalars ℝ).comp z hu.hasFDerivAt
  have he : (fun x => adjointAt H e (f x) a) =ᶠ[𝓝 z]
      ComplexSemisimple.actionCurve H e (A a) ∘ u := by
    have ht : ContinuousAt (fun x => f x * (f z)⁻¹) z := hf.1.mul continuousAt_const
    filter_upwards [ht.eventually ((H.c e).open_source.eventually_mem
      (show f z * (f z)⁻¹ ∈ (H.c e).source by simpa using hg.identityChart))] with x hx
    change adjointAt H e (f x) a = adjointAt H e ((H.c e).symm (H.c e (f x * (f z)⁻¹)))
      (adjointAt H e (f z) a)
    rw [(H.c e).left_inv hx,hg.adjoint_product,ContinuousLinearMap.comp_apply,hg.adjoint_inverse]
  have hh := hv.congr_of_eventuallyEq he
  refine ⟨hh.differentiableAt,fun d => ?_⟩
  rw [hh.fderiv,show u z = H.c e 1 by simp [u]]
  rfl

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked.FramedAtlas
end
