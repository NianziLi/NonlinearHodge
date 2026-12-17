import ComplexFiberBundle.Geometry.HodgeVariation.FlatEquation
import ComplexFiberBundle.Geometry.HodgeVariation.ChernVelocity

noncomputable section
open Set Filter
open scoped Topology ComplexConjugate ContDiff
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts
open ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift.HiggsData
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential

namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked.FramedAtlas

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {S G κ η Z : Type*} [TopologicalSpace S] [Group G] [TopologicalSpace G]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z] {H : Charts G Z η} {e : η}
    {j : CurveAtlas S κ} [IsTopologicalGroup G] [FiniteDimensional ℂ Z]

omit [FiniteDimensional ℂ Z] in
/-- The moving adjoint vector is differentiable already when the
right quotient is differentiable in the identity chart. -/
theorem adjoint_of_right_differentiable (hg : ComplexSemisimple H e)
    {g : ℂ → G} {z : ℂ} (hc : ContinuousAt g z)
    (hd : DifferentiableAt ℝ (fun ξ => H.c e (g ξ * (g z)⁻¹)) z) (a : Z) :
    DifferentiableAt ℝ (fun ξ => adjointAt H e (g ξ) a) z ∧
    ∀ d, fderiv ℝ (fun ξ => adjointAt H e (g ξ) a) z d =
      tangentBracket H e (rightVelocity H e g z d) (adjointAt H e (g z) a) := by
  let A := adjointAt H e (g z)
  let u := fun x => H.c e (g x * (g z)⁻¹)
  have h : DifferentiableAt ℂ (ComplexSemisimple.actionCurve H e (A a)) (u z) := by
    rw [show u z = H.c e 1 by simp [u]]
    exact hg.actionCurve_diff _
  have hv := (h.hasFDerivAt.restrictScalars ℝ).comp z hd.hasFDerivAt
  have he : (fun x => adjointAt H e (g x) a) =ᶠ[𝓝 z]
      ComplexSemisimple.actionCurve H e (A a) ∘ u := by
    have ht : ContinuousAt (fun x => g x * (g z)⁻¹) z := hc.mul continuousAt_const
    filter_upwards [ht.eventually ((H.c e).open_source.eventually_mem
      (show g z * (g z)⁻¹ ∈ (H.c e).source by simpa using hg.identityChart))] with x hx
    change adjointAt H e (g x) a = adjointAt H e ((H.c e).symm (H.c e (g x * (g z)⁻¹)))
      (adjointAt H e (g z) a)
    rw [(H.c e).left_inv hx,hg.adjoint_product,ContinuousLinearMap.comp_apply,hg.adjoint_inverse]
  have hh := hv.congr_of_eventuallyEq he
  refine ⟨hh.differentiableAt,fun d => ?_⟩
  rw [hh.fderiv,show u z = H.c e 1 by simp [u]]
  rfl

theorem adjoint_plane_parts (hg : ComplexSemisimple H e) {g : ℂ → G} {z : ℂ}
    (hc : ContinuousAt g z)
    (hd : DifferentiableAt ℝ (fun ξ => H.c e (g ξ * (g z)⁻¹)) z) (a p q : Z)
    (hv : ∀ d, rightVelocity H e g z d = -(d • p + conj d • q)) :
    letI := hg.chartRing
    letI := hg.chartAlgebra
    PlaneParts (fun ξ => adjointAt H e (g ξ) a) z
      (-⁅p,adjointAt H e (g z) a⁆) (-⁅q,adjointAt H e (g z) a⁆) := by
  let _ := hg.chartRing
  let _ := hg.chartAlgebra
  intro l
  obtain ⟨hf,he⟩ := adjoint_of_right_differentiable hg hc hd a
  let f := fun ξ => adjointAt H e (g ξ) a
  have hL := l.toContinuousLinearMap.hasFDerivAt (x := f z)
  have h := (hL.restrictScalars ℝ).comp z hf.hasFDerivAt
  have eq : (l.toContinuousLinearMap.restrictScalars ℝ).comp (fderiv ℝ f z) =
      planeDerivative (l (-⁅p,f z⁆)) (l (-⁅q,f z⁆)) := by
    apply ContinuousLinearMap.ext
    intro d
    change l (fderiv ℝ (fun ξ => adjointAt H e (g ξ) a) z d) = _
    rw [he d,planeDerivative_apply]
    change l ⁅rightVelocity H e g z d,f z⁆ = _
    rw [hv d,neg_lie,add_lie,smul_lie,smul_lie]
    simp only [map_neg,map_add,map_smul,smul_eq_mul]
    ring
  rw [← eq]
  exact h

/-- Flatness of the real right velocity forces the curvature equation
for the metric-compatible coefficient in the holomorphic frame. -/
theorem curvature_of_right_velocity (hg : ComplexSemisimple H e) :
    letI := hg.chartRing
    letI := hg.chartAlgebra
    ∀ {J : AdjointFrames j Z} (P : HiggsData J) (i : κ) (z : ℂ),
      z ∈ (j.e i).target → ∀ {B : ℂ → Z} {g : ℂ → G},
      (∀ l : Z →ₗ[ℂ] ℂ, ContDiffAt ℝ ∞ (fun w => l (B w)) z) →
      (∀ y : Z, ChernAt P i (fun _ => y) z ⁅B z,y⁆) →
      (∀ᶠ w in 𝓝 z, ContinuousAt g w ∧
        DifferentiableAt ℝ (fun ξ => H.c e (g ξ * (g w)⁻¹)) w ∧
        ∀ d, rightVelocity H e g w d =
          -(d • (B w + higgsPart P i w) + conj d • adjointPart P i w)) →
      DbarAt B z ⁅higgsPart P i z,adjointPart P i z⁆ := by
  let _ := hg.chartRing
  let _ := hg.chartAlgebra
  let _ : LieAlgebra.IsSemisimple ℂ Z := hg.semisimple_chart
  intro J P i z hz B g hb hm hs
  apply curvature_of_parallel_sections P i z hz hb hm
  intro u
  obtain ⟨a,ha⟩ := (hg.adjointEquiv (g z)).surjective u
  refine ⟨fun ξ => adjointAt H e (g ξ) a,ha,?_⟩
  filter_upwards [hs] with w hw
  exact adjoint_plane_parts hg hw.1 hw.2.1 a _ _ hw.2.2

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked.FramedAtlas
end