import NonlinearBKNMorphism.Geometry.HarmonicMetrics.AnalyticMatrixGroup

/-! The ambient matrix exponential realizes every tangent direction
of an arbitrary analytic presentation of a reductive group. -/

noncomputable section
open Set Filter NormedSpace
open scoped Topology Manifold ContDiff
open ComplexFiberBundle.Geometry.HarmonicMetrics.MatrixAtlas

namespace NzLean.NonlinearHarmonicMetrics.Definition520.ReductiveGroup

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable (R : ReductiveGroup) (p : R.AnalyticPresentation)

/-- A lifted tangent vector in the ambient algebra for a given
coordinate velocity. The chosen chart is not assumed exponential. -/
theorem AnalyticPresentation.lift_velocity (v : p.G.model) :
    ∃ w ∈ matrixTangent R.rep, p.P (R.coords w) = v := by
  let c := chartAt p.G.model (1 : p.G.carrier)
  have hc : c 1 = 0 := by
    change chartAt p.G.model (1 : p.G.carrier) 1 = 0
    rw [p.chart,inv_mul_cancel,map_one,sub_self,map_zero]
  have ht : (0 : p.G.model) ∈ c.target := by rw [← hc]; exact c.map_source (mem_chart_source _ _)
  have h₁ : c.symm 0 = 1 := by rw [← hc]; exact c.left_inv (mem_chart_source _ _)
  let h := fun z : p.G.model => R.rep (p.e.symm (c.symm z))
  have h₀ : h 0 = 1 := by simp only [h,h₁,map_one]
  have hd : DifferentiableAt ℂ h 0 := by
    have d : MDifferentiableAt 𝓘(ℂ,p.G.model) 𝓘(ℂ,p.G.model) c.symm 0 :=
      (mdifferentiable_chart (1:p.G.carrier)).mdifferentiableAt_symm ht
    have e := (p.analytic.mdifferentiable (by simp) (c.symm 0)).comp 0 d
    have eh : h = R.coords.symm ∘ (fun g => R.coord (p.e.symm g)) ∘ c.symm := by
      funext z
      simp only [Function.comp_apply,h,← R.coords_rep,ContinuousLinearEquiv.symm_apply_apply]
    rw [eh]
    exact R.coords.symm.differentiableAt.comp 0 (mdifferentiableAt_iff_differentiableAt.mp e)
  let w := fderiv ℂ h 0 v
  refine ⟨w,?_,?_⟩
  · intro f hf he
    have df : HasFDerivAt f (fderiv ℂ f 1) (h 0) := by
      rw [h₀]
      exact (hf.differentiable (by simp) 1).hasFDerivAt
    have hh : f ∘ h = (fun _ => 0) := funext fun z => he _
    have eq := (df.comp 0 hd.hasFDerivAt).unique ((hasFDerivAt_const (0:ℂ) (0:p.G.model)).congr_of_eventuallyEq
      (Eventually.of_forall (fun z => congrFun hh z)))
    exact DFunLike.congr_fun eq v
  · have he : (fun z => p.P (R.coords (h z) - R.coord 1)) =ᶠ[𝓝 0] id := by
      filter_upwards [c.open_target.mem_nhds ht] with z hz
      have hchart := p.chart 1 (c.symm z)
      rw [inv_one,one_mul] at hchart
      unfold h
      rw [R.coords_rep,← hchart]
      exact c.right_inv hz
    have hl := p.P.hasFDerivAt.comp 0
      ((R.coords.hasFDerivAt.comp 0 hd.hasFDerivAt).sub_const (R.coord 1))
    exact DFunLike.congr_fun (hl.unique ((hasFDerivAt_id (𝕜:=ℂ) (0:p.G.model)).congr_of_eventuallyEq he)) v

private theorem real_exp_curve {V : Type} [NormedRing V] [NormedAlgebra ℂ V]
    [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V] [CompleteSpace V] (w : V) :
    exp (((0:ℝ):ℂ) • w) = 1 ∧
    (∀ t u : ℝ, exp (((t+u:ℝ):ℂ) • w) = exp ((t:ℂ) • w) * exp ((u:ℂ) • w)) ∧
    HasDerivAt (fun t : ℝ => exp ((t:ℂ) • w)) w 0 := by
  refine ⟨by rw [Complex.ofReal_zero,zero_smul,exp_zero],?_,?_⟩
  · intro t u
    rw [Complex.ofReal_add,add_smul]
    let _ : NormedAlgebra ℚ V := NormedAlgebra.restrictScalars ℚ ℂ V
    exact exp_add_of_commute (((Commute.refl w).smul_left (t:ℂ)).smul_right (u:ℂ))
  · have d : HasDerivAt (fun z : ℂ => exp (z • w)) w 0 := by
      simpa only [zero_smul,exp_zero,one_mul] using! hasDerivAt_exp_smul_const w (0:ℂ)
    have r : HasDerivAt (fun z : ℂ => exp (z • w)) w ((0:ℝ):ℂ) := by rw [Complex.ofReal_zero]; exact d
    have h := (r.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt (0:ℝ) Complex.ofRealCLM.hasDerivAt
    change HasDerivAt (fun t : ℝ => exp ((t:ℂ) • w)) (((1:ℝ):ℂ) • w) 0 at h
    rwa [Complex.ofReal_one,one_smul] at h

/-- In the matrix-and-inverse embedding this curve is the actual
exponential of an ambient tangent vector and its velocity in the chosen
chart is the prescribed v. -/
theorem AnalyticPresentation.oneParameter
    [NormedSpace ℝ p.G.model] [IsScalarTower ℝ ℂ p.G.model] (v : p.G.model) :
    ∃ (c : ℝ → p.G.carrier) (w : R.A),
      c 0 = 1 ∧ (∀ t u, c (t+u) = c t * c u) ∧
      (∀ t, R.rep (p.e.symm (c t)) = exp ((t:ℂ) • w)) ∧
      ContinuousAt c 0 ∧ HasDerivAt (fun t => chartAt p.G.model (1:p.G.carrier) (c t)) v 0 ∧
      ∀ i, DifferentiableAt ℝ (fun t => R.coord (p.e.symm (c t)) i) 0 := by
  obtain ⟨w,hw,hv⟩ := AnalyticPresentation.lift_velocity R p v
  have hex (t : ℝ) : exp ((t:ℂ) • w) ∈ Set.range R.rep := by
    exact ComplexFiberBundle.Geometry.HarmonicMetrics.MatrixAtlas.exp_mem (A:=R.A) R.rep
      (fun a ha => R.rep_closed a ha) ((matrixTangent R.rep).smul_mem (t:ℂ) hw)
  choose b hb using hex
  let c := fun t => p.e (b t)
  have hrep (t : ℝ) : R.rep (p.e.symm (c t)) = exp ((t:ℂ) • w) := by
    simp only [c,MulEquiv.symm_apply_apply,hb]
  let _ : CompleteSpace R.A := FiniteDimensional.completeSpace ℂ R.A
  obtain ⟨he₀,hem,hd⟩ := real_exp_curve w
  have hcoord : HasDerivAt (fun t => R.coord (p.e.symm (c t))) (R.coords w) 0 := by
    simp_rw [← R.coords_rep,hrep]
    exact (R.coords.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 hd
  refine ⟨c,w,?_,?_,hrep,p.embedding.isInducing.continuousAt_iff.mpr hcoord.continuousAt,?_,?_⟩
  · apply p.e.symm.injective
    apply R.rep_injective
    rw [hrep,he₀,map_one,map_one]
  · intro t u
    apply p.e.symm.injective
    apply R.rep_injective
    rw [map_mul,map_mul,hrep,hrep,hrep,hem]
  · simp only [p.chart,inv_one,one_mul]
    rw [← hv]
    exact (p.P.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 (hcoord.sub_const _)
  · intro i
    exact differentiableAt_pi.mp hcoord.differentiableAt i

end NzLean.NonlinearHarmonicMetrics.Definition520.ReductiveGroup
end
