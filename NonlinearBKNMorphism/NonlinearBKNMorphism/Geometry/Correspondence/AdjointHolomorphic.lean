import NonlinearBKNMorphism.Geometry.Correspondence.AdjointGauge
import NonlinearBKNMorphism.Geometry.Correspondence.RightLog

/-!
# Covariantly holomorphic coefficients in an adjoint frame

The right logarithmic derivative of the frame cancels the bracket
term of the covariant Dolbeault equation.
-/

noncomputable section

open Filter
open scoped Manifold Topology ContDiff
open NonlinearHodge.PaperGeometry
open NzLean.DifferentialGeometry.Lemma232
open NzLean.NonlinearHarmonicMetrics.Lemma54
open ComplexFiberBundle.Geometry.HarmonicMetrics

namespace NonlinearBKNMorphism.Dolbeault

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2400000

universe u

variable (G : ComplexManifold.{u}) [Group G.carrier] [LieGroup 𝓘(ℂ,G.model) ∞ G.carrier]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [IsScalarTower ℝ ℂ E] [NormedSpace ℝ G.model] [IsScalarTower ℝ ℂ G.model]
    {g : E → G.carrier} {T : E → G.model} {x : E}

/-- The gauge change formula with right logarithmic derivative. -/
theorem barD_adjointD_inv (hg : ContinuousAt g x)
    (hr : DifferentiableAt ℝ (fun y => chartAt G.model 1 (g y * (g x)⁻¹)) x)
    (hT : DifferentiableAt ℝ T x) :
    DifferentiableAt ℝ (fun y => adjointD G (g y)⁻¹ (T y)) x ∧
      ∀ v, barD (fun y => adjointD G (g y)⁻¹ (T y)) x v =
        adjointD G (g x)⁻¹ (barD T x v - algebraBracket (unitProduct G)
          (barD (fun y => chartAt G.model 1 (g y * (g x)⁻¹)) x v) (T x)) := by
  let _ : IsTopologicalGroup G.carrier := topologicalGroup_of_lieGroup 𝓘(ℂ,G.model) ∞
  let s := fun y => centered G 1 (g y * (g x)⁻¹)
  let B := fun z => adjointD G (fromCenter G 1 z)⁻¹
  let A := adjointD G (g x)⁻¹
  let F := fun y => (B ∘ s) y (T y)
  have hs : DifferentiableAt ℝ s x := hr.sub_const _
  have hs0 : s x = 0 := by simp only [s,mul_inv_cancel,centered_self]
  have hB : DifferentiableAt ℂ B (s x) := hs0.symm ▸ adjointD_inv_diff G
  have hBs : DifferentiableAt ℝ (B ∘ s) x := (hB.restrictScalars ℝ).comp x hs
  have hF : DifferentiableAt ℝ F x := by
    have hm : IsBoundedBilinearMap ℂ
        (fun p : (G.model →L[ℂ] G.model) × G.model => p.1 p.2) :=
      isBoundedBilinearMap_apply
    exact ((hm.hasFDerivAt ((B ∘ s) x,T x)).differentiableAt.restrictScalars ℝ).comp x
      (hBs.prodMk hT)
  have hl : Tendsto (fun y => g y * (g x)⁻¹) (𝓝 x) (𝓝 (1 : G.carrier)) := by
    simpa only [mul_inv_cancel] using hg.tendsto.mul
      (tendsto_const_nhds (x := (g x)⁻¹))
  have eq : (fun y => adjointD G (g y)⁻¹ (T y)) =ᶠ[𝓝 x] A ∘ F := by
    filter_upwards [near_source G 1 hl] with y hy
    dsimp only [A,F,B,s,Function.comp_apply]
    rw [fromCenter_centered G 1 _ hy,← ContinuousLinearMap.comp_apply,← adjointD_mul,
      mul_inv_rev,inv_inv,inv_mul_cancel_left]
  refine ⟨((A.restrictScalars ℝ).differentiableAt.comp x hF).congr_of_eventuallyEq eq,?_⟩
  intro v
  have hv : barD s x v = barD (fun y => chartAt G.model 1 (g y * (g x)⁻¹)) x v := by
    change barD (fun y => chartAt G.model 1 (g y * (g x)⁻¹) - chartAt G.model (1 : G.carrier) 1)
      x v = _
    rw [barD_sub hr (differentiableAt_const (chartAt G.model (1 : G.carrier) 1)),barD_const,sub_zero]
  rw [barD_congr eq,barD_holomorphic_comp A.differentiableAt hF,A.fderiv]
  dsimp only [F]
  rw [barD_apply hBs hT,barD_holomorphic_comp hB hs,hv,Function.comp_apply,hs0]
  dsimp only [B]
  rw [fderiv_adjointD_inv,fromCenter_zero,inv_one,adjointD_one,ContinuousLinearMap.id_apply,
    add_comm,sub_eq_add_neg]

/-- The right logarithmic derivative need only exist at the given point. -/
theorem differentiableAt_adjointD_inv (hg : ContinuousAt g x)
    (hr : DifferentiableAt ℝ (fun y => chartAt G.model 1 (g y * (g x)⁻¹)) x)
    (hT : DifferentiableAt ℝ T x)
    (h : ∀ v, barD T x v = algebraBracket (unitProduct G)
      (barD (fun y => chartAt G.model 1 (g y * (g x)⁻¹)) x v) (T x)) :
    DifferentiableAt ℂ (fun y => adjointD G (g y)⁻¹ (T y)) x := by
  obtain ⟨hd,hb⟩ := barD_adjointD_inv G hg hr hT
  apply differentiableAt_of_barD_eq_zero hd
  intro v
  rw [hb,h,sub_self,map_zero]

/-- A smooth frame solving the right logarithmic equation sends a
covariantly holomorphic coefficient to a holomorphic coefficient. -/
theorem differentiableAt_localAd_inv [LieGroup 𝓘(ℝ,G.model) ∞ G.carrier]
    (hg : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,G.model) ∞ g x)
    (hT : DifferentiableAt ℝ T x)
    (h : ∀ v, barD T x v = algebraBracket (unitProduct G)
      (barD (fun y => chartAt G.model 1 (g y * (g x)⁻¹)) x v) (T x)) :
    DifferentiableAt ℂ (fun y => localAd G (g y)⁻¹ (T y)) x := by
  simp only [localAd_eq_adjointD]
  exact differentiableAt_adjointD_inv G hg.continuousAt
    ((right_log_smooth hg).differentiableAt (by simp)) hT h

end NonlinearBKNMorphism.Dolbeault

