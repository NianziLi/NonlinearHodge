import NonlinearBKNMorphism.Geometry.HarmonicMetrics.LocalAlphaSmooth

noncomputable section
open Set Filter
open NonlinearHodge.PaperGeometry
open NzLean.Algebra.RealFormDifferentialExtension NzLean.NonlinearHarmonicMetrics.Lemma54
open NzLean.NonlinearHarmonicMetrics.CentralCompactImaginaryReturn
open NzLean.NonlinearHarmonicMetrics.ConnectedActionPreservesKahlerClass (HolomorphicAction)
open NzLean.ComplexGeometry.AssociatedBundle NzLean.DifferentialGeometry.Lemma232
open scoped Matrix Matrix.Norms.Frobenius Topology ContDiff Manifold
namespace ComplexFiberBundle.Geometry.HarmonicMetrics
open Siu
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
universe u

open NonlinearHodge.PaperGeometry.MultiComplexRegularity
variable (G : ComplexManifold.{u}) [Group G.carrier] 
    [NormedSpace ℝ G.model] [IsScalarTower ℝ ℂ G.model] [FiniteDimensional ℂ G.model]
    (K : Subgroup G.carrier) (X : Submodule ℝ G.model) [ChartedSpace X K] 
    (hsplit : Function.Bijective (fun z : X × X =>
      differential X G.model K.subtype z.1 + Complex.I • differential X G.model K.subtype z.2))
    (S : ComplexManifold.{u}) [NormedSpace ℝ S.model]
    (Y : ComplexManifold.{u}) [NormedSpace ℝ Y.model] [IsScalarTower ℝ ℂ Y.model]
    [FiniteDimensional ℂ Y.model] [MulAction G.carrier Y.carrier]
    (a : S.model → G.carrier) (x : S.model)


/-- Joint complex analyticity of the infinitesimal action in the Lie
algebra input and the varying fiber coordinate. -/
theorem tau_smooth_at (hol : HolomorphicAction G.model Y.model G.carrier Y.carrier)
    (y : Y.carrier) (v : G.model) :
    ContDiffAt ℂ ∞ (fun z : G.model × Y.model => tau (actionAt G Y y) z.2 z.1) (v,0) := by
  let m := actionAt G Y y
  have hd := AssociatedHiggs.localAction_eventually_differentiable G Y
    (mdifferentiable_action G Y hol) y
  obtain ⟨O,hO,ho,hm⟩ := mem_nhds_iff.mp hd
  let _ : CompleteSpace Y.model := FiniteDimensional.completeSpace ℂ Y.model
  have ha : AnalyticOnNhd ℂ m O :=
    differentiableOn_analyticOnNhd ho (fun q hq => (hO hq).differentiableWithinAt)
  have hs : ContDiffAt ℂ ∞ m (0,0) := (ha _ hm).contDiffAt
  have hF : ContDiffAt ℂ ∞ (fderiv ℂ m) (0,0) := hs.fderiv_right (by simp)
  have h₁ : ContDiffAt ℂ ∞ (fun z : G.model × Y.model => ((0:G.model),z.2)) (v,0) :=
    contDiffAt_const.prodMk contDiffAt_snd
  have h₂ : ContDiffAt ℂ ∞ (fun z : G.model × Y.model => (z.1,(0:Y.model))) (v,0) :=
    contDiffAt_fst.prodMk contDiffAt_const
  exact ((hF.comp (v,0) h₁).clm_apply h₂).neg

theorem inducedFamily_regular
    (hol : HolomorphicAction G.model Y.model G.carrier Y.carrier)
    (y : Y.carrier) (A : S.model → S.model → G.model) (u : S.model)
    (hd : ContDiffAt ℝ ∞ (A u) 0) :
    ContDiffAt ℝ ∞ (Function.uncurry (inducedFamily S G Y y A u)) (0,0) ∧
    ∀ w, DifferentiableAt ℂ (inducedFamily S G Y y A u w) 0 := by
  constructor
  · have hg : ContDiffAt ℝ ∞ (fun q : S.model × Y.model => (A u q.1,q.2)) (0,0) :=
      (hd.comp (0,0) contDiffAt_fst).prodMk contDiffAt_snd
    exact ((tau_smooth_at G Y hol y (A u 0)).restrict_scalars ℝ).comp
      (f := fun q : S.model × Y.model => (A u q.1,q.2)) (0,0) hg
  · intro w
    have hg : DifferentiableAt ℂ (fun z : Y.model => (A u w,z)) 0 :=
      (differentiableAt_const _).prodMk differentiableAt_id
    exact ((tau_smooth_at G Y hol y (A u w)).differentiableAt (by simp)).comp 0 hg

theorem smooth_simpson_coefficients
    (hol : HolomorphicAction G.model Y.model G.carrier Y.carrier)
    (hα : ContDiffAt ℝ ∞ (localAlpha G K X hsplit a) x)
    (y : Y.carrier) (u : S.model) :
    let Γ := inducedFamily S G Y y (simpsonB G K X hsplit a x) u
    let Φ := inducedFamily S G Y y (simpsonT G K X hsplit a x) u
    ContDiffAt ℝ ∞ (Function.uncurry Γ) (0,0) ∧
    ContDiffAt ℝ ∞ (Function.uncurry Φ) (0,0) ∧
    (∀ w, DifferentiableAt ℂ (Γ w) 0) ∧
    (∀ w, DifferentiableAt ℂ (Φ w) 0) := by
  let L := localAlpha G K X hsplit a
  have ha : ContDiffAt ℝ ∞ L (x+0) := by rw [add_zero]; exact hα
  have hf : ContDiffAt ℝ ∞ (fun z : S.model => x+z) 0 := contDiffAt_const.add contDiffAt_id
  have he (v : S.model) : ContDiffAt ℝ ∞ (fun z => L (x+z) v) 0 :=
    (ha.comp 0 hf).clm_apply contDiffAt_const
  have hI : ContDiffAt ℝ ∞ (fun _ : S.model => Complex.I) 0 := contDiffAt_const
  have hhalf : ContDiffAt ℝ ∞ (fun _ : S.model => (2:ℂ)⁻¹) 0 := contDiffAt_const
  have hu : ContDiffAt ℝ ∞ (fun z => Complex.I • L (x+z) (Complex.I • u)) 0 :=
    hI.smul (he _)
  obtain ⟨hb,ht⟩ := localSimpsonIdentification G K X hsplit a x
  have hB : ContDiffAt ℝ ∞ (simpsonB G K X hsplit a x u) 0 := by
    rw [hb]
    exact (hhalf.smul ((he u).add hu)).neg
  have hT : ContDiffAt ℝ ∞ (simpsonT G K X hsplit a x u) 0 := by
    rw [ht]
    exact hhalf.smul ((he u).sub hu)
  obtain ⟨h₁,h₂⟩ := inducedFamily_regular G S Y hol y _ u hB
  obtain ⟨h₃,h₄⟩ := inducedFamily_regular G S Y hol y _ u hT
  exact ⟨h₁,h₃,h₂,h₄⟩

end ComplexFiberBundle.Geometry.HarmonicMetrics
end
