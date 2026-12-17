import ComplexFiberBundle.Geometry.Energy.DirichletLeastEnergy
import Mathlib.Analysis.Calculus.Deriv.MeanValue

noncomputable section
open Complex LieAlgebra Filter MeasureTheory
open scoped Manifold ContDiff Topology ComplexConjugate
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open NzLean.VariationNonabelianHodgeStructure.HarmonicAdjointSwap
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift.HiggsData
open ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault
open ComplexFiberBundle.Geometry.HodgeVariation.RotatedVerticalRepresentative
open ComplexFiberBundle.Geometry.HodgeVariation.FiberRotationOnHarmonicClasses
open ComplexFiberBundle.Geometry.HodgeVariation.PlanarDolbeault
open ComplexFiberBundle.Geometry.HodgeVariation.CurveStokes
open ComplexFiberBundle.Geometry.HodgeVariation.LinearizedHodge
open ComplexFiberBundle.Geometry.HodgeVariation.ChernFrameTransfer
open ComplexFiberBundle.Geometry.HodgeVariation.ChernFrameTransfer.MovingReduction

namespace ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
variable {X ι : Type*} [TopologicalSpace X] {j : CurveAtlas X ι}
  {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
  {J : AdjointFrames j L} {P : HiggsData J} {D : PrincipalJet J}

namespace Dirichlet
open BeltramiEnergy Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem squeeze_fderiv {f g h : E → ℝ} {a : E →L[ℝ] ℝ}
    (hf : HasFDerivAt f a 0) (hg : HasFDerivAt g a 0) (he : f 0 = g 0)
    (hs : ∀ᶠ x in 𝓝 0, f x ≤ h x ∧ h x ≤ g x) : HasFDerivAt h a 0 := by
  have h0 : h 0 = g 0 := le_antisymm hs.self_of_nhds.2 (he ▸ hs.self_of_nhds.1)
  apply HasFDerivAt.of_isLittleO
  apply Asymptotics.IsLittleO.of_bound
  intro ε hε
  filter_upwards [hf.isLittleO.def hε,hg.isLittleO.def hε,hs] with t h₁ h₂ ht
  simp only [Real.norm_eq_abs,he,h0,abs_le] at h₁ h₂ ⊢
  constructor <;> linarith [ht.1,ht.2]

theorem differentiable_envelope {f g h : E → ℝ} (hf : DifferentiableAt ℝ f 0)
    (hg : DifferentiableAt ℝ g 0) (herr : g 0 = 0)
    (hb : ∀ᶠ x in 𝓝 0, f x - g x ≤ h x ∧ h x ≤ f x) : DifferentiableAt ℝ h 0 := by
  have hm : IsLocalMin g 0 := by
    filter_upwards [hb] with x hx
    change g 0 ≤ g x
    linarith [hx.1,hx.2]
  have hd := hf.hasFDerivAt.sub hg.hasFDerivAt
  rw [hm.fderiv_eq_zero,sub_zero] at hd
  exact (squeeze_fderiv hd hf.hasFDerivAt (by simp [herr]) hb).differentiableAt

theorem integrated_diff (M : Partition j) (f : ι → E × ℂ → ℝ)
    (hf : ∀ i z, z ∈ (j.e i).target → ContDiffAt ℝ 1 (f i) (0,z)) :
    DifferentiableAt ℝ (fun x => M.integral (fun i z => f i (x,z))) 0 := by
  have h (a : X) :
      DifferentiableAt ℝ (fun x => ∫ z in M.support a, M.wt a z * f (M.win a).idx (x,z)) 0 := by
    let u := fun p : E × ℂ => M.wt a p.2 * f (M.win a).idx p
    have hN : IsOpen {p | ContDiffAt ℝ 1 u p} :=
      isOpen_iff_mem_nhds.mpr fun p (hp : ContDiffAt ℝ 1 u p) => hp.eventually (by simp)
    have hin : ({0} : Set E) ×ˢ M.support a ⊆ {p | ContDiffAt ℝ 1 u p} := by
      rintro ⟨t,z⟩ ⟨ht,hz⟩
      change t = 0 at ht
      subst t
      have hw : ContDiffAt ℝ 1 (M.wt a) z := (M.smoothWeight a _ z (M.inside a hz)).of_le (by simp)
      exact (hw.comp (0,z) contDiffAt_snd).mul (hf _ _ (M.inside a hz))
    obtain ⟨U,V,hU,_,hz,hV,hw⟩ :=
      generalized_tube_lemma isCompact_singleton (M.compact a) hN hin
    apply HasFDerivAt.differentiableAt
    exact hasFDerivAt_integral_of_contDiffOn (𝕜 := ℝ)
      (f := fun x z => u (x,z)) (hU.mem_nhds (hz (mem_singleton 0)))
      (M.compact a) (M.compact a).measure_lt_top.ne (Subset.rfl)
      (fun p hp => (show ContDiffAt ℝ 1 u p from hw ⟨hp.1,hV hp.2⟩).contDiffWithinAt)
  unfold Partition.integral
  classical
  induction M.patches using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact differentiableAt_const _
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a).add ih

end Dirichlet

end ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation
end
