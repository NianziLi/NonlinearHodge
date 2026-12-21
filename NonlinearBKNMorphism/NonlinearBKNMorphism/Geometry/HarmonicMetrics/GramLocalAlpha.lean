import NonlinearBKNMorphism.Geometry.HarmonicMetrics.GramDifferential
import NonlinearBKNMorphism.Geometry.HarmonicMetrics.LocalReductionCoefficients

/-! # Gram logarithmic derivative of a smooth local reduction -/

noncomputable section

open Filter Matrix ChartedSpace IsManifold
open scoped Topology Manifold ContDiff Matrix.Norms.Frobenius
open NonlinearHodge.PaperGeometry
open NzLean.Algebra.RealFormDifferentialExtension

namespace ComplexFiberBundle.Geometry.HarmonicMetrics

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

universe u

variable {n : ℕ}
local instance alphaGramTopology : TopologicalSpace (HMat n) :=
  (inferInstance : NormedAddCommGroup (HMat n)).toUniformSpace.toTopologicalSpace
local instance alphaGramModule : Module ℝ (HMat n) :=
  (inferInstance : NormedSpace ℝ (HMat n)).toModule
local instance alphaGramCModule : Module ℂ (HMat n) :=
  (inferInstance : NormedSpace ℂ (HMat n)).toModule
local instance alphaGramCharts : ChartedSpace (HMat n) (HMat n) := chartedSpaceSelf _

variable (G : ComplexManifold.{u}) [Group G.carrier]
    [LieGroup 𝓘(ℂ,G.model) ∞ G.carrier]

/-- The differential at the identity intertwines conjugation by any
group element with conjugation in the matrix representation. -/
theorem representation_localAd (ρ : G.carrier →* HMat n)
    (σ : G.model →L[ℂ] HMat n)
    (hσ : HasMFDerivAt 𝓘(ℂ,G.model) 𝓘(ℂ,HMat n) (fun g => ρ g) (1 : G.carrier) σ)
    (g : G.carrier) (w : G.model) :
    σ (localAd G g w) = ρ g * σ w * ρ g⁻¹ := by
  let c := chartAt G.model (1 : G.carrier)
  let b := c 1
  let a : G.model → G.carrier := fun z => g * c.symm z * g⁻¹
  have hb : b ∈ c.target := c.map_source (mem_chart_source _ _)
  have ha : a b = 1 := by
    unfold a
    rw [show c.symm b = 1 from c.left_inv (mem_chart_source _ _), mul_one, mul_inv_cancel]
  have hc : ContMDiffOn 𝓘(ℂ,G.model) 𝓘(ℂ,G.model) ∞ c.symm c.target :=
    contMDiffOn_chart_symm
  have hs : ContMDiffAt 𝓘(ℂ,G.model) 𝓘(ℂ,G.model) ∞ a b :=
    (contMDiffAt_const.mul (hc.contMDiffAt (c.open_target.mem_nhds hb))).mul contMDiffAt_const
  have hd : ContMDiffOn 𝓘(ℂ,G.model) 𝓘(ℂ,G.model) ∞ c c.source := contMDiffOn_chart
  have hm : a b ∈ c.source := by rw [ha]; exact mem_chart_source _ _
  have hd' : HasFDerivAt (fun z => c (a z)) (localAd G g) b :=
    (((hd.contMDiffAt (c.open_source.mem_nhds hm)).comp b hs).contDiffAt.differentiableAt
      (by simp)).hasFDerivAt
  have hF : HasFDerivAt (fun z => ρ (c.symm z)) σ b :=
    hσ.2.hasFDerivAt (by
      refine Filter.mem_of_superset Filter.univ_mem ?_
      intro z _
      exact ⟨z,rfl⟩)
  have hF' : HasFDerivAt (fun z => ρ (c.symm z)) σ (c (a b)) := by
    rw [ha]
    exact hF
  have hL := hF'.comp b hd'
  have hR := (hF.const_mul (ρ g)).mul_const' (ρ g⁻¹)
  have he : (fun z => ρ (c.symm (c (a z)))) =ᶠ[𝓝 b]
      (fun z => ρ g * ρ (c.symm z) * ρ g⁻¹) := by
    filter_upwards [hs.continuousAt (c.open_source.mem_nhds hm)] with z hz
    rw [c.left_inv hz]
    simp only [a, map_mul]
  exact congrArg (fun f : G.model →L[ℂ] HMat n => f w) (hL.unique (hR.congr_of_eventuallyEq he))

variable [NormedSpace ℝ G.model] [IsScalarTower ℝ ℂ G.model]
    [FiniteDimensional ℂ G.model]
    (K : Subgroup G.carrier) (X : Submodule ℝ G.model)
    [ChartedSpace X K] [LieGroup 𝓘(ℝ,X) ∞ K]
    (hsplit : Function.Bijective (fun z : X × X =>
      differential X G.model K.subtype z.1 + Complex.I • differential X G.model K.subtype z.2))
    (hi : ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,G.model) ∞ K.subtype)
    (ρ : G.carrier →* HMat n) (hu : ∀ k ∈ K, (ρ k)ᴴ = ρ (k⁻¹))
    (hρ : ContMDiff 𝓘(ℂ,G.model) 𝓘(ℂ,HMat n) ∞ (fun g => ρ g))
    (σ : G.model →L[ℂ] HMat n)
    (hσ : HasMFDerivAt 𝓘(ℂ,G.model) 𝓘(ℂ,HMat n) (fun g => ρ g) (1 : G.carrier) σ)
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

include hσ in
omit [FiniteDimensional ℂ G.model] in
private theorem rep_frame {a : E → G.carrier} {x : E}
    (ha : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,G.model) ∞ a x) (v : E) :
    fderiv ℝ (fun z => ρ (a z)) x v = ρ (a x) * σ (localA G a x v) := by
  let b : E → G.carrier := fun z => (a x)⁻¹ * a z
  have hb : b x = 1 := inv_mul_cancel _
  have hL : ContMDiffAt 𝓘(ℂ,G.model) 𝓘(ℂ,G.model) ∞
      (fun g => (a x)⁻¹ * g) (a x) := contMDiffAt_const.mul contMDiffAt_id
  have hL' : ContMDiffAt 𝓘(ℝ,G.model) 𝓘(ℝ,G.model) ∞
      (fun g => (a x)⁻¹ * g) (a x) := by
    have h := contMDiffAt_iff.mp hL
    exact contMDiffAt_iff.mpr ⟨h.1,h.2.restrict_scalars ℝ⟩
  have hs : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,G.model) ∞ b x := hL'.comp x ha
  have h := (repAtOne ρ G.model σ hσ hs hb).const_mul (ρ (a x))
  have he : (fun z => ρ (a z)) =ᶠ[𝓝 x] (fun z => ρ (a x) * ρ (b z)) := by
    filter_upwards with z
    rw [← map_mul, show a x * b z = a z from mul_inv_cancel_left _ _]
  exact congrArg (fun f : E →L[ℝ] HMat n => f v) (h.congr_of_eventuallyEq he).fderiv

include hσ hu hi in
omit [LieGroup 𝓘(ℂ,G.model) ∞ G.carrier] in
private theorem rep_symm_part (a : E → G.carrier) (x v : E) :
    (σ (localA G a x v))ᴴ + σ (localA G a x v) =
      σ (localPsi G K X hsplit a x v) + σ (localPsi G K X hsplit a x v) := by
  have he : localA G a x v = localAK G K X hsplit a x v + localPsi G K X hsplit a x v :=
    congrArg (fun f : E →L[ℝ] G.model => f v) (localA_split G K X hsplit a x).symm
  rw [he, map_add, conjTranspose_add, localAK_apply, localPsi_apply,
    rep_skew K ρ hu G.model σ hσ X hi, rep_selfAdjoint K ρ hu G.model σ hσ X hi]
  abel

include hi hu hρ hσ in
/-- The matrix logarithmic derivative obtained from the Gram representative
is minus twice the image of the self-adjoint part in the flat frame. -/
theorem gram_localAlpha {a : E → G.carrier} {x : E}
    (ha : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,G.model) ∞ a x) (v : E) :
    (-2 : ℂ) • σ (localAlpha G K X hsplit a x v) =
      reductionForm (fun z => gram K ρ (QuotientGroup.mk (a z)))
        (fun z => gramInv K ρ (QuotientGroup.mk (a z))) x v := by
  let F := fun z => ρ (a z)
  let H := fun z => gram K ρ (QuotientGroup.mk (a z))
  have hF : DifferentiableAt ℝ F x :=
    (((repRealSmooth ρ G.model hρ _).comp x ha).contDiffAt).differentiableAt (by simp)
  have hH : DifferentiableAt ℝ H x := by
    have hd : ContDiffAt ℝ ∞ (fun z => ρ (a z)⁻¹) x :=
      ((repRealInvSmooth ρ G.model hρ _).comp x ha).contDiffAt
    have he : H = fun z => (ρ (a z)⁻¹)ᴴ * ρ (a z)⁻¹ :=
      funext fun z => gram_mk K ρ hu (a z)
    rw [he]
    exact ((starDiff hd).mul hd).differentiableAt (by simp)
  have hP : (F x)ᴴ * H x = ρ (a x)⁻¹ := by
    unfold F H
    rw [gram_mk K ρ hu, ← mul_assoc, ← conjTranspose_mul, ← map_mul,
      inv_mul_cancel, map_one, conjTranspose_one, one_mul]
  have he : ∀ᶠ z in 𝓝 x, F z * (F z)ᴴ * H z = 1 := by
    filter_upwards with z
    unfold F H
    rw [← gramInv_mk K ρ hu, gramInv_mul]
  have d : fderiv ℝ F x v = F x * σ (localA G a x v) :=
    rep_frame G ρ σ hσ ha v
  have hv := gramVariation hF hH he hP d
  rw [rep_symm_part G K X hsplit hi ρ hu σ hσ a x v] at hv
  rw [localAlpha_apply, representation_localAd G ρ σ hσ, reductionForm_apply, gramInv_mk K ρ hu]
  change (-2 : ℂ) • (F x * σ (localPsi G K X hsplit a x v) * ρ (a x)⁻¹) =
    F x * (F x)ᴴ * fderiv ℝ H x v
  rw [hv, mul_add, add_mul, neg_smul, two_smul ℂ]

end ComplexFiberBundle.Geometry.HarmonicMetrics
end
