import NonlinearBKNMorphism.Geometry.HarmonicMetrics.NonlinearHiggsCorrespondence
import NonlinearBKNMorphism.Geometry.ComplexBundles.SmoothColumns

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
variable {n : ℕ}
local instance smoothAlphaTopology : TopologicalSpace (HMat n) :=
  (inferInstance : NormedAddCommGroup (HMat n)).toUniformSpace.toTopologicalSpace
local instance smoothAlphaModule : Module ℝ (HMat n) :=
  (inferInstance : NormedSpace ℝ (HMat n)).toModule
local instance smoothAlphaCModule : Module ℂ (HMat n) :=
  (inferInstance : NormedSpace ℂ (HMat n)).toModule
local instance smoothAlphaCharts : ChartedSpace (HMat n) (HMat n) := chartedSpaceSelf _

variable (G : ComplexManifold.{u}) [Group G.carrier] [LieGroup 𝓘(ℂ,G.model) ∞ G.carrier]
    [NormedSpace ℝ G.model] [IsScalarTower ℝ ℂ G.model] [FiniteDimensional ℂ G.model]
    (K : Subgroup G.carrier) (X : Submodule ℝ G.model) [ChartedSpace X K] [LieGroup 𝓘(ℝ,X) ∞ K]
    (hsplit : Function.Bijective (fun z : X × X =>
      differential X G.model K.subtype z.1 + Complex.I • differential X G.model K.subtype z.2))
    (S : ComplexManifold.{u}) [NormedSpace ℝ S.model] [IsScalarTower ℝ ℂ S.model]
    (Y : ComplexManifold.{u}) [NormedSpace ℝ Y.model] [IsScalarTower ℝ ℂ Y.model]
    [FiniteDimensional ℂ Y.model] [MulAction G.carrier Y.carrier]
    (a : S.model → G.carrier) (x : S.model)

/-- The self-adjoint part of the flat connection is smooth as a family
of real linear maps. A left inverse to the faithful differential recovers
each column from the smooth logarithmic derivative of the Gram matrix. -/
theorem localAlpha_smooth [IsTopologicalGroup G.carrier] [ConnectedSpace G.carrier]
    (hG : IsComplexReductive G.model G.carrier) (hK : IsCompact (K : Set G.carrier))
    (hi : ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,G.model) ∞ K.subtype)
    (ha : ∀ᶠ z in 𝓝 x, ContMDiffAt 𝓘(ℝ,S.model) 𝓘(ℝ,G.model) ∞ a z) :
    ContDiffAt ℝ ∞ (localAlpha G K X hsplit a) x := by
  let _ : FiniteDimensional ℝ S.model := FiniteDimensional.trans ℝ ℂ S.model
  obtain ⟨r,A,U,hA,haK,hU,hUinj⟩ := unitaryDifferential G hG K hK
  obtain ⟨L,hL⟩ := LinearMap.exists_leftInverse_of_injective U.toLinearMap
    (LinearMap.ker_eq_bot.mpr hUinj)
  let H := fun z => gram K A (QuotientGroup.mk (a z))
  let R := fun z => gramInv K A (QuotientGroup.mk (a z))
  have hH : ContDiffAt ℝ ∞ H x := by
    have hu : ContDiffAt ℝ ∞ (fun z => A (a z)⁻¹) x :=
      ((repRealInvSmooth A G.model hA _).comp x ha.self_of_nhds).contDiffAt
    rw [show H = fun z => (A (a z)⁻¹)ᴴ * A (a z)⁻¹ from funext fun z => gram_mk K A haK (a z)]
    exact (starDiff hu).mul hu
  have hR : ContDiffAt ℝ ∞ R x := by
    have hu : ContDiffAt ℝ ∞ (fun z => A (a z)) x :=
      ((repRealSmooth A G.model hA _).comp x ha.self_of_nhds).contDiffAt
    rw [show R = fun z => A (a z) * (A (a z))ᴴ from funext fun z => gramInv_mk K A haK (a z)]
    exact hu.mul (starDiff hu)
  apply contDiffAt_clm_of_apply
  intro v
  have hd : ContDiffAt ℝ ∞ (fun z => reductionForm H R z v) x :=
    (reductionForm_smooth hH hR).clm_apply contDiffAt_const
  let Q := L.toContinuousLinearMap.restrictScalars ℝ
  have hconst : ContDiffAt ℝ ∞ (fun _ : S.model => (-2 : ℂ)⁻¹) x := contDiffAt_const
  have hs : ContDiffAt ℝ ∞ (fun z => Q ((-2 : ℂ)⁻¹ • reductionForm H R z v)) x :=
    Q.contDiff.contDiffAt.comp x (hconst.smul hd)
  apply hs.congr_of_eventuallyEq
  filter_upwards [ha] with z hz
  have he := gram_localAlpha G K X hsplit hi A haK hA U hU hz v
  change (-2 : ℂ) • U (localAlpha G K X hsplit a z v) = reductionForm H R z v at he
  rw [← he,inv_smul_smul₀ (by norm_num : (-2 : ℂ) ≠ 0)]
  exact (DFunLike.congr_fun hL _).symm

end ComplexFiberBundle.Geometry.HarmonicMetrics
end
