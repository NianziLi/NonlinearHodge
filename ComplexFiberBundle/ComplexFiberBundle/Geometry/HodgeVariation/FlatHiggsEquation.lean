import ComplexFiberBundle.Geometry.HarmonicMetrics.HarmonicSimpsonCalculation
import ComplexFiberBundle.Geometry.HarmonicMetrics.SmoothUnitarySections
import ComplexFiberBundle.Geometry.HarmonicMetrics.ReductionAtlasOverlap
noncomputable section
open Filter NonlinearHodge.PaperGeometry
open NzLean.Algebra.RealFormDifferentialExtension
open NzLean.ComplexGeometry.AssociatedBundle NzLean.DifferentialGeometry.Lemma232
open NzLean.NonlinearHarmonicMetrics.Lemma54
open NzLean.Arithmetic.AssociatedTau
open scoped Topology Manifold ContDiff Matrix Matrix.Norms.Frobenius

namespace ComplexFiberBundle.Geometry.HarmonicMetrics

universe u
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {n : ℕ}
local instance flatAlphaTopology : TopologicalSpace (HMat n) :=
  (inferInstance : NormedAddCommGroup (HMat n)).toUniformSpace.toTopologicalSpace
local instance flatAlphaModule : Module ℝ (HMat n) :=
  (inferInstance : NormedSpace ℝ (HMat n)).toModule
local instance flatAlphaCModule : Module ℂ (HMat n) :=
  (inferInstance : NormedSpace ℂ (HMat n)).toModule
local instance flatAlphaCharts : ChartedSpace (HMat n) (HMat n) := chartedSpaceSelf _


open NzLean.NonlinearHarmonicMetrics.ConnectedActionPreservesKahlerClass (IsKahler)
open ComplexFiberBundle.Analysis.HarmonicMaps
open ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parabolic
open NzLean.NonlinearHarmonicMetrics.Definition515
open NzLean.NonlinearHarmonicMetrics.CentralCompactImaginaryReturn
open Siu
variable (G : ComplexManifold.{u}) [Group G.carrier] [LieGroup 𝓘(ℂ,G.model) ∞ G.carrier]
    [NormedSpace ℝ G.model] [IsScalarTower ℝ ℂ G.model] [FiniteDimensional ℂ G.model]
    (K : Subgroup G.carrier) (X : Submodule ℝ G.model) [ChartedSpace X K] [LieGroup 𝓘(ℝ,X) ∞ K]
    (hsplit : Function.Bijective (fun z : X × X =>
      differential X G.model K.subtype z.1 + Complex.I • differential X G.model K.subtype z.2))
    (S : ComplexManifold.{u}) [NormedSpace ℝ S.model] [IsScalarTower ℝ ℂ S.model]
    (a : S.model → G.carrier) (x : S.model)
local notation "Γ" => flatB G K X hsplit a x
local notation "Φ" => flatT G K X hsplit a x
variable [IsTopologicalGroup G.carrier] [ConnectedSpace G.carrier] [CompactSpace S.carrier]
    {D : Type u} [TopologicalSpace D] {π : D → S.carrier}
    {Δ : Type*} [SMul Δ D] [ContinuousConstSMul Δ D]


/-- Principal Higgs equations in a horizontal frame, together with
smoothness of the Lie-algebra form before splitting by type. -/
theorem flatHiggsEquation
    (hG : IsComplexReductive G.model G.carrier) (hK : IsCompact (K : Set G.carrier))
    (hi : ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,G.model) ∞ K.subtype)
    (hc : IsCoveringMap π) (hs : Function.Surjective π)
    (hπ : ∀ (γ : Δ) d, π (γ • d) = π d)
    (htrans : ∀ a b : D, π b = π a → ∃! γ : Δ, γ • a = b)
    (M : Δ → G.carrier)
    {om : S.carrier → Bil S.model} (hom : IsKahler om)
    {f : D → G.carrier ⧸ K} (hf : harmonicOnQuotient S G π om K f)
    (hfv : ∀ (γ : Δ) d, f (γ • d) = M γ • f d)
    {p : S.carrier} (hx : x ∈ (chartAt S.model p).target)
    {τ : S.model → D} (ht : LiftGerm π p x τ)
    (ha : ∀ᶠ z in 𝓝 x, ContMDiffAt 𝓘(ℝ,S.model) 𝓘(ℝ,G.model) ∞ a z)
    (he : ∀ᶠ y in 𝓝 x, (QuotientGroup.mk (a y) : G.carrier ⧸ K) = f (τ y)) :
    ContDiffAt ℝ ∞ (localAlpha G K X hsplit a) x ∧
    (simpsonB G K X hsplit a x = Γ ∧ simpsonT G K X hsplit a x = Φ) ∧
    (∀ u v, principal02 S G Γ u v = 0) ∧
    (∀ u v, principal11 S G Γ Φ u v = 0) ∧
    (∀ u v, algebraBracket (unitProduct G) (Φ u 0) (Φ v 0) = 0) ∧
    (∀ u v, principalValue S G Γ Φ u v = 0) := by
  let _ : IsManifold 𝓘(ℝ,S.model) ∞ S.carrier := Submersion.underlyingRealManifold
  let _ : FiniteDimensional ℝ S.model := FiniteDimensional.trans ℝ ℂ S.model
  let _ : FiniteDimensional ℝ G.model := FiniteDimensional.trans ℝ ℂ G.model
  obtain ⟨r,A,U,hA,haK,hU,hUinj⟩ := unitaryDifferential G hG K hK
  let H := gram K A ∘ f ∘ τ
  let R := gramInv K A ∘ f ∘ τ
  let B := reductionForm H R
  let J := (Complex.I • ContinuousLinearMap.id ℂ S.model).restrictScalars ℝ
  have hv := (quotient_gram_siu S G K X hsplit hi A haK hA U hU hc hs hπ htrans
    M hom hf hfv).1 p x hx τ ht
  have hsmooth := harmonic_gram S G hc (LiftedSource.base_smooth (S := S) hom)
    (fun _ _ _ => rfl) K A haK hA U hU X hi hsplit hf hx ht
  have hH : ContDiffAt ℝ ∞ H x := hsmooth.1
  have hR : ContDiffAt ℝ ∞ R x := hsmooth.2.1
  have hinv : ∀ᶠ y in 𝓝 x, H y * R y = 1 :=
    Eventually.of_forall fun y => gram_mul_inv K A _
  have hα : ∀ᶠ z in 𝓝 x, ∀ v,
      (-2 : ℂ) • U (localAlpha G K X hsplit a z v) = B z v := by
    filter_upwards [ha,he.eventually_nhds] with z hz hez v
    exact (gram_in_frame S G K X hsplit hi A haK hA U hU hz hez v).symm
  obtain ⟨_,_,h02,h11,h20,h⟩ := flat_pseudo_zero G K X hsplit S a x U hUinj
    (representation_bracket G A U hA hU) J (fun _ => rfl) B
    (reductionForm_differentiableAt hH hR) hα
    (reductionForm_mc hH hR hinv) (fun u v => (hv u v).1) (fun u v => (hv u v).2)
  refine ⟨?_,localSimpsonIdentification G K X hsplit a x,h02,h11,h20,h⟩
  obtain ⟨L,hL⟩ := LinearMap.exists_leftInverse_of_injective U.toLinearMap
    (LinearMap.ker_eq_bot.mpr hUinj)
  let T := (((-2 : ℂ)⁻¹) • L.toContinuousLinearMap).restrictScalars ℝ
  have hsmooth : ContDiffAt ℝ ∞ (fun z => T.comp (B z)) x :=
    contDiffAt_const.clm_comp (reductionForm_smooth hH hR)
  apply hsmooth.congr_of_eventuallyEq
  filter_upwards [hα] with z hz
  ext1 v
  change localAlpha G K X hsplit a z v = ((-2 : ℂ)⁻¹) • L (B z v)
  rw [← hz v,map_smul,inv_smul_smul₀ (by norm_num : (-2:ℂ) ≠ 0)]
  exact (DFunLike.congr_fun hL _).symm

end ComplexFiberBundle.Geometry.HarmonicMetrics
end
