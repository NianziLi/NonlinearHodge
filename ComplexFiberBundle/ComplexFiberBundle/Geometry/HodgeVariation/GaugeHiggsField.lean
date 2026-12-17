import ComplexFiberBundle.Geometry.HodgeVariation.FlatHiggsField

noncomputable section
open Filter NonlinearHodge.PaperGeometry
open NzLean.Algebra.RealFormDifferentialExtension
open scoped Topology Manifold ContDiff Matrix Matrix.Norms.Frobenius

namespace ComplexFiberBundle.Geometry.HarmonicMetrics

universe u
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {n : ℕ}
local instance gaugeAlphaTopology : TopologicalSpace (HMat n) :=
  (inferInstance : NormedAddCommGroup (HMat n)).toUniformSpace.toTopologicalSpace
local instance gaugeAlphaModule : Module ℝ (HMat n) :=
  (inferInstance : NormedSpace ℝ (HMat n)).toModule
local instance gaugeAlphaCModule : Module ℂ (HMat n) :=
  (inferInstance : NormedSpace ℂ (HMat n)).toModule
local instance gaugeAlphaCharts : ChartedSpace (HMat n) (HMat n) := chartedSpaceSelf _


open NzLean.NonlinearHarmonicMetrics.ConnectedActionPreservesKahlerClass (IsKahler)
open ComplexFiberBundle.Analysis.HarmonicMaps
open ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parabolic
open NzLean.NonlinearHarmonicMetrics.Definition515
open NzLean.NonlinearHarmonicMetrics.CentralCompactImaginaryReturn
open Siu

open Horizontal

/-- Naturality in the actual constant change of flat frame. The second
harmonic map can be chosen independently of the first. -/
theorem gaugeHiggsField
    (S G : ComplexManifold.{u}) [NormedSpace ℝ S.model] [IsScalarTower ℝ ℂ S.model]
    [NormedSpace ℝ G.model] [IsScalarTower ℝ ℂ G.model]
    [Group G.carrier] [LieGroup 𝓘(ℂ,G.model) ∞ G.carrier] [IsTopologicalGroup G.carrier]
    [ConnectedSpace G.carrier] [CompactSpace S.carrier]
    {D : Type u} [TopologicalSpace D] {π : D → S.carrier}
    {Δ : Type*} [SMul Δ D] [ContinuousConstSMul Δ D]
    (hG : IsComplexReductive G.model G.carrier)
    (K : Subgroup G.carrier) (hK : IsCompact (K : Set G.carrier))
    (X : Submodule ℝ G.model) [ChartedSpace X K] [LieGroup 𝓘(ℝ,X) ∞ K]
    (split : Function.Bijective (fun z : X × X =>
      differential X G.model K.subtype z.1 + Complex.I • differential X G.model K.subtype z.2))
    (hi : ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,G.model) ∞ K.subtype)
    (hc : IsCoveringMap π) (hs : Function.Surjective π)
    (hπ : ∀ (γ : Δ) d, π (γ • d) = π d)
    (htrans : ∀ a b : D, π b = π a → ∃! γ : Δ, γ • a = b)
    {om : S.carrier → Bil S.model} (hom : IsKahler om)
    (M N : Δ → G.carrier) (g : G.carrier) (eg : ∀ γ, N γ * g = g * M γ)
    {f f' : D → G.carrier ⧸ K}
    (hf : harmonicOnQuotient S G π om K f) (hf' : harmonicOnQuotient S G π om K f')
    (hfv : ∀ (γ : Δ) d, f (γ • d) = M γ • f d)
    (hfv' : ∀ (γ : Δ) d, f' (γ • d) = N γ • f' d)
    {A B : Field S G D} (hA : ReadsAll S G π M A) (hB : ReadsAll S G π N B)
    (p : S.carrier) (x : S.model) (hx : x ∈ (chartAt S.model p).target)
    (τ : S.model → D) (ht : LiftGerm π p x τ) (v : S.model) :
    B p τ x v = localAd G g (A p τ x v) := by
  let : IsManifold 𝓘(ℝ,S.model) ∞ S.carrier := Submersion.underlyingRealManifold
  let : FiniteDimensional ℝ S.model := FiniteDimensional.trans ℝ ℂ S.model
  let : FiniteDimensional ℝ G.model := FiniteDimensional.trans ℝ ℂ G.model
  obtain ⟨r,R,U,hR,hu,hU,hUinj⟩ := unitaryDifferential G hG K hK
  have hg := LiftedSource.base_smooth (S := S) hom
  obtain ⟨a,ha,ea⟩ := smooth_representative S G hc hg (fun _ _ _ => rfl) hf hx ht
  obtain ⟨b,hb,eb⟩ := smooth_representative S G hc hg (fun _ _ _ => rfl) hf' hx ht
  rw [hA K X hK split hi om hom f hf hfv p x hx τ ht a ha.self_of_nhds ea,
    hB K X hK split hi om hom f' hf' hfv' p x hx τ ht b hb.self_of_nhds eb]
  have s := quotient_gram_siu S G K X split hi R hu hR U hU hc hs hπ htrans M hom hf hfv
  have s' := quotient_gram_siu S G K X split hi R hu hR U hU hc hs hπ htrans N hom hf' hfv'
  have hPQ : R g⁻¹ * R g = 1 := by rw [← map_mul,inv_mul_cancel,map_one]
  have hQP : R g * R g⁻¹ = 1 := by rw [← map_mul,mul_inv_cancel,map_one]
  have hfr (γ : Δ) : ∃ V W : HMat r, V * W = 1 ∧ W * V = 1 ∧
      ∀ d, gramInv K R (f' (γ • d)) = V * gramInv K R (f' d) * Vᴴ ∧
        gram K R (f (γ • d)) = (R g⁻¹ * W * R g)ᴴ * gram K R (f d) * (R g⁻¹ * W * R g) := by
    refine ⟨R (N γ),R ((N γ)⁻¹),?_,?_,?_⟩
    · rw [← map_mul,mul_inv_cancel,map_one]
    · rw [← map_mul,inv_mul_cancel,map_one]
    · intro d
      have eg' : R ((M γ)⁻¹) = R g⁻¹ * R ((N γ)⁻¹) * R g := by
        have e : M γ = g⁻¹ * N γ * g := by rw [mul_assoc,eg,inv_mul_cancel_left]
        rw [e,mul_inv_rev,mul_inv_rev,inv_inv,map_mul,map_mul,mul_assoc]
      rw [hfv,hfv',gramInv_equivariant K R hu,gram_equivariant K R hu,eg']
      exact ⟨rfl,rfl⟩
  have eq :
      reductionForm (gram K R ∘ f' ∘ τ) (gramInv K R ∘ f' ∘ τ) x v =
        R g * reductionForm (gram K R ∘ f ∘ τ) (gramInv K R ∘ f ∘ τ) x v * R g⁻¹ :=
    covered_comparison hg hc hs htrans hPQ hQP
      (fun d => ⟨gram_posDef K R (f' d),gram_mul_inv K R (f' d)⟩)
      (fun d => ⟨gram_posDef K R (f d),gram_mul_inv K R (f d)⟩)
      hfr (s'.2 om hom) (s.2 om hom) hx ht v
  rw [gram_in_frame S G K X split hi R hu hR U hU hb.self_of_nhds eb,
    gram_in_frame S G K X split hi R hu hR U hU ha.self_of_nhds ea,
    mul_smul_comm,smul_mul_assoc] at eq
  apply hUinj
  rw [representation_localAd G R U hU]
  have hn : (-2 : ℂ) ≠ 0 := by norm_num
  simpa only [inv_smul_smul₀ hn] using congrArg (fun Z : HMat r => ((-2:ℂ)⁻¹) • Z) eq

end ComplexFiberBundle.Geometry.HarmonicMetrics
end
