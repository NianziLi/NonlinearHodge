import NonlinearBKNMorphism.Geometry.HarmonicMetrics.GramPair
import NonlinearBKNMorphism.Geometry.HarmonicMetrics.GramProduct
import NonlinearBKNMorphism.Geometry.HarmonicMetrics.GramCommutant

noncomputable section
open Set Filter NonlinearHodge.PaperGeometry
open scoped Manifold Topology ContDiff Matrix Matrix.Norms.Frobenius ComplexOrder
open ComplexFiberBundle.Analysis.HarmonicMaps
open ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow
open ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parabolic
open NzLean.NonlinearHarmonicMetrics.ConnectedActionPreservesKahlerClass (IsKahler)
open NzLean.NonlinearHarmonicMetrics.Definition515
open NzLean.Algebra.RealFormDifferentialExtension

namespace ComplexFiberBundle.Geometry.HarmonicMetrics
open Siu Matrix
namespace JointGram

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

universe u
local instance stableTopology {r : ℕ} : TopologicalSpace (HMat r) := gramTopology
local instance stableModule {r : ℕ} : Module ℝ (HMat r) := gramModule
local instance stableCModule {r : ℕ} : Module ℂ (HMat r) := gramCModule
local instance stableCharts {r : ℕ} : ChartedSpace (HMat r) (HMat r) := gramCharts


local instance stableRealStructure (A : ComplexManifold.{u}) [NormedSpace ℝ A.model]
    [IsScalarTower ℝ ℂ A.model] : IsManifold 𝓘(ℝ,A.model) ∞ A.carrier :=
  Submersion.underlyingRealManifold

variable (S G H : ComplexManifold.{u}) [NormedSpace ℝ S.model] [IsScalarTower ℝ ℂ S.model]
    [CompactSpace S.carrier]
    [NormedSpace ℝ G.model] [IsScalarTower ℝ ℂ G.model] [FiniteDimensional ℂ G.model]
    [Group G.carrier] [LieGroup 𝓘(ℂ,G.model) ∞ G.carrier] [IsTopologicalGroup G.carrier]
    [ConnectedSpace G.carrier]
    [NormedSpace ℝ H.model] [IsScalarTower ℝ ℂ H.model] [FiniteDimensional ℂ H.model]
    [Group H.carrier] [LieGroup 𝓘(ℂ,H.model) ∞ H.carrier] [IsTopologicalGroup H.carrier]
    (K : Subgroup G.carrier) (X : Submodule ℝ G.model)
    [ChartedSpace X K] [LieGroup 𝓘(ℝ,X) ∞ K]
    (hsplit : Function.Bijective (fun z : X × X =>
      differential X G.model K.subtype z.1 + Complex.I • differential X G.model K.subtype z.2))
    (hi : ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,G.model) ∞ K.subtype)
    (L : Subgroup H.carrier) (Y : Submodule ℝ H.model)
    [ChartedSpace Y L] [LieGroup 𝓘(ℝ,Y) ∞ L]
    (hsplit' : Function.Bijective (fun z : Y × Y =>
      differential Y H.model L.subtype z.1 + Complex.I • differential Y H.model L.subtype z.2))
    (hi' : ContMDiff 𝓘(ℝ,Y) 𝓘(ℝ,H.model) ∞ L.subtype)
    {D : Type u} [TopologicalSpace D] {π : D → S.carrier}
    {Γ : Type*} [Group Γ] [SMul Γ D] [ContinuousConstSMul Γ D]
    (hc : IsCoveringMap π) (hs : Function.Surjective π)
    (hπ : ∀ (γ : Γ) d, π (γ • d) = π d)
    (htrans : ∀ a b : D, π b = π a → ∃! γ : Γ, γ • a = b)
    (M : Γ →* G.carrier) (N : Γ →* H.carrier)
    {om : S.carrier → Bil S.model} (hom : IsKahler om)
    {f : D → G.carrier ⧸ K} (hf : harmonicOnQuotient S G π om K f)
    (hfv : ∀ (γ : Γ) d, f (γ • d) = M γ • f d)
    {om' : S.carrier → Bil S.model} (hom' : IsKahler om')
    {f' : D → H.carrier ⧸ L} (hf' : harmonicOnQuotient S H π om' L f')
    (hfv' : ∀ (γ : Γ) d, f' (γ • d) = N γ • f' d)
    {p : S.carrier} {x : S.model} (hx : x ∈ (chartAt S.model p).target)
    {τ : S.model → D} (ht : LiftGerm π p x τ)
    {a : S.model → G.carrier} {b : S.model → H.carrier}
    (ha : ContMDiffAt 𝓘(ℝ,S.model) 𝓘(ℝ,G.model) ∞ a x)
    (hb : ContMDiffAt 𝓘(ℝ,S.model) 𝓘(ℝ,H.model) ∞ b x)
    (ea : ∀ᶠ y in 𝓝 x, (QuotientGroup.mk (a y) : G.carrier ⧸ K) = f (τ y))
    (eb : ∀ᶠ y in 𝓝 x, (QuotientGroup.mk (b y) : H.carrier ⧸ L) = f' (τ y))
    {n k : ℕ}

include hsplit hi hsplit' hi' hc hs hπ htrans hom hf hfv hom' hf' hfv' hx ht ha hb ea eb

/-- In a unitary basis, the sum of the two represented infinitesimal
actions is the logarithmic derivative of a single harmonic Gram matrix. -/
theorem jointAlphaStable (v : S.model)
    (A : G.carrier × H.carrier →* HMat n)
    (hl : ContMDiff 𝓘(ℂ,G.model) 𝓘(ℂ,HMat n) ∞ (fun g => left A g))
    (hr : ContMDiff 𝓘(ℂ,H.model) 𝓘(ℂ,HMat n) ∞ (fun h => right A h))
    (hU : ∀ g ∈ K, (left A g)ᴴ = left A (g⁻¹))
    (hV : ∀ h ∈ L, (right A h)ᴴ = right A (h⁻¹))
    (σ : G.model →L[ℂ] HMat n) (δ : H.model →L[ℂ] HMat n)
    (hσ : HasMFDerivAt 𝓘(ℂ,G.model) 𝓘(ℂ,HMat n) (fun g => left A g) (1 : G.carrier) σ)
    (hδ : HasMFDerivAt 𝓘(ℂ,H.model) 𝓘(ℂ,HMat n) (fun h => right A h) (1 : H.carrier) δ)
    (C : Matrix (Fin n) (Fin k) ℂ) (hinj : Function.Injective C.mulVec)
    (hstable : ∀ γ, ∃ Z : HMat k, A (M γ,N γ) * C = C * Z ∧ IsUnit Z) :
    ∃ Z : HMat k, (σ (localAlpha G K X hsplit a x v) +
      δ (localAlpha H L Y hsplit' b x v)) * C = C * Z := by
  let _ : FiniteDimensional ℝ S.model := FiniteDimensional.trans ℝ ℂ S.model
  let P := gram K (left A) ∘ f
  let R := gramInv K (left A) ∘ f
  let Q := gram L (right A) ∘ f'
  let T := gramInv L (right A) ∘ f'
  let g := LiftedSource.metric (S := S) id om
  have hC (x : G.carrier) (y : H.carrier) : Commute (left A x) (right A y)ᴴ :=
    commute_adjoint G K X hsplit hi (left A) hU hl σ hσ (right A y)
      (fun t => (commute A t y).eq) x
  have hw (u w : D) : P u * T w = T w * P u := commute_gram A K L hC _ _
  have hP : sheetwiseEquation π g P R :=
    (quotient_gram_siu S G K X hsplit hi (left A) hU hl σ hσ
      hc hs hπ htrans M hom hf hfv).2 om hom
  have hQ : sheetwiseEquation π g Q T :=
    (quotient_gram_siu S H L Y hsplit' hi' (right A) hV hr δ hδ
      hc hs hπ htrans N hom' hf' hfv').2 om hom
  have hR (u : D) : R u * P u = 1 := gramInv_mul K (left A) _
  have hT (u : D) : T u * Q u = 1 := gramInv_mul L (right A) _
  have hh := product_equation hP hQ hR hT hw
  have hpos (u : D) : ((P * Q) u).PosDef ∧ (P * Q) u * (R * T) u = 1 := by
    refine ⟨gram_product_pos A K L hC _ _,mul_eq_one_comm.mp ?_⟩
    change R u * T u * (P u * Q u) = 1
    rw [← mul_assoc,mul_assoc (R u),← hw,← mul_assoc,hR,one_mul,hT]
  have hframe (γ : Γ) : ∃ U V : HMat n, ∃ Z : HMat k,
      U * V = 1 ∧ U * C = C * Z ∧ IsUnit Z ∧
        ∀ u, (P * Q) (γ • u) = Uᴴ * (P * Q) u * U := by
    obtain ⟨Z,hZ,hZi⟩ := hstable γ⁻¹
    rw [map_inv,map_inv] at hZ
    refine ⟨A ((M γ)⁻¹,(N γ)⁻¹), A (M γ,N γ), Z,?_,hZ,hZi,?_⟩
    · rw [← map_mul,Prod.mk_mul_mk,inv_mul_cancel,inv_mul_cancel]
      exact map_one A
    · intro u
      simp only [P,Q,Pi.mul_apply,Function.comp_apply,hfv,hfv']
      exact gram_product_translate A K L hU hV hC _ _ _ _
  obtain ⟨Z,hZ⟩ := harmonic_preserves_subspace
    (LiftedSource.base_smooth (S := S) hom) hc hs hπ htrans hinj hframe hpos hh hx ht v
  have dP := (hP p x hx τ ht).1.differentiableAt (by simp)
  have dQ := (hQ p x hx τ ht).1.differentiableAt (by simp)
  have he : reductionForm ((P * Q) ∘ τ) ((R * T) ∘ τ) x =
      reductionForm (P ∘ τ) (R ∘ τ) x + reductionForm (Q ∘ τ) (T ∘ τ) x :=
    product_form (R := R ∘ τ) (T := T ∘ τ) dP dQ (hR _) (hT _) (fun _ _ => hw _ _)
  rw [he,add_apply] at hZ
  have h1 : reductionForm (P ∘ τ) (R ∘ τ) x v = (-2 : ℂ) • σ (localAlpha G K X hsplit a x v) :=
    gram_in_frame S G K X hsplit hi (left A) hU hl σ hσ ha ea v
  have h2 : reductionForm (Q ∘ τ) (T ∘ τ) x v = (-2 : ℂ) • δ (localAlpha H L Y hsplit' b x v) :=
    gram_in_frame S H L Y hsplit' hi' (right A) hV hr δ hδ hb eb v
  rw [h1,h2,← smul_add,Matrix.smul_mul] at hZ
  refine ⟨((-2 : ℂ)⁻¹) • Z,?_⟩
  rw [Matrix.mul_smul,← hZ,inv_smul_smul₀ (by norm_num : (-2 : ℂ) ≠ 0)]

end JointGram
end ComplexFiberBundle.Geometry.HarmonicMetrics
end
