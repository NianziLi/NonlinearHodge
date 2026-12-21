import NonlinearBKNMorphism.Geometry.HarmonicMetrics.GramBasisComparison
import NonlinearBKNMorphism.Geometry.HarmonicMetrics.GramLocalAlpha
import NonlinearBKNMorphism.Geometry.HarmonicMetrics.HarmonicGramEquation
import NonlinearBKNMorphism.Geometry.HarmonicMetrics.UnitaryDifferential
import NonlinearBKNMorphism.Geometry.HarmonicMetrics.SiuCoveringCriterion

noncomputable section
open Set Filter NonlinearHodge.PaperGeometry
open scoped Manifold Topology ContDiff Matrix Matrix.Norms.Frobenius ComplexOrder
open ComplexFiberBundle.Analysis.HarmonicMaps
open ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow
open ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parabolic
open NzLean.NonlinearHarmonicMetrics.ConnectedActionPreservesKahlerClass (IsKahler)
open NzLean.NonlinearHarmonicMetrics.Definition515
open NzLean.NonlinearHarmonicMetrics.CentralCompactImaginaryReturn
open NzLean.Algebra.RealFormDifferentialExtension

namespace ComplexFiberBundle.Geometry.HarmonicMetrics
open Siu

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

universe u
local instance indTopology {r : ℕ} : TopologicalSpace (HMat r) := gramTopology
local instance indModule {r : ℕ} : Module ℝ (HMat r) := gramModule
local instance indCModule {r : ℕ} : Module ℂ (HMat r) := gramCModule
local instance indCharts {r : ℕ} : ChartedSpace (HMat r) (HMat r) := gramCharts

variable (S G : ComplexManifold.{u}) [NormedSpace ℝ S.model] [IsScalarTower ℝ ℂ S.model]
    [NormedSpace ℝ G.model] [IsScalarTower ℝ ℂ G.model] [FiniteDimensional ℂ G.model]
    [Group G.carrier] [LieGroup 𝓘(ℂ,G.model) ∞ G.carrier] [IsTopologicalGroup G.carrier]
    (K : Subgroup G.carrier) (X : Submodule ℝ G.model)
    [ChartedSpace X K] [LieGroup 𝓘(ℝ,X) ∞ K]
    (hsplit : Function.Bijective (fun z : X × X =>
      differential X G.model K.subtype z.1 + Complex.I • differential X G.model K.subtype z.2))
    (hi : ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,G.model) ∞ K.subtype)
    {n : ℕ} (ρ : G.carrier →* HMat n) (hu : ∀ k ∈ K, (ρ k)ᴴ = ρ (k⁻¹))
    (hρ : ContMDiff 𝓘(ℂ,G.model) 𝓘(ℂ,HMat n) ∞ (fun g => ρ g))
    (σ : G.model →L[ℂ] HMat n)
    (hσ : HasMFDerivAt 𝓘(ℂ,G.model) 𝓘(ℂ,HMat n) (fun g => ρ g) (1 : G.carrier) σ)
    {D : Type u} [TopologicalSpace D] {π : D → S.carrier}

omit [TopologicalSpace D] [IsTopologicalGroup G.carrier] [IsScalarTower ℝ ℂ S.model] in
include hi hu hρ hσ in
lemma gram_in_frame {f : D → G.carrier ⧸ K} {τ : S.model → D}
    {a : S.model → G.carrier} {x : S.model}
    (ha : ContMDiffAt 𝓘(ℝ,S.model) 𝓘(ℝ,G.model) ∞ a x)
    (he : ∀ᶠ y in 𝓝 x, (QuotientGroup.mk (a y) : G.carrier ⧸ K) = f (τ y))
    (v : S.model) :
    reductionForm (gram K ρ ∘ f ∘ τ) (gramInv K ρ ∘ f ∘ τ) x v =
      (-2 : ℂ) • σ (localAlpha G K X hsplit a x v) := by
  have hH : (fun z => gram K ρ (QuotientGroup.mk (a z))) =ᶠ[𝓝 x] gram K ρ ∘ f ∘ τ :=
    he.mono fun _ h => congrArg (gram K ρ) h
  rw [gram_localAlpha G K X hsplit hi ρ hu hρ σ hσ ha v,
    reductionForm_apply,reductionForm_apply,hH.fderiv_eq,he.self_of_nhds]
  rfl

local instance indRealStructure (A : ComplexManifold.{u}) [NormedSpace ℝ A.model]
    [IsScalarTower ℝ ℂ A.model] : IsManifold 𝓘(ℝ,A.model) ∞ A.carrier :=
  Submersion.underlyingRealManifold

variable [CompactSpace S.carrier] {Γ : Type*} [SMul Γ D] [ContinuousConstSMul Γ D]
    (hc : IsCoveringMap π) (hs : Function.Surjective π)
    (hπ : ∀ (γ : Γ) d, π (γ • d) = π d)
    (htrans : ∀ a b : D, π b = π a → ∃! γ : Γ, γ • a = b)
    (M : Γ → G.carrier)
    {om : S.carrier → Bil S.model} (hom : IsKahler om)
    {f : D → G.carrier ⧸ K} (hf : harmonicOnQuotient S G π om K f)
    (hfv : ∀ (γ : Γ) d, f (γ • d) = M γ • f d)

include hi hsplit hu hρ hσ hc hs hπ htrans hom hf hfv in
/-- Pluriharmonicity on the original covering, with the harmonic equation
for every alternate Kähler metric in every sheet. -/
theorem quotient_gram_siu :
    let H := gram K ρ ∘ f
    let R := gramInv K ρ ∘ f
    let J := (Complex.I • ContinuousLinearMap.id ℂ S.model).restrictScalars ℝ
    (∀ p : S.carrier, ∀ x ∈ (chartAt S.model p).target,
      ∀ τ : S.model → D, LiftGerm π p x τ →
        ∀ u v, Vanishing J (reductionForm (H ∘ τ) (R ∘ τ)) x u v) ∧
    ∀ om' : S.carrier → Bil S.model, IsKahler om' →
      sheetwiseEquation π (LiftedSource.metric (S:=S) id om') H R := by
  intro H R J
  let _ : FiniteDimensional ℝ S.model := FiniteDimensional.trans ℝ ℂ S.model
  let _ : FiniteDimensional ℝ G.model := FiniteDimensional.trans ℝ ℂ G.model
  have hframe (γ : Γ) : ∃ A Q : HMat n, A * Q = 1 ∧ ∀ d,
      H (γ • d) = Aᴴ * H d * A := by
    refine ⟨ρ (M γ)⁻¹,ρ (M γ),?_,?_⟩
    · rw [← map_mul,inv_mul_cancel,map_one]
    · intro d
      change gram K ρ (f (γ • d)) = _
      rw [hfv,gram_equivariant K ρ hu]
      rfl
  have hinv (d : D) : H d * R d = 1 := gram_mul_inv K ρ (f d)
  have hpos (d : D) : (H d).PosDef := gram_posDef K ρ (f d)
  have hloc (p : S.carrier) (x : S.model) (hx : x ∈ (chartAt S.model p).target)
      (τ : S.model → D) (ht : LiftGerm π p x τ) :=
    harmonic_gram S G hc (LiftedSource.base_smooth (S := S) hom)
      (fun _ _ _ => rfl) K ρ hu hρ σ hσ X hi hsplit hf hx ht
  have hsiu := coveringSiu (S:=S) hom hc hs hπ htrans H R hframe hinv hpos
    (fun p x hx τ ht => ⟨(hloc p x hx τ ht).1,(hloc p x hx τ ht).2.1,
      (hloc p x hx τ ht).2.2.2⟩)
  refine ⟨fun p x hx τ ht => (hsiu p x hx τ ht).1,?_⟩
  intro om' hom' p x hx τ ht
  have hl := hloc p x hx τ ht
  exact ⟨hl.1,hl.2.1,(hsiu p x hx τ ht).2 om' hom'⟩

include hi hsplit hc hs hπ htrans hom hf hfv in
/-- Two reductions for the same monodromy induce identical Lie algebra
valued one-forms in a common flat frame. Their compact subgroups, quotient
metrics, Kähler metrics and local representatives may all differ. -/
theorem quotient_alpha_independent [ConnectedSpace G.carrier]
    (hG : IsComplexReductive G.model G.carrier)
    (hK : IsCompact (K : Set G.carrier))
    (K' : Subgroup G.carrier) (hK' : IsCompact (K' : Set G.carrier))
    (X' : Submodule ℝ G.model) [ChartedSpace X' K'] [LieGroup 𝓘(ℝ,X') ∞ K']
    (hsplit' : Function.Bijective (fun z : X' × X' =>
      differential X' G.model K'.subtype z.1 + Complex.I • differential X' G.model K'.subtype z.2))
    (hi' : ContMDiff 𝓘(ℝ,X') 𝓘(ℝ,G.model) ∞ K'.subtype)
    {om' : S.carrier → Bil S.model} (hom' : IsKahler om')
    {f' : D → G.carrier ⧸ K'} (hf' : harmonicOnQuotient S G π om' K' f')
    (hfv' : ∀ (γ : Γ) d, f' (γ • d) = M γ • f' d)
    {p : S.carrier} {x : S.model} (hx : x ∈ (chartAt S.model p).target)
    {τ : S.model → D} (ht : LiftGerm π p x τ)
    {a b : S.model → G.carrier}
    (ha : ContMDiffAt 𝓘(ℝ,S.model) 𝓘(ℝ,G.model) ∞ a x)
    (hb : ContMDiffAt 𝓘(ℝ,S.model) 𝓘(ℝ,G.model) ∞ b x)
    (ea : ∀ᶠ y in 𝓝 x, (QuotientGroup.mk (a y) : G.carrier ⧸ K) = f (τ y))
    (eb : ∀ᶠ y in 𝓝 x, (QuotientGroup.mk (b y) : G.carrier ⧸ K') = f' (τ y)) :
    localAlpha G K X hsplit a x = localAlpha G K' X' hsplit' b x := by
  let _ : FiniteDimensional ℝ S.model := FiniteDimensional.trans ℝ ℂ S.model
  obtain ⟨r,A,U,hA,haK,hU,hUinj⟩ := unitaryDifferential G hG K hK
  obtain ⟨A',U',P,Q,hA',haK',hU',_,hPQ,hQP,hAA,hUU⟩ :=
    unitaryChange G K' hK' A U hA hU hUinj
  have s := quotient_gram_siu S G K X hsplit hi A haK hA U hU hc hs hπ htrans M hom hf hfv
  have s' := quotient_gram_siu S G K' X' hsplit' hi' A' haK' hA' U' hU'
    hc hs hπ htrans M hom' hf' hfv'
  have hfr (γ : Γ) : ∃ L N : HMat r, L * N = 1 ∧ N * L = 1 ∧
      ∀ d, gramInv K A (f (γ • d)) = L * gramInv K A (f d) * Lᴴ ∧
        gram K' A' (f' (γ • d)) = (P * N * Q)ᴴ * gram K' A' (f' d) * (P * N * Q) := by
    refine ⟨A (M γ), A ((M γ)⁻¹), ?_, ?_, ?_⟩
    · rw [← map_mul, mul_inv_cancel, map_one]
    · rw [← map_mul, inv_mul_cancel, map_one]
    · intro d
      rw [hfv,hfv',gramInv_equivariant K A haK,gram_equivariant K' A' haK',hAA]
      exact ⟨rfl,rfl⟩
  ext1 v
  have hcmp := covered_comparison (LiftedSource.base_smooth (S := S) hom)
    hc hs htrans hPQ hQP
    (fun d => ⟨gram_posDef K A (f d),gram_mul_inv K A (f d)⟩)
    (fun d => ⟨gram_posDef K' A' (f' d),gram_mul_inv K' A' (f' d)⟩)
    hfr (s.2 om hom) (s'.2 om hom) hx ht v
  have eq :
      reductionForm (gram K A ∘ f ∘ τ) (gramInv K A ∘ f ∘ τ) x v =
        Q * reductionForm (gram K' A' ∘ f' ∘ τ) (gramInv K' A' ∘ f' ∘ τ) x v * P :=
    hcmp
  rw [gram_in_frame S G K X hsplit hi A haK hA U hU ha ea,
    gram_in_frame S G K' X' hsplit' hi' A' haK' hA' U' hU' hb eb,hUU,
    mul_smul_comm,smul_mul_assoc,← mul_assoc,← mul_assoc,hQP,one_mul,mul_assoc,
    hQP,mul_one] at eq
  apply hUinj
  have hn : (-2 : ℂ) ≠ 0 := by norm_num
  simpa only [inv_smul_smul₀ hn] using congrArg (fun Z : HMat r => ((-2:ℂ)⁻¹) • Z) eq

end ComplexFiberBundle.Geometry.HarmonicMetrics
