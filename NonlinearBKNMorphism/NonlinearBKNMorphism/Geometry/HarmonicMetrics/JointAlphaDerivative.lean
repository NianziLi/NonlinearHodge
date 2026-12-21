import NonlinearBKNMorphism.Geometry.HarmonicMetrics.JointAlphaStable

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
local instance derivativeTopology {r : ℕ} : TopologicalSpace (HMat r) := gramTopology
local instance derivativeModule {r : ℕ} : Module ℝ (HMat r) := gramModule
local instance derivativeCModule {r : ℕ} : Module ℂ (HMat r) := gramCModule
local instance derivativeCharts {r : ℕ} : ChartedSpace (HMat r) (HMat r) := gramCharts



/-- Derivation along a real curve through the group identity. -/
theorem matrix_velocity (G : ComplexManifold.{u})
    [NormedSpace ℝ G.model] [IsScalarTower ℝ ℂ G.model] [Group G.carrier]
    {n : ℕ} (ρ : G.carrier →* HMat n) (σ : G.model →L[ℂ] HMat n)
    (hσ : HasMFDerivAt 𝓘(ℂ,G.model) 𝓘(ℂ,HMat n) (fun g => ρ g) (1 : G.carrier) σ)
    {c : ℝ → G.carrier} {v : G.model} (hc : c 0 = 1) (hct : ContinuousAt c 0)
    (hcv : HasDerivAt (fun t => chartAt G.model (1 : G.carrier) (c t)) v 0) :
    HasDerivAt (fun t => ρ (c t)) (σ v) 0 := by
  let e := chartAt G.model (1 : G.carrier)
  have hd : HasFDerivAt (fun z => ρ (e.symm z)) (σ.restrictScalars ℝ) (e (c 0)) := by
    rw [hc]
    exact repDerivative ρ G.model σ hσ
  apply (hd.comp_hasDerivAt 0 hcv).congr_of_eventuallyEq
  have hm : c 0 ∈ e.source := by rw [hc]; exact mem_chart_source _ _
  filter_upwards [hct.eventually (e.open_source.eventually_mem hm)] with t ht
  exact congrArg ρ (e.left_inv ht).symm

/-- Return from the invariant Hermitian basis to the original basis. -/
theorem cancel_basis {n k : ℕ} (P : (HMat n)ˣ) (C : Matrix (Fin n) (Fin k) ℂ)
    (Z : HMat k) {A B : ℝ → HMat n} {Z' : HMat n}
    (he : ∀ t, B t = P.val * A t * (↑P⁻¹ : HMat n))
    (hd : HasDerivAt B Z' 0) (hst : Z' * (P.val * C) = P.val * C * Z) :
    HasDerivAt (fun t => A t * C) (C * Z) 0 := by
  let Q := (↑P⁻¹ : HMat n)
  have hp : Q * P.val = 1 := P.inv_val
  let L : HMat n →ₗ[ℂ] Matrix (Fin n) (Fin k) ℂ :=
    { toFun := fun U => U * (P.val * C)
      map_add' := fun U V => Matrix.add_mul _ _ _
      map_smul' := fun a U => Matrix.smul_mul _ _ _ }
  have dz : (Q * Z') * (P.val * C) = C * Z := by
    rw [Matrix.mul_assoc,hst,← Matrix.mul_assoc,← Matrix.mul_assoc,hp,Matrix.one_mul]
  have h : HasDerivAt (fun t => Q * B t * (P.val * C)) ((Q * Z') * (P.val * C)) 0 :=
    (L.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0
      (hd.const_mul Q)
  rw [dz] at h
  apply h.congr_of_eventuallyEq
  filter_upwards with t
  rw [he]
  change A t * C = Q * (P.val * A t * Q) * (P.val * C)
  rw [← Matrix.mul_assoc Q,← Matrix.mul_assoc Q,hp,Matrix.one_mul,
    Matrix.mul_assoc (A t),← Matrix.mul_assoc Q,hp,Matrix.one_mul]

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

/-- The paired logarithmic velocities preserve every invariant subspace of
the joint monodromy in every holomorphic matrix representation. -/
theorem jointAlphaDerivative
    (hK : IsCompact (K : Set G.carrier)) (hL : IsCompact (L : Set H.carrier))
    (v : S.model) {c : ℝ → G.carrier} {d : ℝ → H.carrier}
    (hc₀ : c 0 = 1) (hd₀ : d 0 = 1) (hct : ContinuousAt c 0) (hdt : ContinuousAt d 0)
    (hcv : HasDerivAt (fun t => chartAt G.model (1 : G.carrier) (c t))
      (localAlpha G K X hsplit a x v) 0)
    (hdv : HasDerivAt (fun t => chartAt H.model (1 : H.carrier) (d t))
      (localAlpha H L Y hsplit' b x v) 0)
    (A : G.carrier × H.carrier →* HMat n)
    (hl : ContMDiff 𝓘(ℂ,G.model) 𝓘(ℂ,HMat n) ∞ (fun g => A (g,1)))
    (hr : ContMDiff 𝓘(ℂ,H.model) 𝓘(ℂ,HMat n) ∞ (fun h => A (1,h)))
    (C : Matrix (Fin n) (Fin k) ℂ) (hinj : Function.Injective C.mulVec)
    (hstable : ∀ γ, ∃ Z : HMat k, A (M γ,N γ) * C = C * Z ∧ IsUnit Z) :
    ∃ Z : HMat k, HasDerivAt (fun t => A (c t,d t) * C) (C * Z) 0 := by
  obtain ⟨B,P,hbl,hbr,hU,hV,hP⟩ := unitaryPair G H K L A hK hL hl hr
  let σ : G.model →L[ℂ] HMat n := mfderiv 𝓘(ℂ,G.model) 𝓘(ℂ,HMat n)
    (fun g => left B g) (1 : G.carrier)
  let δ : H.model →L[ℂ] HMat n := mfderiv 𝓘(ℂ,H.model) 𝓘(ℂ,HMat n)
    (fun h => right B h) (1 : H.carrier)
  have hσ : HasMFDerivAt 𝓘(ℂ,G.model) 𝓘(ℂ,HMat n) (fun g => left B g)
      (1 : G.carrier) σ := ((hbl _).mdifferentiableAt (by simp)).hasMFDerivAt
  have hδ : HasMFDerivAt 𝓘(ℂ,H.model) 𝓘(ℂ,HMat n) (fun h => right B h)
      (1 : H.carrier) δ := ((hbr _).mdifferentiableAt (by simp)).hasMFDerivAt
  have hinj' : Function.Injective (P.val * C).mulVec := by
    intro u w e
    rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec] at e
    exact hinj (Matrix.mulVec_injective_of_isUnit P.isUnit e)
  have hstable' (γ : Γ) : ∃ Z : HMat k, B (M γ,N γ) * (P.val * C) =
      (P.val * C) * Z ∧ IsUnit Z := by
    obtain ⟨Z,hZ,hZi⟩ := hstable γ
    refine ⟨Z,?_,hZi⟩
    rw [hP,Matrix.mul_assoc,← Matrix.mul_assoc (↑P⁻¹ : HMat n),
      show (↑P⁻¹ : HMat n) * P.val = 1 from P.inv_val,Matrix.one_mul,
      Matrix.mul_assoc,hZ,Matrix.mul_assoc]
  obtain ⟨Z,hZ⟩ := jointAlphaStable S G H K X hsplit hi L Y hsplit' hi'
    hc hs hπ htrans M N hom hf hfv hom' hf' hfv' hx ht ha hb ea eb v
    B hbl hbr hU hV σ δ hσ hδ (P.val * C) hinj' hstable'
  have d₁ := matrix_velocity G (left B) σ hσ hc₀ hct hcv
  have d₂ := matrix_velocity H (right B) δ hδ hd₀ hdt hdv
  have dh : HasDerivAt (fun t => B (c t,d t)) (σ (localAlpha G K X hsplit a x v) +
      δ (localAlpha H L Y hsplit' b x v)) 0 := by
    have hd := d₁.mul d₂
    rw [hc₀,hd₀,map_one,map_one,mul_one,one_mul] at hd
    apply hd.congr_of_eventuallyEq
    exact Eventually.of_forall fun _ => (split B _ _).symm
  exact ⟨Z,cancel_basis P C Z (fun t => hP (c t,d t)) dh hZ⟩

end JointGram
end ComplexFiberBundle.Geometry.HarmonicMetrics
end
