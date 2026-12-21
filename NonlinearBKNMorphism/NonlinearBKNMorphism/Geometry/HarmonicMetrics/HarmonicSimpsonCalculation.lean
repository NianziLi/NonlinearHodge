import NonlinearBKNMorphism.Geometry.HarmonicMetrics.HarmonicQuotientIndependence
import NonlinearBKNMorphism.Geometry.HarmonicMetrics.GeometricSimpsonReadout

noncomputable section
open Filter NonlinearHodge.PaperGeometry
open NzLean.Algebra.RealFormDifferentialExtension
open NzLean.ComplexGeometry.AssociatedBundle NzLean.DifferentialGeometry.Lemma232
open NzLean.NonlinearHarmonicMetrics.Lemma54
open NzLean.NonlinearHarmonicMetrics.ConnectedActionPreservesKahlerClass (HolomorphicAction)
open NzLean.Arithmetic.AssociatedTau
open scoped Topology Manifold ContDiff Matrix Matrix.Norms.Frobenius

namespace ComplexFiberBundle.Geometry.HarmonicMetrics

universe u
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {n : ℕ}
local instance appliedTopology : TopologicalSpace (HMat n) :=
  (inferInstance : NormedAddCommGroup (HMat n)).toUniformSpace.toTopologicalSpace
local instance appliedModule : Module ℝ (HMat n) :=
  (inferInstance : NormedSpace ℝ (HMat n)).toModule
local instance appliedCModule : Module ℂ (HMat n) :=
  (inferInstance : NormedSpace ℂ (HMat n)).toModule
local instance appliedCharts : ChartedSpace (HMat n) (HMat n) := chartedSpaceSelf _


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
    (Y : ComplexManifold.{u}) [NormedSpace ℝ Y.model] [IsScalarTower ℝ ℂ Y.model]
    [FiniteDimensional ℂ Y.model] [MulAction G.carrier Y.carrier]
    (a : S.model → G.carrier) (x : S.model)

local notation "𝒯" => actionField G Y
local notation "Γ" => flatB G K X hsplit a x
local notation "Φ" => flatT G K X hsplit a x
local notation "i₀" => Complex.I


/-- In a unitary frame the Simpson prescription gives exactly the compact
connection and the Higgs part of the harmonic reduction. The operator
coefficients agree in the original flat coordinates, where the principal
and associated pseudo-curvatures vanish. -/
def simpsonCorrespondenceAt : Prop :=
  (simpsonB G K X hsplit a x = Γ ∧ simpsonT G K X hsplit a x = Φ) ∧
    localAK G K X hsplit a x + localPsi G K X hsplit a x = localA G a x ∧
    (∀ u D Θ, fiberSimpson G Y K X
      (𝒯 (coeff10 (localA G a x u) (localA G a x (i₀ • u))))
      (𝒯 (coeff01 (localA G a x u) (localA G a x (i₀ • u)))) D Θ ↔
      D = 𝒯 (coeff01 (localAK G K X hsplit a x u) (localAK G K X hsplit a x (i₀ • u))) ∧
      Θ = 𝒯 (coeff10 (localPsi G K X hsplit a x u) (localPsi G K X hsplit a x (i₀ • u)))) ∧
    (∀ u y, 𝒯 (Φ u 0) (a x • y) = leftDerivative G Y (a x) y
      (𝒯 (unitaryTheta10 G K X hsplit a x u) y) ∧
      𝒯 (Γ u 0) (a x • y) = -leftDerivative G Y (a x) y
        (𝒯 (compactStar G K X hsplit (unitaryTheta10 G K X hsplit a x u)) y)) ∧
    (∀ u v, principal02 S G Γ u v = 0) ∧
    (∀ u v, principal11 S G Γ Φ u v = 0) ∧
    (∀ u v, algebraBracket (unitProduct G) (Φ u 0) (Φ v 0) = 0) ∧
    (∀ u v, principalValue S G Γ Φ u v = 0) ∧
    ∀ y u v, fiberValue S Y (inducedFamily S G Y y (simpsonB G K X hsplit a x))
      (inducedFamily S G Y y (simpsonT G K X hsplit a x)) u v = 0

variable [IsTopologicalGroup G.carrier] [ConnectedSpace G.carrier] [CompactSpace S.carrier]
    {D : Type u} [TopologicalSpace D] {π : D → S.carrier}
    {Δ : Type*} [SMul Δ D] [ContinuousConstSMul Δ D]

theorem harmonic_simpsonAt
    (hG : IsComplexReductive G.model G.carrier) (hK : IsCompact (K : Set G.carrier))
    (hi : ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,G.model) ∞ K.subtype)
    (hol : HolomorphicAction G.model Y.model G.carrier Y.carrier)
    (hfaith : ∀ g : G.carrier, (∀ y : Y.carrier, g • y = y) → g = 1)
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
    simpsonCorrespondenceAt G K X hsplit S Y a x := by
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
  refine ⟨localSimpsonIdentification G K X hsplit a x,?_⟩
  refine geometricSimpsonReadout G K X hsplit S Y a x hi hol hfaith A haK hA U
    hU hUinj ha J (fun _ => rfl) B (reductionForm_differentiableAt hH hR) ?_
    (reductionForm_mc hH hR hinv) (fun u v => (hv u v).1) (fun u v => (hv u v).2)
  filter_upwards [he.eventually_nhds] with y hy
  have hH' : H =ᶠ[𝓝 y] (fun z => gram K A (QuotientGroup.mk (a z))) :=
    hy.mono fun _ h => congrArg (gram K A) h.symm
  have hR' : R y = gramInv K A (QuotientGroup.mk (a y)) :=
    congrArg (gramInv K A) hy.self_of_nhds.symm
  ext1 w
  unfold B
  rw [reductionForm_apply,reductionForm_apply,hH'.fderiv_eq (𝕜:=ℝ),hR']

end ComplexFiberBundle.Geometry.HarmonicMetrics
