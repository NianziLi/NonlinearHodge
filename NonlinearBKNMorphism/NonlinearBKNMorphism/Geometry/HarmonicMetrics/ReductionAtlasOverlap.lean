import NonlinearBKNMorphism.Geometry.HarmonicMetrics.LocalAlphaTransition
import NonlinearBKNMorphism.Geometry.HarmonicMetrics.SiuGlobalThreeForm
import Batteries.Tactic.OpenPrivate

noncomputable section
open Filter Set NonlinearHodge.PaperGeometry
open scoped Manifold ContDiff Topology
open NzLean.NonlinearHarmonicMetrics.CentralCompactImaginaryReturn
open NzLean.NonlinearHarmonicMetrics.SmoothHomotopyPrimitive (transition)
open NzLean.Algebra.RealFormDifferentialExtension

namespace ComplexFiberBundle.Geometry.HarmonicMetrics.Siu

open private lift_agreement smooth_change from
  NonlinearBKNMorphism.Geometry.HarmonicMetrics.SiuGlobalThreeForm

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

universe u

theorem reductionOverlap (S G : ComplexManifold.{u}) [Group G.carrier]
    [LieGroup 𝓘(ℂ,G.model) ∞ G.carrier] [IsTopologicalGroup G.carrier]
    [ConnectedSpace G.carrier] [NormedSpace ℝ G.model] [IsScalarTower ℝ ℂ G.model]
    [FiniteDimensional ℂ G.model] [NormedSpace ℝ S.model] [IsScalarTower ℝ ℂ S.model]
    (K : Subgroup G.carrier) (X : Submodule ℝ G.model)
    [ChartedSpace X K] [LieGroup 𝓘(ℝ,X) ∞ K]
    (hsplit : Function.Bijective (fun z : X × X =>
      differential X G.model K.subtype z.1 + Complex.I • differential X G.model K.subtype z.2))
    (hi : ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,G.model) ∞ K.subtype)
    (hG : IsComplexReductive G.model G.carrier) (hK : IsCompact (K : Set G.carrier))
    {D : Type u} [TopologicalSpace D] {π : D → S.carrier}
    {Δ : Type*} [SMul Δ D] [ContinuousConstSMul Δ D]
    (hc : IsCoveringMap π) (hπ : ∀ (γ : Δ) d, π (γ • d) = π d)
    (htrans : ∀ a b : D, π b = π a → ∃! γ : Δ, γ • a = b)
    (M : Δ → G.carrier)
    {f : D → G.carrier ⧸ K} (hfv : ∀ (γ : Δ) d, f (γ • d) = M γ • f d)
    {p q : S.carrier} {x : S.model} (hx : x ∈ (chartAt S.model p).target)
    (hq : (chartAt S.model p).symm x ∈ (chartAt S.model q).source)
    {τ σ : S.model → D} (ht : LiftGerm π p x τ) (hs : LiftGerm π q (transition p q x) σ)
    {a b : S.model → G.carrier}
    (ha : ContMDiffAt 𝓘(ℝ,S.model) 𝓘(ℝ,G.model) ∞ a x)
    (hb : ContMDiffAt 𝓘(ℝ,S.model) 𝓘(ℝ,G.model) ∞ b (transition p q x))
    (ea : ∀ᶠ z in 𝓝 x, (QuotientGroup.mk (a z) : G.carrier ⧸ K) = f (τ z))
    (eb : ∀ᶠ z in 𝓝 (transition p q x), (QuotientGroup.mk (b z) : G.carrier ⧸ K) = f (σ z)) :
    ∃ γ : Δ, (∀ᶠ z in 𝓝 x, τ z = γ • σ (transition p q z)) ∧
      ∀ v, localAlpha G K X hsplit a x v = localAd G (M γ)
        (localAlpha G K X hsplit b (transition p q x) (fderiv ℝ (transition p q) x v)) := by
  let _ : IsManifold 𝓘(ℝ,S.model) ∞ S.carrier := Submersion.underlyingRealManifold
  obtain ⟨γ,hγ⟩ := lift_agreement hc hπ htrans hx hq ht hs
  have du : DifferentiableAt ℝ (transition p q) x :=
    (smooth_change hx hq).differentiableAt (by simp)
  refine ⟨γ,hγ,fun v => localAlpha_transition G K X hsplit hi hG hK (M γ) du hb ha ?_ v⟩
  filter_upwards [ea,hγ,du.continuousAt.eventually eb] with z h₁ h₂ h₃
  rw [h₁,h₂,hfv,← h₃]
  rfl

end ComplexFiberBundle.Geometry.HarmonicMetrics.Siu
