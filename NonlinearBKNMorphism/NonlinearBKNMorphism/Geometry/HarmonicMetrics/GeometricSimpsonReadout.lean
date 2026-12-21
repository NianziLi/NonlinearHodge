import NonlinearBKNMorphism.Geometry.HarmonicMetrics.HolomorphicReductionAction
import NonlinearBKNMorphism.Geometry.HarmonicMetrics.RepresentationBracket
import NonlinearBKNMorphism.Geometry.HarmonicMetrics.GramLocalAlpha
import NonlinearBKNMorphism.Geometry.HarmonicMetrics.UnitaryFiberSimpson
import NonlinearBKNMorphism.Geometry.HarmonicMetrics.FlatPseudoCurvature

/-! Proposition 5.19, local calculation in an arbitrary unitary frame.
The global harmonic-map argument must still supply Siu's identities for
the logarithmic derivative and compare the reductions on different sheets. -/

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
local instance readoutTopology : TopologicalSpace (HMat n) :=
  (inferInstance : NormedAddCommGroup (HMat n)).toUniformSpace.toTopologicalSpace
local instance readoutModule : Module ℝ (HMat n) :=
  (inferInstance : NormedSpace ℝ (HMat n)).toModule
local instance readoutCModule : Module ℂ (HMat n) :=
  (inferInstance : NormedSpace ℂ (HMat n)).toModule
local instance readoutCharts : ChartedSpace (HMat n) (HMat n) := chartedSpaceSelf _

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

/-- Simpson's construction in a unitary frame gives precisely the
associated compact connection and the (1,0) part of the self-adjoint
field. In a flat frame the principal and nonlinear curvatures vanish
under the matrix Maurer–Cartan and Siu identities. -/
theorem geometricSimpsonReadout
    (hi : ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,G.model) ∞ K.subtype)
    (hol : HolomorphicAction G.model Y.model G.carrier Y.carrier)
    (hf : ∀ g : G.carrier, (∀ y : Y.carrier, g • y = y) → g = 1)
    (ρ : G.carrier →* HMat n) (hu : ∀ k ∈ K, (ρ k)ᴴ = ρ (k⁻¹))
    (hρ : ContMDiff 𝓘(ℂ,G.model) 𝓘(ℂ,HMat n) ∞ (fun g => ρ g))
    (σ : G.model →L[ℂ] HMat n)
    (hσ : HasMFDerivAt 𝓘(ℂ,G.model) 𝓘(ℂ,HMat n) (fun g => ρ g) (1:G.carrier) σ)
    (hfaith : Function.Injective σ)
    (ha : ∀ᶠ z in 𝓝 x, ContMDiffAt 𝓘(ℝ,S.model) 𝓘(ℝ,G.model) ∞ a z)
    (J : S.model →L[ℝ] S.model) (hJ : ∀ v, J v = i₀ • v)
    (B : S.model → S.model →L[ℝ] HMat n) (hB : DifferentiableAt ℝ B x)
    (he : ∀ᶠ z in 𝓝 x, B z = reductionForm (fun y => gram K ρ (QuotientGroup.mk (a y)))
      (fun y => gramInv K ρ (QuotientGroup.mk (a y))) z)
    (hMC : ∀ u v, fderiv ℝ B x u v - fderiv ℝ B x v u = -Siu.br (B x u) (B x v))
    (hT : ∀ u v, Siu.T J B x u v = 0)
    (hcom : ∀ u v, Siu.br (B x u) (B x v) - Siu.br (B x (J u)) (B x (J v)) = 0 ∧
      Siu.br (B x u) (B x (J v)) + Siu.br (B x (J u)) (B x v) = 0) :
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
      (inducedFamily S G Y y (simpsonT G K X hsplit a x)) u v = 0 := by
  have hg := complexGroup_of_lie G
  have hy : HolAction G Y := holomorphic_action_charts G Y hol
  have ht := actionField_injective G Y hg hy hf
  have hα : ∀ᶠ z in 𝓝 x, ∀ v,
      (-2 : ℂ) • σ (localAlpha G K X hsplit a z v) = B z v := by
    filter_upwards [ha,he] with z hz hez v
    rw [hez]
    exact gram_localAlpha G K X hsplit hi ρ hu hρ σ hσ hz v
  obtain ⟨db,dt,h02,h11,h20,h⟩ := flat_pseudo_zero G K X hsplit S a x σ hfaith
    (representation_bracket G ρ σ hρ hσ) J hJ B hB hα hMC hT hcom
  exact ⟨localA_split G K X hsplit a x,
    fun u => fiberSimpson_iff G Y K X hsplit a x u ht,
    fun u => unitary_to_flat G Y K X hsplit a x u hg hy,
    h02,h11,h20,h,flat_pseudo_associated G K X hsplit S a x Y
      (holomorphic_product G) (holomorphic_action_ops G Y hol) db dt h⟩

end ComplexFiberBundle.Geometry.HarmonicMetrics
end
