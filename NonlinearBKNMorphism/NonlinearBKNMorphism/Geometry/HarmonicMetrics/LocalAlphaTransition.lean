import NonlinearBKNMorphism.Geometry.HarmonicMetrics.GramLocalAlpha
import NonlinearBKNMorphism.Geometry.HarmonicMetrics.UnitaryDifferential

/-! On a flat overlap, any two unitary lifts of the same reduction
need only agree in the quotient. Their self-adjoint fields therefore
transform by the constant adjoint action, with the chart derivative
on the input. -/

noncomputable section
open Filter NonlinearHodge.PaperGeometry
open scoped Manifold Topology ContDiff Matrix Matrix.Norms.Frobenius
open NzLean.NonlinearHarmonicMetrics.CentralCompactImaginaryReturn
open NzLean.Algebra.RealFormDifferentialExtension

namespace ComplexFiberBundle.Geometry.HarmonicMetrics

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

universe u
local instance trTopology {r : ℕ} : TopologicalSpace (HMat r) := gramTopology
local instance trModule {r : ℕ} : Module ℝ (HMat r) := gramModule
local instance trCModule {r : ℕ} : Module ℂ (HMat r) := gramCModule
local instance trCharts {r : ℕ} : ChartedSpace (HMat r) (HMat r) := gramCharts

theorem localAlpha_transition
    (G : ComplexManifold.{u}) [NormedSpace ℝ G.model] [IsScalarTower ℝ ℂ G.model]
    [FiniteDimensional ℂ G.model] [Group G.carrier] [LieGroup 𝓘(ℂ,G.model) ∞ G.carrier]
    [IsTopologicalGroup G.carrier] [ConnectedSpace G.carrier]
    (K : Subgroup G.carrier) (X : Submodule ℝ G.model)
    [ChartedSpace X K] [LieGroup 𝓘(ℝ,X) ∞ K]
    (hsplit : Function.Bijective (fun z : X × X =>
      differential X G.model K.subtype z.1 + Complex.I • differential X G.model K.subtype z.2))
    (hi : ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,G.model) ∞ K.subtype)
    (hG : IsComplexReductive G.model G.carrier) (hK : IsCompact (K : Set G.carrier))
    {E E' : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {u : E' → E} {a : E → G.carrier} {b : E' → G.carrier} {x : E'}
    (g : G.carrier) (du : DifferentiableAt ℝ u x)
    (ha : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,G.model) ∞ a (u x))
    (hb : ContMDiffAt 𝓘(ℝ,E') 𝓘(ℝ,G.model) ∞ b x)
    (he : ∀ᶠ y in 𝓝 x, (QuotientGroup.mk (b y) : G.carrier ⧸ K) =
      QuotientGroup.mk (g * a (u y))) (v : E') :
    localAlpha G K X hsplit b x v =
      localAd G g (localAlpha G K X hsplit a (u x) (fderiv ℝ u x v)) := by
  obtain ⟨r,ρ,σ,hρ,hu,hσ,hinj⟩ := unitaryDifferential G hG K hK
  let A := fun z => gram K ρ (QuotientGroup.mk (a z))
  let T := fun z => gramInv K ρ (QuotientGroup.mk (a z))
  let H := fun z => gram K ρ (QuotientGroup.mk (b z))
  let R := fun z => gramInv K ρ (QuotientGroup.mk (b z))
  have dA : DifferentiableAt ℝ A (u x) := by
    have hd : ContDiffAt ℝ ∞ (fun z => ρ (a z)⁻¹) (u x) :=
      ((repRealInvSmooth ρ G.model hρ _).comp (u x) ha).contDiffAt
    have h : A = fun z => (ρ (a z)⁻¹)ᴴ * ρ (a z)⁻¹ :=
      funext fun z => gram_mk K ρ hu (a z)
    rw [h]
    exact ((starDiff hd).mul hd).differentiableAt (by simp)
  have hH : ∀ᶠ y in 𝓝 x, H y = (ρ g⁻¹)ᴴ * A (u y) * ρ g⁻¹ := by
    filter_upwards [he] with y hy
    unfold H A
    rw [hy]
    exact gram_equivariant K ρ hu g (QuotientGroup.mk (a (u y)))
  have hh := reductionForm_frame (A := A) (T := T) (H' := H) (R' := R) du dA
    (gram_mul_inv K ρ _) (gram_mul_inv K ρ _) (ρ g⁻¹) (ρ g)
    (by rw [← map_mul,inv_mul_cancel,map_one]) hH v
  unfold A T H R at hh
  rw [← gram_localAlpha G K X hsplit hi ρ hu hρ σ hσ hb,
    ← gram_localAlpha G K X hsplit hi ρ hu hρ σ hσ ha,
    mul_smul_comm,smul_mul_assoc] at hh
  apply hinj
  rw [representation_localAd G ρ σ hσ]
  have hn : (-2 : ℂ) ≠ 0 := by norm_num
  simpa only [inv_smul_smul₀ hn] using congrArg (fun Z : HMat r => ((-2:ℂ)⁻¹) • Z) hh

end ComplexFiberBundle.Geometry.HarmonicMetrics
end
