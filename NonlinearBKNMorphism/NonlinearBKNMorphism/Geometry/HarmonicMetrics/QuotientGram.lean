import NonlinearBKNMorphism.Analysis.HarmonicMaps.CartanFrameCoordinates
import NonlinearBKNMorphism.Geometry.HarmonicMetrics.MatrixReductionForm

noncomputable section

open Filter Matrix ChartedSpace IsManifold
open scoped Manifold ContDiff Topology ComplexOrder Matrix.Norms.Frobenius
open NzLean.Algebra.RealFormDifferentialExtension
open NzLean.Algebra.LocalHolomorphicIntegration
open ComplexFiberBundle.Algebra.LieGroups
open ComplexFiberBundle.Algebra.LieGroups.CentralExtension
open ComplexFiberBundle.Analysis.HarmonicMaps.CompactRealFormMetricDescent
open ComplexFiberBundle.Analysis.HarmonicMaps.CartanHorizontalCurvature
open ComplexFiberBundle.Analysis.HarmonicMaps.CartanGeometry

namespace ComplexFiberBundle.Geometry.HarmonicMetrics
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {n : ℕ} {G : Type*} [Group G] (K : Subgroup G)
    (ρ : G →* HMat n) (hu : ∀ k ∈ K, (ρ k)ᴴ = ρ (k⁻¹))

local instance gramTopology : TopologicalSpace (HMat n) :=
  (inferInstance : NormedAddCommGroup (HMat n)).toUniformSpace.toTopologicalSpace
local instance gramModule : Module ℝ (HMat n) :=
  (inferInstance : NormedSpace ℝ (HMat n)).toModule
local instance gramCModule : Module ℂ (HMat n) :=
  (inferInstance : NormedSpace ℂ (HMat n)).toModule
local instance gramCharts : ChartedSpace (HMat n) (HMat n) := chartedSpaceSelf _

local notation "pK" => (QuotientGroup.mk : G → G ⧸ K)

/-- The positive Hermitian matrix of a reduction in flat coordinates. -/
def gram (q : G ⧸ K) : HMat n := (ρ (q.out⁻¹))ᴴ * ρ (q.out⁻¹)

/-- Its inverse, expressed without any noncanonical matrix inverse. -/
def gramInv (q : G ⧸ K) : HMat n := ρ q.out * (ρ q.out)ᴴ

private lemma cancelR (a : HMat n) (g : G) : a * ρ g * ρ g⁻¹ = a := by
  rw [mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one]

private lemma cancelSt (a : HMat n) (g : G) : a * (ρ g)ᴴ * (ρ g⁻¹)ᴴ = a := by
  rw [mul_assoc, ← conjTranspose_mul, ← map_mul, inv_mul_cancel, map_one,
    conjTranspose_one, mul_one]

include hu in
theorem gram_mk (g : G) : gram K ρ (pK g) = (ρ g⁻¹)ᴴ * ρ g⁻¹ := by
  have hk : g⁻¹ * (pK g).out ∈ K := QuotientGroup.eq.mp (Quotient.out_eq _).symm
  let k := g⁻¹ * (pK g).out
  have h : (pK g).out = g * k := (mul_inv_cancel_left g _).symm
  unfold gram
  rw [h, _root_.mul_inv_rev, map_mul, conjTranspose_mul, hu k⁻¹ (K.inv_mem hk),
    inv_inv, ← mul_assoc, cancelR]

include hu in
theorem gramInv_mk (g : G) : gramInv K ρ (pK g) = ρ g * (ρ g)ᴴ := by
  have hk : g⁻¹ * (pK g).out ∈ K := QuotientGroup.eq.mp (Quotient.out_eq _).symm
  let k := g⁻¹ * (pK g).out
  have h : (pK g).out = g * k := (mul_inv_cancel_left g _).symm
  unfold gramInv
  rw [h, map_mul, conjTranspose_mul, hu k hk, ← mul_assoc, cancelR]

theorem gram_posDef (q : G ⧸ K) : (gram K ρ q).PosDef :=
  PosDef.conjTranspose_mul_self _ (mulVec_injective_of_isUnit ((Group.isUnit _).map ρ))

theorem gram_mul_inv (q : G ⧸ K) : gram K ρ q * gramInv K ρ q = 1 := by
  unfold gram gramInv
  rw [← mul_assoc, mul_assoc _ (ρ _) (ρ _), ← map_mul, inv_mul_cancel, map_one,
    mul_one, ← conjTranspose_mul, ← map_mul, mul_inv_cancel, map_one, conjTranspose_one]

theorem gramInv_mul (q : G ⧸ K) : gramInv K ρ q * gram K ρ q = 1 := by
  unfold gram gramInv
  rw [← mul_assoc, cancelSt, ← map_mul, mul_inv_cancel, map_one]

include hu in
theorem gram_equivariant (g : G) (q : G ⧸ K) :
    gram K ρ (g • q) = (ρ g⁻¹)ᴴ * gram K ρ q * ρ g⁻¹ := by
  obtain ⟨b,rfl⟩ := QuotientGroup.mk_surjective q
  change gram K ρ (pK (g * b)) = _
  rw [gram_mk K ρ hu, gram_mk K ρ hu, _root_.mul_inv_rev, map_mul, conjTranspose_mul]
  simp only [mul_assoc]

include hu in
theorem gramInv_equivariant (g : G) (q : G ⧸ K) :
    gramInv K ρ (g • q) = ρ g * gramInv K ρ q * (ρ g)ᴴ := by
  obtain ⟨b,rfl⟩ := QuotientGroup.mk_surjective q
  change gramInv K ρ (pK (g * b)) = _
  rw [gramInv_mk K ρ hu, gramInv_mk K ρ hu, map_mul, conjTranspose_mul]
  simp only [mul_assoc]

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] [TopologicalSpace G] [ChartedSpace E G]
    [LieGroup 𝓘(ℂ,E) ∞ G]
    (hρ : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,HMat n) ∞ (fun g => ρ g))
    (σ : E →L[ℂ] HMat n)
    (hσ : HasMFDerivAt 𝓘(ℂ,E) 𝓘(ℂ,HMat n) (fun g => ρ g) (1 : G) σ)

local notation "u₀" => unitCoord E G

omit [LieGroup 𝓘(ℂ,E) ∞ G] in
include hσ in
theorem repDerivative :
    HasFDerivAt (fun z => ρ ((chartAt E (1 : G)).symm z)) (σ.restrictScalars ℝ) u₀ := by
  have h := hσ.2.hasFDerivAt (by
    refine Filter.mem_of_superset Filter.univ_mem ?_
    intro z _
    exact ⟨z,rfl⟩)
  exact h.restrictScalars ℝ


end ComplexFiberBundle.Geometry.HarmonicMetrics
