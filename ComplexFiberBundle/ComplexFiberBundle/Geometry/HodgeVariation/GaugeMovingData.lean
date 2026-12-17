import Mathlib
import ComplexFiberBundle.Geometry.HodgeVariation.AdjointIntertwiner
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
open LieAlgebra
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift.HiggsData
open ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault
namespace ComplexFiberBundle.Geometry.HodgeVariation.GaugeIso

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {X ι L E : Type*} [TopologicalSpace X]
    [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {j : CurveAtlas X ι} {J : AdjointFrames j L} {P : HiggsData J}

/-- Read an adjoint matrix in a fixed normed model of the Lie algebra. -/
def readMap (e : L ≃ₗ[ℂ] E) (A : L →ₗ[ℂ] L) : E →L[ℂ] E :=
  (e.toLinearMap.comp (A.comp e.symm.toLinearMap)).toContinuousLinearMap

def writeMap (e : L ≃ₗ[ℂ] E) (a : E →L[ℂ] E) : L →ₗ[ℂ] L :=
  e.symm.toLinearMap.comp (a.toLinearMap.comp e.toLinearMap)

omit [FiniteDimensional ℂ L] in
@[simp] theorem readMap_apply (e : L ≃ₗ[ℂ] E) (A : L →ₗ[ℂ] L) (v : E) :
    readMap e A v = e (A (e.symm v)) := rfl

omit [FiniteDimensional ℂ L] [FiniteDimensional ℂ E] in
@[simp] theorem writeMap_apply (e : L ≃ₗ[ℂ] E) (a : E →L[ℂ] E) (u : L) :
    writeMap e a u = e.symm (a (e u)) := rfl

omit [FiniteDimensional ℂ L] in
@[simp] theorem read_write (e : L ≃ₗ[ℂ] E) (a : E →L[ℂ] E) :
    readMap e (writeMap e a) = a := by ext; simp

omit [FiniteDimensional ℂ L] in
@[simp] theorem write_read (e : L ≃ₗ[ℂ] E) (A : L →ₗ[ℂ] L) :
    writeMap e (readMap e A) = A := by ext; simp

/-- The moving local equations. The two frame changes refer to the
source and target families, whose common central frame change is J.g. -/
structure MovingAdjoint (e : L ≃ₗ[ℂ] E) (P : HiggsData J)
    (A : ℕ → ι → ℂ → L →ₗ[ℂ] L) : Prop where
  hol : ∀ i z, z ∈ (j.e i).target → ∀ᶠ p : ℕ × ℂ in atTop ×ˢ 𝓝 z,
    DifferentiableAt ℂ (fun y => readMap e (A p.1 i y)) p.2
  glue : ∀ i k x, x ∈ (j.e i).source → x ∈ (j.e k).source →
    ∃ (φ : ℕ × ℂ → ℂ) (T S : ℕ × ℂ → E →L[ℂ] E),
      Tendsto φ (atTop ×ˢ 𝓝 (j.e i x)) (𝓝 (j.e k x)) ∧
      Tendsto T (atTop ×ˢ 𝓝 (j.e i x)) (𝓝 (readMap e (J.g i k x).toLinearMap)) ∧
      Tendsto S (atTop ×ˢ 𝓝 (j.e i x)) (𝓝 (readMap e (J.g i k x).symm.toLinearMap)) ∧
      ∀ᶠ p in atTop ×ˢ 𝓝 (j.e i x),
        readMap e (A p.1 i p.2) = (T p).comp ((readMap e (A p.1 k (φ p))).comp (S p))
  higgs : ∀ i z, z ∈ (j.e i).target →
    ∃ (u v : ℕ → L),
      Tendsto (fun n => e (u n)) atTop (𝓝 (e (higgsPart P i z))) ∧
      Tendsto (fun n => e (v n)) atTop (𝓝 (e (higgsPart P i z))) ∧
      ∀ᶠ n in atTop, ∀ w, A n i z ⁅u n,w⁆ = ⁅v n,A n i z w⁆

end ComplexFiberBundle.Geometry.HodgeVariation.GaugeIso
end
