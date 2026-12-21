import NonlinearBKNMorphism.Geometry.HarmonicMetrics.MatrixCharacterDifferential
import NonlinearBKNMorphism.Geometry.HarmonicMetrics.CompactMatrixAverage
import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.Matrix.ToLin
import NonlinearBKNMorphism.Geometry.FlatBundles.HolomorphicMonodromy

noncomputable section

open Matrix
open scoped Manifold ContDiff Matrix.Norms.Frobenius
open NonlinearHodge.PaperGeometry
open NzLean.NonlinearHarmonicMetrics.CentralCompactImaginaryReturn

namespace ComplexFiberBundle.Geometry.HarmonicMetrics

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

local notation "RMat" n:max => Matrix (Fin n) (Fin n) ℂ
variable {n : ℕ}
local instance diffTopology : TopologicalSpace (RMat n) :=
  (inferInstance : NormedAddCommGroup (RMat n)).toUniformSpace.toTopologicalSpace
local instance diffModule : Module ℝ (RMat n) :=
  (inferInstance : NormedSpace ℝ (RMat n)).toModule
local instance diffCModule : Module ℂ (RMat n) :=
  (inferInstance : NormedSpace ℂ (RMat n)).toModule
local instance diffCharts : ChartedSpace (RMat n) (RMat n) := chartedSpaceSelf _

variable (G : ComplexManifold) [Group G.carrier]

/-- Left multiplication on the algebra containing the image gives a
matrix representation preserving the injectivity of the differential. -/
private theorem regularMatrixDifferential {V : Type*}
    [NormedRing V] [NormedAlgebra ℂ V] [FiniteDimensional ℂ V]
    (R : G.carrier →* V)
    (hR : ContMDiff 𝓘(ℂ,G.model) 𝓘(ℂ,V) ∞ (fun g => R g))
    (hi : Function.Injective (chartD G.model V (fun g => R g) 1)) :
    ∃ (n : ℕ) (A : G.carrier →* RMat n) (σ : G.model →L[ℂ] RMat n),
      ContMDiff 𝓘(ℂ,G.model) 𝓘(ℂ,RMat n) ∞ (fun g => A g) ∧
      HasMFDerivAt 𝓘(ℂ,G.model) 𝓘(ℂ,RMat n) (fun g => A g) (1 : G.carrier) σ ∧
      Function.Injective σ := by
  let n := Module.finrank ℂ V
  let e : Module.End ℂ V ≃ₐ[ℂ] RMat n :=
    LinearMap.toMatrixAlgEquiv (Module.finBasis ℂ V)
  let f : V →ₐ[ℂ] RMat n := e.toAlgHom.comp (Algebra.lmul ℂ V)
  let F : V →L[ℂ] RMat n := f.toLinearMap.toContinuousLinearMap
  let A : G.carrier →* RMat n := f.toMonoidHom.comp R
  have hF : Function.Injective F := e.injective.comp Algebra.lmul_injective
  have hf : ContMDiff 𝓘(ℂ,V) 𝓘(ℂ,RMat n) ∞ F := F.contDiff.contMDiff
  have df : HasMFDerivAt 𝓘(ℂ,V) 𝓘(ℂ,RMat n) F (R 1) F :=
    F.hasFDerivAt.hasMFDerivAt
  exact ⟨n,A,F.comp (chartD G.model V (fun g => R g) 1),hf.comp hR,
    df.comp (1 : G.carrier) ((hR 1).mdifferentiableAt (by simp)).hasMFDerivAt,
    hF.comp hi⟩

/-- The existence statement uses no linearity assumption on the reductive
group. Only injectivity at the level of the Lie algebra is asserted. -/
theorem reductiveMatrixDifferential [NormedSpace ℝ G.model] [IsScalarTower ℝ ℂ G.model]
    [LieGroup 𝓘(ℂ,G.model) ∞ G.carrier] [IsTopologicalGroup G.carrier]
    [ConnectedSpace G.carrier] (hG : IsComplexReductive G.model G.carrier) :
    ∃ (n : ℕ) (A : G.carrier →* RMat n) (σ : G.model →L[ℂ] RMat n),
      ContMDiff 𝓘(ℂ,G.model) 𝓘(ℂ,RMat n) ∞ (fun g => A g) ∧
      HasMFDerivAt 𝓘(ℂ,G.model) 𝓘(ℂ,RMat n) (fun g => A g) (1 : G.carrier) σ ∧
      Function.Injective σ := by
  obtain ⟨r,R,hR,hi⟩ := reductiveAlgebraDifferential hG
  exact regularMatrixDifferential G R hR hi

/-- Conjugation of a representation and its derivative by the same fixed
matrix. -/
theorem conjugateDifferential (A : G.carrier →* RMat n)
    (σ : G.model →L[ℂ] RMat n)
    (hA : ContMDiff 𝓘(ℂ,G.model) 𝓘(ℂ,RMat n) ∞ (fun g => A g))
    (hD : HasMFDerivAt 𝓘(ℂ,G.model) 𝓘(ℂ,RMat n) (fun g => A g) (1 : G.carrier) σ)
    (hi : Function.Injective σ) (P Q : RMat n) (hP : P * Q = 1) (hQ : Q * P = 1) :
    ∃ (A' : G.carrier →* RMat n) (σ' : G.model →L[ℂ] RMat n),
      ContMDiff 𝓘(ℂ,G.model) 𝓘(ℂ,RMat n) ∞ (fun g => A' g) ∧
      HasMFDerivAt 𝓘(ℂ,G.model) 𝓘(ℂ,RMat n) (fun g => A' g) (1 : G.carrier) σ' ∧
      Function.Injective σ' ∧ (∀ g, A' g = P * A g * Q) ∧ ∀ v, σ' v = P * σ v * Q := by
  let A' : G.carrier →* RMat n :=
    { toFun := fun g => P * A g * Q
      map_one' := by rw [map_one, mul_one, hP]
      map_mul' := fun g h => by
        rw [map_mul]
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc Q P, hQ, Matrix.one_mul] }
  let F := ((ContinuousLinearMap.mul ℂ (RMat n)).flip Q).comp
    (ContinuousLinearMap.mul ℂ (RMat n) P)
  have hf : ContMDiff 𝓘(ℂ,RMat n) 𝓘(ℂ,RMat n) ∞ F := F.contDiff.contMDiff
  have df : HasMFDerivAt 𝓘(ℂ,RMat n) 𝓘(ℂ,RMat n) F (A 1) F :=
    F.hasFDerivAt.hasMFDerivAt
  have hinj : Function.Injective F := by
    have he (x : RMat n) : Q * F x * P = x := by
      change Q * (P * x * Q) * P = x
      rw [← Matrix.mul_assoc Q, ← Matrix.mul_assoc Q, hQ, Matrix.one_mul,
        Matrix.mul_assoc, hQ, Matrix.mul_one]
    exact Function.LeftInverse.injective (g := fun x => Q * x * P) he
  exact ⟨A',F.comp σ,hf.comp hA,df.comp (1 : G.carrier) hD,hinj.comp hi,
    fun _ => rfl,fun _ => rfl⟩

variable [IsTopologicalGroup G.carrier]

/-- A change to an invariant positive form on any given compact subgroup
changes both the matrix representation and its differential by conjugation. -/
theorem unitaryChange (K : Subgroup G.carrier) (hK : IsCompact (K : Set G.carrier))
    (A : G.carrier →* RMat n) (σ : G.model →L[ℂ] RMat n)
    (hA : ContMDiff 𝓘(ℂ,G.model) 𝓘(ℂ,RMat n) ∞ (fun g => A g))
    (hD : HasMFDerivAt 𝓘(ℂ,G.model) 𝓘(ℂ,RMat n) (fun g => A g) (1 : G.carrier) σ)
    (hi : Function.Injective σ) :
    ∃ (A' : G.carrier →* RMat n) (σ' : G.model →L[ℂ] RMat n) (P Q : RMat n),
      ContMDiff 𝓘(ℂ,G.model) 𝓘(ℂ,RMat n) ∞ (fun g => A' g) ∧
      (∀ g ∈ K, (A' g)ᴴ = A' (g⁻¹)) ∧
      HasMFDerivAt 𝓘(ℂ,G.model) 𝓘(ℂ,RMat n) (fun g => A' g) (1 : G.carrier) σ' ∧
      Function.Injective σ' ∧ P * Q = 1 ∧ Q * P = 1 ∧
      (∀ g, A' g = P * A g * Q) ∧ ∀ v, σ' v = P * σ v * Q := by
  obtain ⟨B,hB⟩ := compactMatrixAverage K hK A hA.continuous
  obtain ⟨A',σ',hc,hd,hi',ha,hσ⟩ :=
    conjugateDifferential G A σ hA hD hi B.val (↑B⁻¹) B.val_inv B.inv_val
  refine ⟨A',σ',B.val,↑B⁻¹,hc,?_,hd,hi',B.val_inv,B.inv_val,ha,hσ⟩
  intro g hg
  rw [ha,ha]
  exact hB g hg

/-- A complex reductive group in the finite central quotient convention
admits a holomorphic matrix representation whose differential is injective
and whose restriction to the designated compact subgroup is unitary. -/
theorem unitaryDifferential [NormedSpace ℝ G.model] [IsScalarTower ℝ ℂ G.model]
    [LieGroup 𝓘(ℂ,G.model) ∞ G.carrier] [ConnectedSpace G.carrier]
    (hG : IsComplexReductive G.model G.carrier)
    (K : Subgroup G.carrier) (hK : IsCompact (K : Set G.carrier)) :
    ∃ (n : ℕ) (A : G.carrier →* RMat n) (σ : G.model →L[ℂ] RMat n),
      ContMDiff 𝓘(ℂ,G.model) 𝓘(ℂ,RMat n) ∞ (fun g => A g) ∧
      (∀ g ∈ K, (A g)ᴴ = A (g⁻¹)) ∧
      HasMFDerivAt 𝓘(ℂ,G.model) 𝓘(ℂ,RMat n) (fun g => A g) (1 : G.carrier) σ ∧
      Function.Injective σ := by
  obtain ⟨n,A,σ,hA,hD,hi⟩ := reductiveMatrixDifferential G hG
  obtain ⟨A',σ',_,_,hc,hu,hd,hi',_⟩ := unitaryChange G K hK A σ hA hD hi
  exact ⟨n,A',σ',hc,hu,hd,hi'⟩

end ComplexFiberBundle.Geometry.HarmonicMetrics
end