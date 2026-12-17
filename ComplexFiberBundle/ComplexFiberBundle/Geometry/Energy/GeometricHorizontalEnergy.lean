import ComplexFiberBundle.Geometry.Energy.HorizontalEnergyMixedJets
import Mathlib.Analysis.SpecialFunctions.Exponential

noncomputable section
open Set Filter Complex
open scoped Topology ContDiff Manifold
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked
variable {P E S G ι κ η Z F : Type*}
  [TopologicalSpace P] [TopologicalSpace S] [Group G] [TopologicalSpace G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Z] [NormedSpace ℂ Z]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  {A : Atlas P E S G ι} {H : Charts G Z η} {e : η}
variable {κ₀ : Type*} {D : Charts S (Fin 2 → ℝ) κ₀}

open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open ComplexFiberBundle.Geometry.Energy.HiggsJets
open ComplexFiberBundle.Geometry.Energy.HiggsJets.QuadraticInvariant
open ComplexFiberBundle.Geometry.Energy.HiggsJets.QuadraticIntegral
open ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation.Mixed

variable {j : CurveAtlas S κ} [IsTopologicalGroup G]
  [FiniteDimensional ℂ Z] [T2Space S] [CompactSpace S]
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

def fiberRealSlope (pr : Principal A D H) (hc : ComplexSemisimple H e)
    (ξ : RealTangent j) (w : Fiber F A j.e H e) : ℝ :=
  (functional ξ (fiberQuadratic (j := j) pr hc w)).re

def fiberHorizontal10 (pr : Principal A D H) (hc : ComplexSemisimple H e)
    (ξ : RealTangent j) (w : Fiber F A j.e H e) : ℂ :=
  (1/2:ℂ) * ((fiberRealSlope pr hc ξ w : ℂ) - I * (fiberRealSlope pr hc (rotateBase ξ) w : ℂ))

theorem fiberRealSlope_eq (pr : Principal A D H) (hc : ComplexSemisimple H e)
    (ξ : RealTangent j) (w : Fiber F A j.e H e) :
    fiberRealSlope pr hc ξ w = 4 * (fiberHamiltonian pr hc ξ w).re :=
  ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation.quarter_re ξ _

theorem fiberHorizontal10_eq (pr : Principal A D H) (hc : ComplexSemisimple H e)
    (ξ : RealTangent j) (w : Fiber F A j.e H e) :
    fiberHorizontal10 pr hc ξ w = 2 * fiberHamiltonian pr hc ξ w := by
  rw [fiberHorizontal10,fiberRealSlope,fiberRealSlope,functional_rotate,fiberHamiltonian]
  change _ = 2 * ((1/4 : ℂ) * functional ξ (fiberQuadratic (j := j) pr hc w))
  generalize functional ξ (fiberQuadratic (j := j) pr hc w) = a
  apply Complex.ext <;> norm_num [Complex.div_re,Complex.div_im,mul_re,mul_im] <;> ring

theorem class_slopes (pr : Principal A D H) (hc : ComplexSemisimple H e)
    (w : Fiber F A j.e H e) :
    letI := hc.chartRing
    letI := hc.chartAlgebra
    ∃ r : Subtype (stablePair A j.e H e F), Quot.mk _ r = w.val ∧
      ∃ (l : CurveAtlas S (κ × ℂ)) (R : Refines j l Prod.fst)
        (U : FramedAtlas A l H r.val), ∀ (n : ℕ) (B : Module.Basis (Fin n) ℂ Z),
        let H₀ := U.asPair pr hc r.property.1 B
        ∀ ξ : RealTangent j,
          realSlope (R.tangent ξ) (Quot.mk _ (reference H₀)) = fiberRealSlope pr hc ξ w ∧
          horizontal10 (R.tangent ξ) (Quot.mk _ (reference H₀)) = fiberHorizontal10 pr hc ξ w := by
  let := hc.chartRing
  let := hc.chartAlgebra
  obtain ⟨r,hr,l,R,U,_⟩ := principalHiggsComparison (j := j) pr hc w
  refine ⟨r,hr,l,R,U,?_⟩
  intro n B H₀ ξ
  have h : phiMu (U.asPrincipal pr hc B) (R.tangent ξ) (Quot.mk _ (reference H₀)) =
      fiberHamiltonian pr hc ξ w := compare_hamiltonian (j := j) pr hc B w r hr R U ξ
  rw [realSlope_eq,horizontal10_eq,h,fiberRealSlope_eq,fiberHorizontal10_eq]
  exact ⟨rfl,rfl⟩

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked
end
