import ComplexFiberBundle.Geometry.Energy.GeometricEnergyMixedDerivative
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

variable [ConnectedSpace S] {Q : Parameter} {γ : ℂ → Q.Pts} {t : ℂ}

theorem mixedOnGeometricFamilies (pr : Principal A D H) (hc : ComplexSemisimple H e)
    (w : Q.Pts → Fiber F A j.e H e)
    (hw : fixed F A j.e H e Q w)
    (hγ : DifferentiableAt ℂ (fun s => (γ s).val) t)
    (hx : Good F A j.e H e (w (γ t))) :
    ∃! q : quadratic j, IsFrameVariation (j := j) hc w γ t q ∧
      (∀ ξ : RealTangent j,
        HasDerivAt (fun s => fiberHorizontal10 pr hc ξ (w (γ s))) (functional ξ q) t) ∧
      ∀ B : GeometricChart (fixed F A j.e H e), w (γ t) ∈ Set.range B.c →
        (∃ b : ℂ → B.D.Pts, ∀ᶠ s in 𝓝 t, B.c (b s) = w (γ s)) ∧
        ∀ b : ℂ → B.D.Pts, (∀ᶠ s in 𝓝 t, B.c (b s) = w (γ s)) →
          let v := deriv (fun s => (b s).val) t
          DifferentiableAt ℂ (fun s => (b s).val) t ∧
          dQuadratic (j := j) pr hc B (b t) v = (2 : ℂ) • q ∧
          ∀ ξ : RealTangent j,
            fderiv ℂ (chartPull B (fiberHorizontal10 pr hc ξ)) (b t).val v =
              functional ξ q := by
  obtain ⟨q,⟨hq,hd,ht⟩,_⟩ := geometric_family_derivative (j := j) pr hc w hw hγ hx
  refine ⟨q,⟨hq,?_,?_⟩,fun q' hq' =>
    frameVariation_unique (j := j) (hc := hc) hw hq'.1 hq⟩
  · intro ξ
    simp_rw [fiberHorizontal10_eq]
    refine ((hd ξ).const_mul 2).congr_deriv ?_
    ring
  · intro B hB
    refine ⟨(ht B hB).1,?_⟩
    intro b hb
    obtain ⟨h1,h2,_⟩ := (ht B hB).2 b hb
    refine ⟨h1,h2,?_⟩
    intro ξ
    rw [geometric_mixed_value,h2,map_smul,smul_eq_mul]
    ring

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked
end
