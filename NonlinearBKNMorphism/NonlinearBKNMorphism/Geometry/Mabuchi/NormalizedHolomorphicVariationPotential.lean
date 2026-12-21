import NonlinearBKNMorphism.Geometry.Mabuchi.WeakPotentialLimit
import NonlinearBKNMorphism.Geometry.Mabuchi.IdentifyDdcPotential
import NonlinearBKNMorphism.Geometry.Mabuchi.RealizedCovectorCompatibility
import NonlinearBKNMorphism.Geometry.Mabuchi.GlueScalarRepresentatives
import NonlinearBKNMorphism.Geometry.Mabuchi.OrthogonalResidualPrimitive
import NonlinearBKNMorphism.Geometry.KahlerFibrations.WeakExactPrimitiveVanishing

noncomputable section
open Filter MeasureTheory
open scoped ContDiff Manifold Topology
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.KahlerFibrations.ComponentPrimitives
open ComplexFiberBundle.Geometry.KahlerFibrations.WeakPrimitive.Distributional
open ComplexFiberBundle.Geometry.Mabuchi.LocalPoisson
namespace ComplexFiberBundle.Geometry.Mabuchi.HolomorphicVariation

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y] [MeasurableSpace Y]
variable [BorelSpace Y] [IsManifold 𝓘(ℂ, Coord n) ∞ Y] [CompactSpace Y] [T2Space Y]
variable {A : Forms n Y}

/-- The infinitesimal action of real holomorphic fields admits a
real-linear choice of potentials, normalized on every component. -/
theorem normalizedHolomorphicVariationPotential (hA : Kahler A) :
    ∃ P : holomorphicFields n Y →ₗ[ℝ] smoothFunctions n Y, ∀ V,
      (∀ (c : Patch n Y) z, z ∈ c.dom → ∀ a b, ddc (P V).val c z a b =
        lieTwo (A c) (V.val c) z a b) ∧
      ∀ x, (∫ y in connectedComponent x, (P V).val y ∂kahlerVolume A) = 0 := by
  apply normalized_of_range hA
  intro V
  obtain ⟨u,β,hc,hr,hw,ht⟩ := distributionalDefect hA V
  have hj : TypeOneOne β :=
    fun c ψ hψ a b => (ht c ψ hψ.1 hψ.2.1 hψ.2.2 a b).1
  have hz : Closed β :=
    weakExactPrimitiveClosed hA (hr.compatible hA)
      (fun c _ K hk hi => hr.memLp c K hk hi)
      (primitive_of_realizes hA V hr hw) hj
  obtain ⟨f,hf⟩ := weakPotentialLimit hA V u hc (by
    intro c ψ hψ hk hs a b
    have he : weakExterior (β c) a b ψ = 0 := hz c ψ ⟨hψ,hk,hs⟩ a b
    exact he ▸ (ht c ψ hψ hk hs a b).2)
  obtain ⟨g,hg⟩ := glueScalarRepresentatives (n := n) f
    (fun c d _ h => ae_changeParam c d h)
    (fun c _ hp => chartTraceRegularity hA V c f (hf c).1 (hf c).2 hp)
  refine ⟨g,?_⟩
  funext c z a b
  change ddc g.val c z.val a b = exteriorOne (insertion A V c) z.val a b
  rw [← lie_formula hA V c z.val z.property a b]
  exact ddc_of_weak_representative hA V c f (hf c).1 (hf c).2 g (hg c) _ z.property a b

end ComplexFiberBundle.Geometry.Mabuchi.HolomorphicVariation
end
