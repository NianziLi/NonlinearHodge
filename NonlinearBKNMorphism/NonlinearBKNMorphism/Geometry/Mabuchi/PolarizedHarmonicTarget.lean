import NonlinearBKNMorphism.Geometry.Mabuchi.IdentitySemisimpleBracket
import NonlinearBKNMorphism.Geometry.Mabuchi.TorusCentralQuotient
import NonlinearBKNMorphism.Geometry.Mabuchi.RemodelSemisimpleQuotient
import NonlinearBKNMorphism.Geometry.Mabuchi.OrbitCompactVelocity

noncomputable section
open Set Filter Topology ChartedSpace
open scoped Manifold ContDiff
open NonlinearHodge.PaperGeometry
open ComplexFiberBundle.Algebra.LieAlgebras
open NzLean.NonlinearHarmonicMetrics.CentralCompactImaginaryReturn
open NzLean.NonlinearHarmonicMetrics.Definition515
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open ComplexFiberBundle.Geometry.KahlerFibrations.ChernCircle
open ComplexFiberBundle.Geometry.KahlerFibrations.Matsushima

namespace ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6


/-- The torus presentation of a connected reductive group gives a
finite central quotient in the exponential and adjoint coordinates
used to define reductivity of a representation. -/
theorem intrinsicReductivity (G : ComplexManifold.{0}) [Group G.carrier]
    [LieGroup 𝓘(ℂ,G.model) ⊤ G.carrier] [ConnectedSpace G.carrier]
    (hG : IsReductiveComplexGroup G) : IsComplexReductive G.model G.carrier := by
  let _ : IsTopologicalGroup G.carrier := topologicalGroup_of_lieGroup 𝓘(ℂ,G.model) ∞
  obtain ⟨r,S,gs,ls,cs,h,q,hf,hz,hc⟩ := hG.1
  let _ : IsTopologicalGroup S.carrier := topologicalGroup_of_lieGroup 𝓘(ℂ,S.model) ∞
  exact remodelSemisimpleQuotient G S r q (identitySemisimpleBracket S h)
    (torusCentralQuotient G S r q hf hz hc)

variable {n : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y] [BorelSpace Y] [IsManifold 𝓘(ℂ,Coord n) ∞ Y] [CompactSpace Y] [T2Space Y]
  {ι : Type*} {L : LineAtlas n Y ι} {om : Forms n Y}
  {G : ComplexManifold.{0}} [Group G.carrier] [LieGroup 𝓘(ℂ,G.model) ⊤ G.carrier]

/-- Reductivity and the compact real form in the conventions for harmonic
targets. No hypothesis on the components of the full group is needed. -/
theorem polarizedHarmonicTarget
    (A : PolarizedAction L (complexFrame G)) (ho : Kahler om) (hL : InChernClass L om)
    (hc : ∃ r : ℝ, ∀ p : Patch n Y, ∀ x ∈ p.dom, CscK.scalar (om p) x = r) :
    letI : IsTopologicalGroup G.carrier := topologicalGroup_of_lieGroup 𝓘(ℂ,G.model) ∞
    let K := polarizedStabilizer A om
    IsComplexReductive G.model (identityManifold G).carrier ∧
      CompactRealFormVelocity (identityManifold G) (identityIntersection G K) ∧
      ConnectedSpace (identityIntersection G K) ∧
      ∀ k : K, k ∈ connectedComponent (1 : K) ↔
        (k : G.carrier) ∈ connectedComponent (1 : G.carrier) := by
  let _ : IsTopologicalGroup G.carrier := topologicalGroup_of_lieGroup 𝓘(ℂ,G.model) ∞
  obtain ⟨h,hk,_⟩ := polarizedIdentityRealForm A ho hL hc
  exact ⟨intrinsicReductivity (identityManifold G) h.1,
    orbitCompactVelocity (identityManifold G) _ h.2.2.1,h.2.2.2.1,hk⟩


end ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
end
