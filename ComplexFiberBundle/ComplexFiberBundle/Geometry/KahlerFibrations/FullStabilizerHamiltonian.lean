import ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedLieTransitions
import ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedAssociatedForward

noncomputable section
open Filter Set Topology
open scoped Manifold ContDiff
open NonlinearHodge.PaperGeometry
open NzLean.RelativelyKahlerFibrations.Lemma426
namespace ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

open MeasureTheory
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open ComplexFiberBundle.Geometry.KahlerFibrations.ChernCircle
open ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedKilling
open ComplexFiberBundle.Geometry.KahlerFibrations.Matsushima
open ComplexFiberBundle.Geometry.KahlerFibrations.Coupling
open ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedDescent
open ComplexFiberBundle.Geometry.KahlerFibrations.ComponentPrimitives (kahlerVolume)
open ComplexFiberBundle.Geometry.ChernConnections.Assoc423 (realManifold)

variable {n : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y] [BorelSpace Y] [IsManifold 𝓘(ℂ,Coord n) ⊤ Y]
  [CompactSpace Y] [T2Space Y]
  {ι : Type*} {L : LineAtlas n Y ι} {om : Forms n Y}
  {G : ComplexManifold.{0}} [Group G.carrier] [LieGroup 𝓘(ℂ,G.model) ⊤ G.carrier]

/-- Example 4.28, line 1808. No principal bundle, choice of Lie structure
on the stabilizer, connectedness, moment map or reduction is input. -/
theorem fullStabilizerHamiltonian
    (A : PolarizedAction L (complexFrame G)) (ho : Kahler om) (hL : InChernClass L om)
    (hc : ∃ s : ℝ, ∀ c : Patch n Y, ∀ x ∈ c.dom, CscK.scalar (om c) x = s) :
    let K := polarizedStabilizer A om
    letI : MulAction G.carrier Y :=
      { smul := fun g y => (A.act g).e y, one_smul := A.one, mul_smul := A.mul }
    IsCompact (K : Set G.carrier) ∧
    ∃ (D : Submodule ℝ G.model) (_ : ChartedSpace D K) (_ : LieGroup 𝓘(ℝ,D) ∞ K),
      ContMDiff 𝓘(ℝ,D) 𝓘(ℝ,G.model) ∞ K.subtype ∧
      Function.Bijective (fun z : D × D =>
        tangentD ℝ D G.model (fun j => K.subtype j) 1 z.1 +
        Complex.I • tangentD ℝ D G.model (fun j => K.subtype j) 1 z.2) ∧
      ∃ M : HamiltonianData (K := D) K.subtype (Coord n) Y,
        Represents M.form om ∧
        (∀ y : Y, ∀ a : D, (∫ z in connectedComponent y, M.moment z a ∂kahlerVolume om) = 0) ∧
        (∀ (k : K) (y : Y) (ξ : D),
          M.moment ((A.act k.val).e y) ξ =
            M.moment y (tangentD ℝ D D (fun h : K => k⁻¹ * h * k) 1 ξ)) ∧
        ∀ (y : Y) (ξ : D) (w : Coord n),
          tangentD ℝ (Coord n) ℝ (fun z => M.moment z ξ) y w =
            M.form y (tangentD ℝ D (Coord n) (fun k : K => (A.act k.val).e y) 1 ξ) w := by
  let : MulAction G.carrier Y :=
    { smul := fun g y => (A.act g).e y, one_smul := A.one, mul_smul := A.mul }
  let K := polarizedStabilizer A om
  let : FiniteDimensional ℝ G.model := FiniteDimensional.trans ℝ ℂ _
  let : SecondCountableTopology Y := ChartedSpace.secondCountable_of_sigmaCompact (Coord n) Y
  let : IsManifold 𝓘(ℝ,Coord n) ∞ Y := realManifold (fiberManifold n Y)
  let : IsTopologicalGroup G.carrier := topologicalGroup_of_lieGroup 𝓘(ℂ,G.model) ∞
  let : SecondCountableTopology K := (show SecondCountableTopology ↥(K : Set G.carrier) from
    inferInstance)
  obtain ⟨hK,D,e,l,hi,_⟩ := metricStabilizerLie A ho hL hc
  let : IsTopologicalGroup K := topologicalGroup_of_lieGroup 𝓘(ℝ,D) ∞
  have he (g : G.carrier) : pull (A.act g) om = om ↔ ∃ k : K, K.subtype k = g :=
    ⟨fun h => ⟨⟨g,h⟩,rfl⟩,by rintro ⟨k,rfl⟩; exact k.property⟩
  let B := A.compactAction K.subtype hi K.subtype_injective he
  have split := action_split_continuous (G := G) ho hL K.subtype A.rho A.injective B
    (B.continuous_from_slice (CompactAction.real_pt_continuous (K := D) (J := K)) B.transversal)
    (A.orbit_transport ho hL hc)
  obtain ⟨M,hM,hn,_⟩ := polarizedHamiltonianFiber K.subtype hi K.subtype_injective A
    (fun _ _ => rfl) he ho hL
  exact ⟨hK,D,e,l,hi,split,M,hM,hn,M.equivariant,M.hamiltonian⟩

end ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
end
