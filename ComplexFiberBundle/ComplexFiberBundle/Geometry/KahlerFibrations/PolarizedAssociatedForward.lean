import ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedHamiltonianFiber
import ComplexFiberBundle.Geometry.KahlerFibrations.ReductionHorizontalSpaces

noncomputable section
open Filter Set MeasureTheory
open scoped ContDiff Topology Manifold
open NonlinearHodge.PaperGeometry
open NzLean.RelativelyKahlerFibrations.Lemma426
open NzLean.RelativelyKahlerFibrations.Corollary427
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open ComplexFiberBundle.Geometry.KahlerFibrations.ChernCircle
open ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedKilling
open ComplexFiberBundle.Geometry.KahlerFibrations.Coupling
open ComplexFiberBundle.Geometry.KahlerFibrations.Matsushima
open ComplexFiberBundle.Geometry.KahlerFibrations.ComponentPrimitives (kahlerVolume)
open ComplexFiberBundle.Geometry.KahlerFibrations.Reduction
open ComplexFiberBundle.Geometry.ChernConnections.Assoc423 (realManifold)

namespace ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedDescent

set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

/-- The complex manifold in the given polarization coordinates. -/
abbrev fiberManifold (n : ℕ) (Y : Type) [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
    [IsManifold 𝓘(ℂ,Coord n) ⊤ Y] [T2Space Y] [SecondCountableTopology Y] :
    ComplexManifold.{0} where
  carrier := Y
  model := Coord n

variable {n : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y] [BorelSpace Y] [IsManifold 𝓘(ℂ,Coord n) ⊤ Y]
  [CompactSpace Y] [T2Space Y] [SecondCountableTopology Y]
  {ι : Type*} {L : LineAtlas n Y ι} {om : Forms n Y}
  {S P G X : ComplexManifold.{0}}
  [Group G.carrier] [LieGroup 𝓘(ℂ,G.model) ∞ G.carrier] [MulAction G.carrier Y]
  {K J D R : Type}
  [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]
  [Group J] [TopologicalSpace J] [SecondCountableTopology J]
  [ChartedSpace K J] [LieGroup 𝓘(ℝ,K) ∞ J]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [TopologicalSpace R] [ChartedSpace D R] [IsManifold 𝓘(ℝ,D) ∞ R]
  {π : PrincipalAtlas ℂ S.model G.model P.model S.carrier G.carrier P.carrier}

local notation "V₀" => Coord n
local notation "F" => fiberManifold n Y

/-- On the associated quotient, construct the normalized Hamiltonian
fiber and the canonical connection. The unique coupling form makes every
reduced frame a holomorphic isometry and has relatively holomorphic
orthogonal connection. Its restricted scalar is the given constant. -/
theorem polarizedForward
    (A : PolarizedAction L (complexFrame G)) (hact : ∀ g y, (A.act g).e y = g • y)
    (ho : Kahler om) (hL : InChernClass L om)
    (c : ℝ) (hc : ∀ b : Patch n Y, ∀ x ∈ b.dom, CscK.scalar (om b) x = c)
    (i : WeakReduction π J K D R) (hi : Function.Injective i.hom)
    (he : ∀ g, pull (A.act g) om = om ↔ ∃ k, i.hom k = g)
    (Q : AssociatedQuotient π V₀ X.model Y X.carrier) :
    ∃ (AK : PrincipalConnection i.bundle) (M : HamiltonianData (K := K) i.hom V₀ Y)
      (η : RelativeKahlerOn Q),
      Represents M.form om ∧
      (∀ y : Y, ∀ a : K, (∫ z in connectedComponent y, M.moment z a ∂kahlerVolume om) = 0) ∧
      HorizontalInIntersection i AK ∧
      PullsBack (Y := F) Q i AK M η.form ∧
      (∀ θ, PullsBack (Y := F) Q i AK M θ → θ = η.form) ∧
      FiberIsometries (Y := F) Q i M η.form n (fun _ => c) ∧
      (∀ (s : S.carrier) (p : P.carrier) (hp : π.proj p = s),
        letI : ChartedSpace V₀ {x : X.carrier // Q.f x = s} :=
          (frameHomeomorph (Y := F) Q p s hp).chartedSpace
        ScalarInCharts n (pullAlong V₀
          (Subtype.val : {x : X.carrier // Q.f x = s} → X.carrier) η.form) (fun _ => c)) ∧
      ∃ B : ∀ x : X.carrier, TangentSequence.HorizontalLift
          (E := X.model) (B := S.model) Q.f x,
        OrthogonalLift S X Q.f η.form B ∧ RelativelyHolomorphic S X Q.f B := by
  have : IsManifold 𝓘(ℝ,V₀) ∞ Y := realManifold F
  have hs := stabilizerSplit A ho hL ⟨c,hc⟩ i hi he
  obtain ⟨_,B,AK,hB,_,hker,_⟩ := i.horizontalConnection hs
  have h : HorizontalInIntersection i AK := by
    intro r v hv
    have h0 := hB r v
    rw [hv,map_zero] at h0
    exact ((hker r (i.di r v)).mp h0).2
  obtain ⟨M,hM,hn,hsc⟩ :=
    polarizedHamiltonianFiber i.hom i.homSmooth hi A hact he ho hL
  obtain ⟨η,hη,hu,hf,hB⟩ := couplingFiberIsometries (Y := F) Q i hs AK h M n
    (fun _ => c) ((hsc _).mpr hc)
  exact ⟨AK,M,η,hM,hn,h,hη,hu,hf,hf.cscK,hB⟩

end ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedDescent
end
