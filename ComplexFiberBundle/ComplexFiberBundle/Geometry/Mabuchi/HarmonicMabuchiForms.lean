import ComplexFiberBundle.Geometry.Mabuchi.GlobalMabuchiFamily
import ComplexFiberBundle.Geometry.Mabuchi.AlbaneseGlobalHarmonicForm
import ComplexFiberBundle.Geometry.Mabuchi.AlbaneseGeodesicOrbit

noncomputable section
open Set Filter Topology ChartedSpace
open scoped Manifold ContDiff
open NonlinearHodge.PaperGeometry NonlinearHodge.PaperGeometry.Suspension
open NonlinearHodge.PaperGeometry.RelativeSymplectic (Form)
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.ConnectedActionPreservesKahlerClass (HolomorphicAction IsKahler)
open NzLean.NonlinearHarmonicMetrics.Lemma511 (FlatTotal xRep pRep PrincipalTotal evaluateP)
open NzLean.NonlinearHarmonicMetrics.SmoothHomotopyPrimitive (pullTwo)
open NzLean.NonlinearHarmonicMetrics.FlatFrameSmoothnessCriterion
  (fiberCoordinates SmoothVertical flatForm principalForm)
open NzLean.NonlinearHarmonicMetrics.Corollary513 (metricStabilizer MetricInFrames)
open NzLean.NonlinearHarmonicMetrics.Definition515
open NzLean.NonlinearHarmonicMetrics.CentralCompactImaginaryReturn
open ComplexFiberBundle.Algebra.LieGroups
open ComplexFiberBundle.Analysis.HarmonicMaps
open ComplexFiberBundle.Algebra.LieGroups.FixedClassLift
open CompactRealFormMetricDescent CartanGeometry HeatFlow HeatFlow.Parabolic
open ComplexFiberBundle.Geometry.KahlerFibrations.ChernCircle
open ComplexFiberBundle.Geometry.KahlerFibrations.Matsushima
open ComplexFiberBundle.Geometry.KahlerFibrations.Coupling
open ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedDescent
open NzLean.RelativelyKahlerFibrations.Lemma426
open NzLean.RelativelyKahlerFibrations.Corollary427
open ComplexFiberBundle.Geometry.KahlerFibrations.Reduction

open ComplexFiberBundle.Geometry.Mabuchi
open Orbit Orbit.LieChart GeodesicTrace InducedOrbit IntegralTransport PotentialConnection
open ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
open NzLean.NonlinearHarmonicMetrics.Corollary513 (fiberwiseKahlerOrbitEquivalence)
open private realLie from ComplexFiberBundle.Geometry.Mabuchi.ClosedPolarizedAction

namespace ComplexFiberBundle.Geometry.Mabuchi.HarmonicOrbit

set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {n : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y] [BorelSpace Y] [IsManifold 𝓘(ℂ,Coord n) ⊤ Y]
  [T2Space Y] [SecondCountableTopology Y]
  {om : Forms n Y}
  {G : ComplexManifold.{0}} [Group G.carrier] [IsTopologicalGroup G.carrier]
  [LieGroup 𝓘(ℂ,G.model) ⊤ G.carrier]
  {ι : Type*} {L : LineAtlas n Y ι}

local notation "V" => Coord n
local notation "F" => fiberManifold n Y

variable [CompactSpace Y] [ConnectedSpace Y]
  (S : ComplexManifold.{0}) [ConnectedSpace S.carrier] [CompactSpace S.carrier]
  (s₀ : S.carrier) {D : Type} [TopologicalSpace D] [SimplyConnectedSpace D]
  [MulAction (FundamentalGroup S.carrier s₀) D]
  [ContinuousConstSMul (FundamentalGroup S.carrier s₀) D]
  (π : D → S.carrier) (cover : IsCoveringMap π ∧ Function.Surjective π)
  (deck :
    ((∀ (γ : FundamentalGroup S.carrier s₀) (d : D), π (γ • d) = π d) ∧
      (∀ a b : D, π b = π a → ∃! γ : FundamentalGroup S.carrier s₀, γ • a = b)) ∧
    (∃ d₀ : D, π d₀ = s₀ ∧
      ∀ (c : Path s₀ s₀) (d : D),
        (∃ l : Path d₀ d, ∀ t, π (l t) = c t) ↔
          d = (FundamentalGroup.fromPath (X := S.carrier) (x := s₀) ⟦c⟧)⁻¹ • d₀))
  (ωS : {w : S.carrier → Form S.model // IsKahler w})

local notation "Γ" => FundamentalGroup (ComplexManifold.carrier S) s₀
local notation "H₀" => identityManifold G

/-- For the polarized identity group a reductive monodromy gives a
global relatively holomorphic cscK form with harmonic restriction in
the ambient Mabuchi space. -/
theorem polarizedMabuchiEquation (A : PolarizedAction L (complexFrame G))
    (ho : Kahler om) (hL : InChernClass L om)
    (r : ℝ) (hc : ∀ c : Patch n Y, ∀ x ∈ c.dom, ComplexFiberBundle.Geometry.KahlerFibrations.CscK.scalar (om c) x = r)
    (ρ : Γ →* (H₀).carrier)
    (red :
      let hG := (polarizedHarmonicTarget A ho hL ⟨r,hc⟩).1
      ReductiveLieSubgroup (cartanExpChart hG).choose
        (groupZariskiClosure (cartanExpChart hG).choose (Set.range ρ))) :
    letI := identityAction A
    letI := identityFaithful A
    letI : IsScalarTower ℝ ℂ (H₀).model := inferInstanceAs (IsScalarTower ℝ ℂ G.model)
    ∃ θ : {w : Y → Form V // IsKahler w},
      Represents θ.val om ∧
      metricStabilizer (identityHolomorphic A) θ.val =
        identityIntersection G (polarizedStabilizer A om) ∧
      GlobalMabuchiFamily S s₀ π cover deck ωS (H₀) (identityHolomorphic A) (identityJoint A)
        ρ θ om r := by
  let _ := identityAction A
  let _ := identityFaithful A
  let _ : LieGroup 𝓘(ℝ,G.model) ∞ (identityManifold G).carrier := realLie (identityManifold G)
  let _ : FiniteDimensional ℝ G.model := FiniteDimensional.trans ℝ ℂ G.model
  obtain ⟨θ,hθ,hs,hf⟩ := polarizedGlobalHarmonicForm S s₀ π cover deck ωS A ho hL r hc ρ red
  obtain ⟨P,hp,hp',W,hb,hk,hW⟩ := holomorphicPolarizedChart A ho hL ⟨r,hc⟩
  obtain ⟨D⟩ := exponential_nonempty P
  have hlift (g) : ∃ B, HolLift L (W.back g) B := by rw [hb]; exact A.lift _
  obtain ⟨M⟩ := polarizedOrbitMoments A ho hL W hlift D
  have R : P.RealForm (W.stabilizer om) :=
    orbitRealForm (identityManifold G) _ hW.2.1.1 hW.2.2.1 P hp hp'
  have hG := polarizedHarmonicTarget A ho hL ⟨r,hc⟩
  refine ⟨θ,hθ,hs,global_of_geodesic S s₀ π cover deck ωS (identityHolomorphic A)
    (identityJoint A) ρ θ r ho hθ hG.1 ?_ P hp hp' W ?_ (hs.trans hk.symm)
    R (geodesicAndHarmonic W ho R M) hf⟩
  · rw [hs];exact hG.2.1
  · intro g y
    rw [hb]
    rfl

open ComplexFiberBundle.Geometry.Mabuchi.Albanese
variable {E T : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace T]
  [T2Space T] {a : AlbaneseMap n Y E T}

/-- For a general cscK fiber take the identity component of the
Albanese kernel. Its reductivity and the compact real form follow from
the cscK metric. The global form and the ambient equation refer to the
same vertical tensor in all flat frames. -/
theorem albaneseMabuchiEquation (A : KernelGroup a G) (ho : Kahler om)
    (r : ℝ) (hc : ∀ c : Patch n Y, ∀ x ∈ c.dom, ComplexFiberBundle.Geometry.KahlerFibrations.CscK.scalar (om c) x = r)
    (ρ : Γ →* G.carrier)
    (red :

      letI := A.connected
      let hG := (albaneseReductivity A ho ⟨r,hc⟩).2.1
      ReductiveLieSubgroup (cartanExpChart hG).choose
        (groupZariskiClosure (cartanExpChart hG).choose (Set.range ρ))) :

    letI := A.connected
    letI := kernelAction A.action
    letI := kernelFaithful A.action
    ∃ θ : {w : Y → Form V // IsKahler w},
      Represents θ.val om ∧
      metricStabilizer (kernelHolomorphic A.action) θ.val =
        stabilizer A.action om ∧
      GlobalMabuchiFamily S s₀ π cover deck ωS G (kernelHolomorphic A.action) (kernelJoint A.action)
        ρ θ om r := by
  let _ := A.connected
  let _ := kernelAction A.action
  let _ := kernelFaithful A.action
  let _ : LieGroup 𝓘(ℝ,G.model) ∞ G.carrier := realLie G
  let _ : FiniteDimensional ℝ G.model := FiniteDimensional.trans ℝ ℂ G.model
  obtain ⟨θ,hθ,hs,hf⟩ := albaneseGlobalHarmonicForm S s₀ π cover deck ωS A ho r hc ρ red
  obtain ⟨P,hp,hp',W,hb,hk⟩ := closedAction A.action om
  have hG := albaneseReductivity A ho ⟨r,hc⟩
  have hW : IsConnectedCompactForm G (W.stabilizer om) := by
    rw [hk]
    exact hG.1
  obtain ⟨D⟩ := exponential_nonempty P
  have hlift (g) : ∃ b, A.action.act b = W.back g := ⟨g⁻¹,(hb g).symm⟩
  obtain ⟨M⟩ := albaneseOrbitMoments A.action ho (show PresentsKernel a A.action from A.image)
    W hlift D
  have R : P.RealForm (W.stabilizer om) :=
    orbitRealForm G _ hW.2.1.1 hW.2.2.1 P hp hp'
  refine ⟨θ,hθ,hs,global_of_geodesic S s₀ π cover deck ωS (kernelHolomorphic A.action)
    (kernelJoint A.action) ρ θ r ho hθ hG.2.1 ?_ P hp hp' W ?_ (hs.trans hk.symm)
    R (geodesicAndHarmonic W ho R M) hf⟩
  · rw [hs];exact hG.2.2
  · intro g y
    rw [hb]
    rfl

end ComplexFiberBundle.Geometry.Mabuchi.HarmonicOrbit
end
