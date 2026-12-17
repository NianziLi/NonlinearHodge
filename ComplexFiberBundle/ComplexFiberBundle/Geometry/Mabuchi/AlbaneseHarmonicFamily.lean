import ComplexFiberBundle.Geometry.Mabuchi.AlbaneseHolomorphicAction
noncomputable section
open Set Filter Topology ChartedSpace
open scoped Manifold ContDiff
open NonlinearHodge.PaperGeometry NonlinearHodge.PaperGeometry.Suspension
open NonlinearHodge.PaperGeometry.RelativeSymplectic (Form)
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.ConnectedActionPreservesKahlerClass (HolomorphicAction IsKahler)
open NzLean.NonlinearHarmonicMetrics.Lemma511 (FlatTotal xRep pRep)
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

namespace ComplexFiberBundle.Geometry.Mabuchi.Albanese

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {n : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y] [BorelSpace Y] [IsManifold 𝓘(ℂ,Coord n) ⊤ Y]
  [T2Space Y] [SecondCountableTopology Y]
  {om : Forms n Y}
  {G : ComplexManifold.{0}} [Group G.carrier] [IsTopologicalGroup G.carrier]
  [LieGroup 𝓘(ℂ,G.model) ⊤ G.carrier]

local notation "V" => Coord n
local notation "F" => fiberManifold n Y


open ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
variable {E T : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace T]
  {a : AlbaneseMap n Y E T}

variable (S : ComplexManifold.{0}) [ConnectedSpace S.carrier] [CompactSpace S.carrier]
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


omit [IsTopologicalGroup G.carrier] [T2Space Y] [SecondCountableTopology Y] in
/-- The tensor stabilizer used by the harmonic map construction agrees
with the subgroup preserving the original patches. -/
theorem kernelHarmonicStabilizer (A : Action n Y (complexFrame G))
    (ho : Kahler om) {θ : Y → Form V} (hθ : Represents θ om) :
    letI := kernelAction A
    metricStabilizer (kernelHolomorphic A) θ = stabilizer A om := by
  let _ := kernelAction A
  ext g
  change pullTwo θ (A.act g⁻¹).e = θ ↔ g ∈ stabilizer A om
  exact (pullTwo_eq_iff hθ ho _).trans (stabilizer A om).inv_mem_iff


variable [CompactSpace Y] [ConnectedSpace Y] [T2Space T]

/-- The very same tensor on the suspension has constant scalar curvature
on each fiber and solves the equivariant harmonic map equation, without
choosing any polarization of the fiber. -/
theorem albaneseHarmonicFamily (B : KernelGroup a G)
    (ho : Kahler om)
    (r : ℝ) (hc : ∀ c : Patch n Y, ∀ x ∈ c.dom, ComplexFiberBundle.Geometry.KahlerFibrations.CscK.scalar (om c) x = r)
    (ρ : FundamentalGroup S.carrier s₀ →* G.carrier)
    (red :
      letI := B.connected
      let hG := (albaneseReductivity B ho ⟨r,hc⟩).2.1
      ReductiveLieSubgroup (cartanExpChart hG).choose
        (groupZariskiClosure (cartanExpChart hG).choose (Set.range ρ))) :
    letI := B.connected
    letI := kernelAction B.action
    letI := kernelFaithful B.action
    ∃ θ : {w : Y → Form V // IsKahler w},
      Represents θ.val om ∧
      metricStabilizer (kernelHolomorphic B.action) θ.val =
        stabilizer B.action om ∧
      HarmonicCscKFamily S s₀ π cover deck ωS G
        (kernelHolomorphic B.action) ρ θ r := by
  let _ := B.connected
  let _ := kernelAction B.action
  let _ := kernelFaithful B.action
  obtain ⟨θ,hθ,hh⟩ := flatFiberTensor ho
  have hs := kernelHarmonicStabilizer B.action ho hθ
  have hh' := albaneseReductivity B ho ⟨r,hc⟩
  have hk : CompactRealFormVelocity G
      (metricStabilizer (kernelHolomorphic B.action) θ) :=
    (congrArg (CompactRealFormVelocity G) hs).mpr hh'.2.2
  exact ⟨⟨θ,hh⟩,hθ,hs,harmonicCscKFamily S s₀ π cover deck ωS G
    (kernelHolomorphic B.action) ρ ⟨θ,hh⟩ hθ r hc (fun g => B.act g) (fun _ _ => rfl)
    hk hh'.2.1 red⟩

end ComplexFiberBundle.Geometry.Mabuchi.Albanese
end
