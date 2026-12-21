import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatCompactRealForm

noncomputable section

open NonlinearHodge.PaperGeometry TopologicalSpace ChartedSpace Filter
open scoped Manifold ContDiff Topology BigOperators
open NzLean.NonlinearHarmonicMetrics.ConnectedActionPreservesKahlerClass
  (HolomorphicAction IsKahler)
open NzLean.NonlinearHarmonicMetrics.Lemma511 (FlatTotal xRep pRep)
open NzLean.NonlinearHarmonicMetrics.SmoothHomotopyPrimitive
open NzLean.NonlinearHarmonicMetrics.FlatFrameSmoothnessCriterion
  (fiberCoordinates SmoothVertical InSheets flatForm principalForm
    smoothClosed_iff_coordinates holomorphicAction_iff_coordinates)
open NzLean.NonlinearHarmonicMetrics.Corollary513
  (metricOrbit metricStabilizer MetricInFrames fiberwiseKahlerOrbitEquivalence)
open NzLean.NonlinearHarmonicMetrics.Definition515
open NzLean.NonlinearHarmonicMetrics.Corollary513 (FormField inversePullAction)
open NzLean.NonlinearHarmonicMetrics.FlatFrameSmoothnessCriterion (Joint InCoordinates Sheet)
open Set

open ComplexFiberBundle.Analysis.HarmonicMaps
namespace ComplexFiberBundle.Geometry.HarmonicMetrics

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

universe u

variable (S G Y : ComplexManifold.{u})
    [NormedSpace ℝ S.model] [IsScalarTower ℝ ℂ S.model]
    [FiniteDimensional ℂ S.model]
    [NormedSpace ℝ G.model] [IsScalarTower ℝ ℂ G.model]
    [FiniteDimensional ℂ G.model]
    [NormedSpace ℝ Y.model] [IsScalarTower ℝ ℂ Y.model]
    [FiniteDimensional ℂ Y.model]
    [IsManifold 𝓘(ℂ,S.model) 1 S.carrier] [T2Space S.carrier]
    [SecondCountableTopology S.carrier] [ConnectedSpace S.carrier]
    [CompactSpace S.carrier]
    [Group G.carrier] [LieGroup 𝓘(ℂ,G.model) ∞ G.carrier]
    [T2Space G.carrier] [SecondCountableTopology G.carrier]
    [ConnectedSpace G.carrier]
    [IsManifold 𝓘(ℂ,Y.model) 1 Y.carrier] [T2Space Y.carrier]
    [SecondCountableTopology Y.carrier]
    [MulAction G.carrier Y.carrier] [FaithfulSMul G.carrier Y.carrier]
    (hol : HolomorphicAction G.model Y.model G.carrier Y.carrier)
    (s₀ : S.carrier) (ρ : FundamentalGroup S.carrier s₀ →* G.carrier)
    {D : Type u} [TopologicalSpace D] [SimplyConnectedSpace D]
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

variable
    (ωS : {w : S.carrier → (S.model →L[ℝ] S.model →L[ℝ] ℝ) // IsKahler w})
    (ωY : {w : Y.carrier → (Y.model →L[ℝ] Y.model →L[ℝ] ℝ) // IsKahler w})



local notation "K" => metricStabilizer hol ωY.val


/-- Recover the reduction of this particular metric, even when harmonic
maps are not unique for the representation. We characterize the full
unitary locus in each flat frame and obtain smooth local representatives
on every sheet of the original covering. -/
theorem harmonicReductionReadout
    (ωXS : let C := fiberCoordinates ρ π cover.2 deck.1.1 deck.1.2 Y.carrier
        {η : FlatTotal D ρ Y.carrier → (Y.model →L[ℝ] Y.model →L[ℝ] ℝ) //
        (∀ s : S.carrier, IsKahler (fun y : Y.carrier => η (C.symm (s,y)))) ∧
        SmoothVertical S.model ρ π C η})
    (hω : IsGHarmonicIntrinsic S G Y hol s₀ ρ π cover deck ωS ωY ωXS) :
    let C := fiberCoordinates ρ π cover.2 deck.1.1 deck.1.2 Y.carrier
    ∃! h : D → G.carrier ⧸ K,
      harmonicOnQuotient S G π ωS.val K h ∧
      (∀ (γ : FundamentalGroup S.carrier s₀) d, h (γ • d) = ρ γ • h d) ∧
      (∀ (d : D) (g : G.carrier), h d = QuotientGroup.mk g →
        flatForm ρ C ωXS.val d = pullTwo ωY.val (fun y : Y.carrier => g⁻¹ • y)) ∧
      (∀ (d : D) (g : G.carrier), principalForm ρ C ωXS.val (pRep ρ d g) = ωY.val ↔
        h d = QuotientGroup.mk g) ∧
      ∀ (U : Set S.carrier) (τ : S.carrier → D), Sheet π U τ → ∀ s ∈ U,
        let χ := chartAt S.model s
        let b := χ s
        ∃ a : S.model → G.carrier,
          ContMDiffAt 𝓘(ℝ,S.model) 𝓘(ℝ,G.model) ∞ a b ∧
          ∀ᶠ z in 𝓝 b, (QuotientGroup.mk (a z) : G.carrier ⧸ K) = h (τ (χ.symm z)) ∧
            principalForm ρ C ωXS.val (pRep ρ (τ (χ.symm z)) (a z)) = ωY.val := by
  intro C
  let corr := fiberwiseKahlerOrbitEquivalence S G Y hol s₀ ρ π cover deck.1 ωY
  let q := Classical.choose corr.1
  have hq := Classical.choose_spec corr.1
  let r := Classical.choose (ExistsUnique.exists corr.2.2.2.2)
  have hr := Classical.choose_spec (ExistsUnique.exists corr.2.2.2.2)
  change (∃ h, (r.symm h).val = ωXS.val ∧
    harmonicOnQuotient S G π ωS.val K (fun d : D => q.symm (h.val d))) at hω
  obtain ⟨m,hm,hh⟩ := hω
  let l := m.val
  have he := m.property.2
  have hp (d : D) (g : G.carrier) :
      principalForm ρ C ωXS.val (pRep ρ d g) =
        pullTwo (l d).val (fun y : Y.carrier => g • y) := by
    rw [← hm]
    exact hr.2.2.1 m d g
  have hf (d : D) : flatForm ρ C ωXS.val d = (l d).val := by
    rw [← hm]
    exact hr.2.1 m d
  let h := fun d : D => q.symm (l d)
  have e (d : D) : (q (h d)).val = (l d).val :=
    congrArg Subtype.val (q.apply_symm_apply (l d))
  have frame (d : D) (g : G.carrier) :
      principalForm ρ C ωXS.val (pRep ρ d g) = ωY.val ↔ h d = QuotientGroup.mk g := by
    rw [hp,← e d]
    exact principalOrbitFrame_iff G Y hol ωY.val q hq (h d) g
  refine ⟨h,⟨hh,?_,?_,frame,?_⟩,?_⟩
  · intro γ d
    apply q.injective
    apply Subtype.ext
    rw [e]
    change (m.val (γ • d)).val = _
    rw [he]
    change pullTwo (l d).val _ = _
    rw [← e d]
    obtain ⟨g,hg⟩ := QuotientGroup.mk_surjective (h d)
    rw [← hg]
    change _ = (q (QuotientGroup.mk (ρ γ * g))).val
    rw [hq,hq]
    exact ((inversePullAction hol).mul_smul (ρ γ) g ωY.val).symm
  · intro d g hd
    rw [hf,← e d,hd,hq]
  · intro U τ hτ s hs
    obtain ⟨a,ha,hg⟩ := harmonicSheetLift S G π cover.1 ωS.val K h hh hτ s hs
    refine ⟨a,ha,?_⟩
    filter_upwards [hg] with z hz
    exact ⟨hz,(frame _ _).mpr hz.symm⟩
  · intro h' hh'
    funext d
    obtain ⟨g,hg⟩ := QuotientGroup.mk_surjective (h d)
    exact ((hh'.2.2.2.1 d g).mp ((frame d g).mpr hg.symm)).trans hg

end ComplexFiberBundle.Geometry.HarmonicMetrics
end
