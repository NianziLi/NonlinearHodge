import ComplexFiberBundle.Geometry.Mabuchi.RelativeFlatForm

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

namespace ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames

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

/-- Build the deck atlas from the covering and the free transitive
action on the fibers used by the harmonic-map theorem. -/
def harmonicDeck [TopologicalSpace Γ] [DiscreteTopology Γ] :
    DeckAtlas π deck.1.1 :=
  deckAtlasOfRegularCovering π deck.1.1 cover.1 cover.2
    (fun a _g h e => (deck.1.2 a (h • a) (deck.1.1 h a)).unique e rfl)
    (fun a b e => (deck.1.2 a b e.symm).exists)

/-- The same vertical tensor is G-harmonic and is the restriction of
a single relatively holomorphic relatively cscK form. -/
def GlobalHarmonicFamily (H : ComplexManifold.{0}) [Group H.carrier]
    [IsTopologicalGroup H.carrier] [LieGroup 𝓘(ℂ,H.model) ⊤ H.carrier] [ConnectedSpace H.carrier]
    [MulAction H.carrier Y] [FaithfulSMul H.carrier Y]
    (hol : HolomorphicAction H.model V H.carrier Y)
    (joint : MDifferentiable ((𝓘(ℂ,H.model)).prod (𝓘(ℂ,V))) 𝓘(ℂ,V)
      (fun z : H.carrier × Y => z.1 • z.2))
    (ρ : Γ →* H.carrier) (θ : {w : Y → Form V // IsKahler w}) (r : ℝ) : Prop :=
    letI : TopologicalSpace Γ := ⊥
    letI : DiscreteTopology Γ := ⟨rfl⟩
    let C := fiberCoordinates ρ π cover.2 deck.1.1 deck.1.2 Y
    let B := harmonicDeck S s₀ π cover deck
    ∃ η : {w : FlatTotal D ρ Y → Form V //
      (∀ s : S.carrier, IsKahler (fun y : Y => w (C.symm (s,y)))) ∧
      SmoothVertical S.model ρ π C w},
    IsGHarmonicIntrinsic S H F hol s₀ ρ π cover deck ωS θ η ∧
    MetricInFrames ρ C θ.val η.val ∧
    (∀ d : D, ScalarInCharts n (flatForm ρ C η.val d) (fun _ => r)) ∧
    GlobalCscKForm S H ρ π deck.1.1 cover B joint (flatForm ρ C η.val) r

/-- A reductive representation in the identity component of the polarized
automorphism group gives a relatively holomorphic cscK form on the flat
holomorphic suspension. The vertical tensor on the original quotient is
G-harmonic and agrees with the restriction of the form in every flat frame. -/
theorem polarizedGlobalHarmonicForm (A : PolarizedAction L (complexFrame G))
    (ho : Kahler om) (hL : InChernClass L om)
    (r : ℝ) (hc : ∀ c : Patch n Y, ∀ x ∈ c.dom, CscK.scalar (om c) x = r)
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
      GlobalHarmonicFamily S s₀ π cover deck ωS (H₀) (identityHolomorphic A) (identityJoint A)
        ρ θ r := by
  let _ := identityAction A
  let _ := identityFaithful A
  let _ : TopologicalSpace Γ := ⊥
  let _ : DiscreteTopology Γ := ⟨rfl⟩
  let C := fiberCoordinates ρ π cover.2 deck.1.1 deck.1.2 Y
  let B := harmonicDeck S s₀ π cover deck
  let P := flatPrincipal S (H₀) ρ π deck.1.1 cover.1.continuous B
  obtain ⟨θ,hθ,hs,h,_,hh,η,hη,hm,_,hcsc,_,hf,hp⟩ :=
    polarizedHarmonicFamily S s₀ π cover deck ωS A ho hL r hc ρ red
  let K := metricStabilizer (identityHolomorphic A) θ.val
  have hG := polarizedHarmonicTarget A ho hL ⟨r,hc⟩
  have hK : CompactRealFormVelocity (H₀) K :=
    (congrArg (CompactRealFormVelocity (H₀)) hs).mpr hG.2.1
  let R : Set P.carrier := {p | principalForm ρ C η.val p = θ.val}
  let j : (H₀).carrier →* G.carrier := (identitySubgroup G).subtype
  have hj : ContMDiff 𝓘(ℝ,(H₀).model) 𝓘(ℝ,G.model) ∞ (fun g => j g) := by
    intro g
    have hc' : ContMDiffAt 𝓘(ℂ,G.model) 𝓘(ℂ,G.model) ∞ (fun g => j g) g :=
      (identity_contMDiff G).of_le (by simp) g
    rw [contMDiffAt_iff] at hc' ⊢
    exact ⟨hc'.1,hc'.2.restrict_scalars ℝ⟩
  have hk (k : K) : pull (A.act (j k.val)) om = om := by
    have hmem : k.val ∈ identityIntersection G (polarizedStabilizer A om) := by
      rw [← hs]
      exact k.property
    exact hmem
  refine ⟨θ,hθ,hs,η,hη,hm,hcsc,?_⟩
  exact globalFormOfHarmonic S (H₀) ρ π deck.1.1 cover B (identityJoint A) A ho hL r hc
    j hj (fun _ _ => rfl) K hG.1 hK hk ωS.val h hh R hp θ.val hθ (flatForm ρ C η.val) hf

end ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
end
