import ComplexFiberBundle.Geometry.Mabuchi.PolarizedHarmonicTarget
import ComplexFiberBundle.Geometry.Mabuchi.FlatFiberTensor
import ComplexFiberBundle.Analysis.HarmonicMaps.DonaldsonCorlette
import ComplexFiberBundle.Geometry.Mabuchi.IdentityPolarizedAction
import Batteries.Tactic.OpenPrivate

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

namespace ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames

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


section Frames
variable {S H : ComplexManifold.{0}} [Group H.carrier] [MulAction H.carrier Y]
  {s₀ : S.carrier} {D : Type} [TopologicalSpace D]
  [MulAction (FundamentalGroup S.carrier s₀) D]

omit [MeasurableSpace Y] [BorelSpace Y] [IsManifold 𝓘(ℂ,V) ⊤ Y]
    [T2Space Y] [SecondCountableTopology Y] [TopologicalSpace D] in
private theorem baseCoefficient (ρ : FundamentalGroup S.carrier s₀ →* H.carrier)
    (π : D → S.carrier) (hs : Function.Surjective π)
    (hi : ∀ (γ : FundamentalGroup S.carrier s₀) (d : D), π (γ • d) = π d)
    (ht : ∀ a b : D, π b = π a → ∃! γ : FundamentalGroup S.carrier s₀, γ • a = b)
    (η : FlatTotal D ρ Y → Form V) (s : S.carrier) :
    let C := fiberCoordinates ρ π hs hi ht Y
    (fun y => η (C.symm (s,y))) = flatForm ρ C η (Classical.choose (hs s)) := by
  let C := fiberCoordinates ρ π hs hi ht Y
  let d := Classical.choose (hs s)
  let f := fun z => (C (xRep ρ d z)).2
  have he (y : Y) : f y = y := congrArg Prod.snd (C.apply_symm_apply (s,y))
  funext y
  have h : (fun z : V => chartAt V (f y) (f ((chartAt V y).symm z))) =ᶠ[𝓝 (chartAt V y y)]
      id := by
    filter_upwards [(chartAt V y).open_target.mem_nhds
      ((chartAt V y).map_source (mem_chart_source V y))] with z hz
    rw [he,he]
    exact (chartAt V y).right_inv hz
  ext u v
  let L := fderiv ℝ (fun z : V => chartAt V (f y) (f ((chartAt V y).symm z))) (chartAt V y y)
  change η (xRep ρ d y) u v = η (xRep ρ d y) (L u) (L v)
  simp [L,h.fderiv_eq]

end Frames


section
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

/-- Harmonicity and constant scalar curvature for the same tensor on
the suspension quotient. The last two conditions keep track of all
trivializations, including the reduction specified by the harmonic map. -/
def HarmonicCscKFamily (H : ComplexManifold.{0}) [Group H.carrier]
    [LieGroup 𝓘(ℂ,H.model) ∞ H.carrier] [ConnectedSpace H.carrier]
    [MulAction H.carrier Y] [FaithfulSMul H.carrier Y]
    (hol : HolomorphicAction H.model V H.carrier Y)
    (ρ : FundamentalGroup S.carrier s₀ →* H.carrier)
    (θ : {w : Y → Form V // IsKahler w}) (r : ℝ) : Prop :=
  let C := fiberCoordinates ρ π cover.2 deck.1.1 deck.1.2 Y
  let K := metricStabilizer hol θ.val
  ∃ h : D → H.carrier ⧸ K,
    (∀ (γ : FundamentalGroup S.carrier s₀) (d : D), h (γ • d) = ρ γ • h d) ∧
    harmonicOnQuotient S H π ωS.val K h ∧
    ∃ η : {w : FlatTotal D ρ Y → Form V //
      (∀ s : S.carrier, IsKahler (fun y : Y => w (C.symm (s,y)))) ∧
      SmoothVertical S.model ρ π C w},
    IsGHarmonicIntrinsic S H F hol s₀ ρ π cover deck ωS θ η ∧
    MetricInFrames ρ C θ.val η.val ∧
    (∀ s : S.carrier, ScalarInCharts n (fun y : Y => η.val (C.symm (s,y))) (fun _ => r)) ∧
    (∀ d : D, ScalarInCharts n (flatForm ρ C η.val d) (fun _ => r)) ∧
    (∀ d : D, ∀ g : H.carrier,
      ScalarInCharts n (principalForm ρ C η.val (pRep ρ d g)) (fun _ => r)) ∧
    (∀ (d : D) (g : H.carrier), h d = QuotientGroup.mk g →
      flatForm ρ C η.val d = pullTwo θ.val (fun y : Y => g⁻¹ • y)) ∧
    ∀ (d : D) (g : H.carrier), principalForm ρ C η.val (pRep ρ d g) = θ.val ↔
      h d = QuotientGroup.mk g

theorem harmonicCscKFamily (H : ComplexManifold.{0}) [Group H.carrier]
    [IsTopologicalGroup H.carrier] [LieGroup 𝓘(ℂ,H.model) ∞ H.carrier] [ConnectedSpace H.carrier]
    [MulAction H.carrier Y] [FaithfulSMul H.carrier Y]
    (hol : HolomorphicAction H.model V H.carrier Y)
    (ρ : FundamentalGroup S.carrier s₀ →* H.carrier)
    (θ : {w : Y → Form V // IsKahler w}) (hθ : Represents θ.val om)
    (r : ℝ) (hc : ∀ c : Patch n Y, ∀ x ∈ c.dom, CscK.scalar (om c) x = r)
    (a : H.carrier → Bihol n Y) (ha : ∀ g y, (a g).e y = g • y)
    (hk : CompactRealFormVelocity H (metricStabilizer hol θ.val))
    (hH : IsComplexReductive H.model H.carrier)
    (red : ReductiveLieSubgroup (cartanExpChart hH).choose
      (groupZariskiClosure (cartanExpChart hH).choose (Set.range ρ))) :
    HarmonicCscKFamily S s₀ π cover deck ωS H hol ρ θ r := by
  let C := fiberCoordinates ρ π cover.2 deck.1.1 deck.1.2 Y
  obtain ⟨h,he,hh,η,hη,hm,hf,hp⟩ :=
    donaldsonCorlette S H F hol s₀ ρ π cover deck ωS θ hk hH red
  have hv (d : D) : ScalarInCharts n (flatForm ρ C η.val d) (fun _ => r) := by
    obtain ⟨g,hg⟩ := QuotientGroup.mk_surjective (h d)
    have ke : flatForm ρ C η.val d = pullTwo θ.val (a g⁻¹).e := by
      rw [show (⇑(a g⁻¹).e : Y → Y) = (fun y : Y => g⁻¹ • y) from funext (ha g⁻¹)]
      exact hf d g hg.symm
    rw [ke]
    exact cscK_in_bihol_frame hθ hc _
  refine ⟨h,he,hh,η,hη,hm,?_,hv,?_,hf,hp⟩
  · intro s
    rw [baseCoefficient (S := S) (H := H) ρ π cover.2 deck.1.1 deck.1.2 η.val s]
    exact hv _
  · intro d g
    obtain ⟨b,hb⟩ := hm d g
    have ke : principalForm ρ C η.val (pRep ρ d g) = pullTwo θ.val (a b⁻¹).e := by
      rw [show (⇑(a b⁻¹).e : Y → Y) = (fun y : Y => b⁻¹ • y) from funext (ha b⁻¹)]
      ext y u v
      exact hb y u v
    rw [ke]
    exact cscK_in_bihol_frame hθ hc _

end


section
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


variable [CompactSpace Y] {ι : Type*} {L : LineAtlas n Y ι}

omit [CompactSpace Y] [T2Space Y] [SecondCountableTopology Y] in
/-- The tensor stabilizer used by the harmonic map construction agrees
with the subgroup preserving the original patches. -/
theorem harmonicStabilizer (A : PolarizedAction L (complexFrame G))
    (ho : Kahler om) {θ : Y → Form V} (hθ : Represents θ om) :
    letI := identityAction A
    metricStabilizer (identityHolomorphic A) θ = identityIntersection G (polarizedStabilizer A om) := by
  let _ := identityAction A
  ext g
  change pullTwo θ (A.act (Subtype.val g)⁻¹).e = θ ↔ Subtype.val g ∈ polarizedStabilizer A om
  exact (pullTwo_eq_iff hθ ho _).trans (polarizedStabilizer A om).inv_mem_iff

/-- A reductive representation in the identity component of the polarized
group produces a harmonic family of fiberwise cscK forms on the suspension.
The metric and the equivariant harmonic map refer to the same quotient. -/
theorem polarizedHarmonicFamily (A : PolarizedAction L (complexFrame G))
    (ho : Kahler om) (hL : InChernClass L om)
    (r : ℝ) (hc : ∀ c : Patch n Y, ∀ x ∈ c.dom, CscK.scalar (om c) x = r)
    (ρ : FundamentalGroup S.carrier s₀ →* (identityManifold G).carrier)
    (red :
      let hG := (polarizedHarmonicTarget A ho hL ⟨r,hc⟩).1
      ReductiveLieSubgroup (cartanExpChart hG).choose
        (groupZariskiClosure (cartanExpChart hG).choose (Set.range ρ))) :
    letI := identityAction A
    letI := identityFaithful A
    ∃ θ : {w : Y → Form V // IsKahler w},
      Represents θ.val om ∧
      metricStabilizer (identityHolomorphic A) θ.val =
        identityIntersection G (polarizedStabilizer A om) ∧
      HarmonicCscKFamily S s₀ π cover deck ωS (identityManifold G)
        (identityHolomorphic A) ρ θ r := by
  let _ := identityAction A
  let _ := identityFaithful A
  obtain ⟨θ,hθ,hh⟩ := flatFiberTensor ho
  have hs := harmonicStabilizer A ho hθ
  have hh' := polarizedHarmonicTarget A ho hL ⟨r,hc⟩
  have hk : CompactRealFormVelocity (identityManifold G)
      (metricStabilizer (identityHolomorphic A) θ) :=
    (congrArg (CompactRealFormVelocity (identityManifold G)) hs).mpr hh'.2.1
  exact ⟨⟨θ,hh⟩,hθ,hs,harmonicCscKFamily S s₀ π cover deck ωS (identityManifold G)
    (identityHolomorphic A) ρ ⟨θ,hh⟩ hθ r hc (fun g => A.act (Subtype.val g)) (fun _ _ => rfl)
    hk hh'.1 red⟩

end


end ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
end
