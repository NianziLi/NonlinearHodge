import ComplexFiberBundle.Geometry.Mabuchi.AlbaneseRelativeFlatForm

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

namespace ComplexFiberBundle.Geometry.Mabuchi.Albanese

set_option maxHeartbeats 2700000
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

omit [IsTopologicalGroup G.carrier] [T2Space Y] [SecondCountableTopology Y] in
/-- Joint holomorphicity on the product in the differential convention
used by the holomorphic associated bundle. -/
theorem kernelJoint (A : Action n Y (complexFrame G)) :
    letI := kernelAction A
    MDifferentiable ((𝓘(ℂ,G.model)).prod (𝓘(ℂ,V))) 𝓘(ℂ,V)
      (fun z : G.carrier × Y => z.1 • z.2) := by
  let _ := kernelAction A
  intro x
  let a := chartAt G.model x.1
  let b := chartAt V x.2
  have ha : x.1 ∈ a.source := mem_chart_source _ _
  have hb : x.2 ∈ b.source := mem_chart_source _ _
  let c := fun z : G.carrier × Y => (a z.1,b z.2)
  have hc : MDifferentiableAt ((𝓘(ℂ,G.model)).prod (𝓘(ℂ,V))) 𝓘(ℂ,G.model × V) c x := by
    apply (mdifferentiableAt_prod_module_iff c).mpr
    exact ⟨ (((mdifferentiable_chart (I := 𝓘(ℂ,G.model)) x.1).mdifferentiableAt ha).comp x
      mdifferentiableAt_fst),
        (((mdifferentiable_chart (I := 𝓘(ℂ,V)) x.2).mdifferentiableAt hb).comp x mdifferentiableAt_snd)⟩
  have hf : MDifferentiableAt 𝓘(ℂ,G.model × V) 𝓘(ℂ,G.model) Prod.fst (c x) :=
    mdifferentiableAt_iff_differentiableAt.mpr differentiableAt_fst
  have hg : MDifferentiableAt 𝓘(ℂ,G.model × V) 𝓘(ℂ,V) Prod.snd (c x) :=
    mdifferentiableAt_iff_differentiableAt.mpr differentiableAt_snd
  have da := (mdifferentiable_chart (I := 𝓘(ℂ,G.model)) x.1).mdifferentiableAt_symm
    (a.map_source ha)
  have db := (mdifferentiable_chart (I := 𝓘(ℂ,V)) x.2).mdifferentiableAt_symm (b.map_source hb)
  have du := da
  have dj := jointEvaluationAt A _ _ (c x)
    (du.comp (f := Prod.fst) (c x) hf) (db.comp (f := Prod.snd) (c x) hg)
  apply (dj.comp x hc).congr_of_eventuallyEq
  filter_upwards [continuousAt_fst.eventually (a.open_source.eventually_mem ha),
    continuousAt_snd.eventually (b.open_source.eventually_mem hb)] with z hz hw
  change z.1 • z.2 = (a.symm (a z.1)) • (b.symm (b z.2))
  rw [a.left_inv hz,b.left_inv hw]

variable {E T : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace T]
  [T2Space T] {a : AlbaneseMap n Y E T}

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

/-- The Albanese kernel construction supplies a global relatively
holomorphic cscK form on the flat holomorphic suspension. The same
vertical form, in every flat frame, is the G-harmonic family. -/
theorem albaneseGlobalHarmonicForm (A : KernelGroup a G) (ho : Kahler om)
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
      GlobalHarmonicFamily S s₀ π cover deck ωS G (kernelHolomorphic A.action) (kernelJoint A.action)
        ρ θ r := by

  let _ := A.connected
  let _ := kernelAction A.action
  let _ := kernelFaithful A.action
  let _ : TopologicalSpace Γ := ⊥
  let _ : DiscreteTopology Γ := ⟨rfl⟩
  let C := fiberCoordinates ρ π cover.2 deck.1.1 deck.1.2 Y
  let B := harmonicDeck S s₀ π cover deck
  let P := flatPrincipal S G ρ π deck.1.1 cover.1.continuous B
  obtain ⟨θ,hθ,hs,h,_,hh,η,hη,hm,_,hcsc,_,hf,hp⟩ :=

    albaneseHarmonicFamily S s₀ π cover deck ωS A ho r hc ρ red
  let K := metricStabilizer (kernelHolomorphic A.action) θ.val
  have hG := albaneseReductivity A ho ⟨r,hc⟩
  have hK : CompactRealFormVelocity G K :=
    (congrArg (CompactRealFormVelocity G) hs).mpr hG.2.2
  let R : Set P.carrier := {p | principalForm ρ C η.val p = θ.val}
  have hk (k : K) : pull (A.act k.val) om = om := by
    have hmem : k.val ∈ stabilizer A.action om := by
      rw [← hs]
      exact k.property
    exact hmem
  obtain ⟨c,hd,hol,_,_⟩ := generalExponentialChart G.model G.carrier
  have hA := albanese_tangent A.action (show PresentsKernel a A.action from A.image) c hd hol
  refine ⟨θ,hθ,hs,η,hη,hm,hcsc,?_⟩
  exact albaneseFormOfHarmonic S G ρ π deck.1.1 cover B (kernelJoint A.action) A.action ho hA r hc
    (MonoidHom.id G.carrier) contMDiff_id (fun _ _ => rfl) K hG.2.1 hK hk ωS.val h hh R hp
    θ.val hθ (flatForm ρ C η.val) hf

end ComplexFiberBundle.Geometry.Mabuchi.Albanese
end
