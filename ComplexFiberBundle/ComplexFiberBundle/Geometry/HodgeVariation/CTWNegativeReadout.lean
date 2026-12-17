import ComplexFiberBundle.Geometry.HodgeVariation.CTWScalarTransport
noncomputable section
open Set Filter
open scoped Topology ContDiff
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
namespace ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison.Universal

open ComplexFiberBundle.Geometry.HodgeVariation
open OrbitDefect OrbitDefect.BundleTypes OrbitDefect.Marked
open Isom
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6


open SurfaceMarking MarkedAtlas RadialMark DiskParametrix.Projective
open SmoothModel OrbitDefect.JointReal

universe u v w

variable {X : Type u} {S : Type v} {G : Type} [TopologicalSpace X] [TopologicalSpace S]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {d : ℕ} {e : OpenPartialHomeomorph G (Coord d)} {f : X → S}
    [T2Space G] [ConnectedSpace G]
    {A : SmoothProjectiveCurves f}
    {genus : ∀ r, ∃ g : ℕ, 2 ≤ g ∧ HasGenus (CurveFiber f r) g}
    {L : ComplexLieChart e} {s : S}

namespace RadialCoordinates.Compatible

variable {R : RadialCoordinates A genus L s}
    {κ : Type w} {c : R.Base → κ → OpenPartialHomeomorph (CurveFiber f s) ℂ}
    (hc : R.Compatible c) (ss : SemisimpleGroup G)
    {Y : bundleLabels A genus L s ss → Type*}
    (χ : ∀ δ : bundleLabels A genus L s ss, ∀ b,
      Marked.GoodFiber (ℂ × Coord d) (rep δ).A (c b) (hodgeGroup L) 1 ≃ Y δ)
    (Hₛ : R.actualCenter ss ≃ FiberSpace L (curveCoordinates A) s)

abbrev negMap := (scaleTotal (R.localAtlas ss) R.originalCharts (hodgeGroup L) 1
  (neg_ne_zero.mpr factor_nonzero)).trans (hc.originalMap ss χ Hₛ)

abbrev jointRead := R.normalized ss c χ (hc.atCenter ss Hₛ)

abbrev readSigned (y : Marked.Total (R.bundleAtlas ss) c (hodgeGroup L) 1) :=
  character (R.bundleAtlas ss) c (hodgeGroup L) 1 (hc.jointRead ss χ Hₛ)
    (scaleTotal (R.bundleAtlas ss) c (hodgeGroup L) 1 (neg_ne_zero.mpr factor_nonzero) y)

/-- The negative comparison on the relative chart agrees, after the
marking, with the character of the scaled universal Higgs class. -/
theorem signed_marking (x : R.actual ss) :
    ((flatProduct R.N L).τ (hc.negMap ss χ Hₛ x)).2 =
      hc.readSigned ss χ Hₛ (toJoint R.N (R.bundleAtlas ss) c (hodgeGroup L) 1 R.φ R.α
        (hc.toMarked ss x)) := by
  let ha := neg_ne_zero.mpr factor_nonzero
  let y := scaleTotal (R.localAtlas ss) R.originalCharts (hodgeGroup L) 1 ha x
  have eq := in_marking R.N (R.bundleAtlas ss) c (hodgeGroup L) 1 R.φ R.α
    (hc.jointRead ss χ Hₛ) (hc.toMarked ss y)
  have ec : hc.toMarked ss y = scaleTotal (R.localAtlas ss) (familyCharts R.N c R.φ R.α)
      (hodgeGroup L) 1 ha (hc.toMarked ss x) :=
    recode_scalar (hodgeGroup L) 1 ha (R.localAtlas ss) (hc.change R) x
  refine (congrArg Prod.snd eq).trans ?_
  change character (R.bundleAtlas ss) c (hodgeGroup L) 1 (hc.jointRead ss χ Hₛ)
    (toJoint R.N (R.bundleAtlas ss) c (hodgeGroup L) 1 R.φ R.α (hc.toMarked ss y)) = _
  rw [ec]
  exact congrArg (character (R.bundleAtlas ss) c (hodgeGroup L) 1 (hc.jointRead ss χ Hₛ))
    (joint_scalar (R.bundleAtlas ss) c (hodgeGroup L) 1 ha R.N R.φ R.α (hc.toMarked ss x))

theorem normalized_plot (K : Subgroup G) (σ : Cartan L K)
    (h₀ : AtOrigin (R := R) ss Hₛ K σ)
    (hv : CharacterTest (R := R) (c := c) ss χ K σ)
    (ht : MarkedFixed R ss c K σ)
    (hp : let _ := R.top; BranchFoliations (R.bundleAtlas ss) c (hodgeGroup L) 1 R.T χ) :
    let _ := R.top
    ProductReadout (R.bundleAtlas ss) c (hodgeGroup L) 1 (hc.jointRead ss χ Hₛ) R.T ∞ := by
  let _ := R.top
  have h₂ := hc.vertical ss χ Hₛ K σ h₀ hv ht
  exact foliated_product_readout (R.bundleAtlas ss) c (hodgeGroup L) 1 R.T χ
    (R.φ ⟨s,R.N.mem⟩) (centralCharacter R.N (R.bundleAtlas ss) c (hodgeGroup L) 1 R.φ R.α
      (hc.atCenter ss Hₛ)) hp h₂

end RadialCoordinates.Compatible
end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison.Universal
end
