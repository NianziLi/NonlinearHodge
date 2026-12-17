import ComplexFiberBundle.Geometry.HodgeVariation.AtlasOfSignedConfigurations
import ComplexFiberBundle.Geometry.HodgeVariation.ActualMarkedConfiguration

noncomputable section
open Set Filter
open scoped Topology ContDiff
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault
namespace ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison.Universal

open ComplexFiberBundle.Geometry.HodgeVariation
open OrbitDefect OrbitDefect.BundleTypes OrbitDefect.Marked
open Isom
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

open SurfaceMarking MarkedAtlas RadialMark DiskParametrix.Projective
open SmoothModel OrbitDefect.JointReal OrbitDefect.Unramified LinearizedHodge

universe u v w uE uO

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

open ComplexFiberBundle.Geometry.PeriodMaps.CompactFamilyCharts

open RelativeJoint.Coordinates
variable (K : Subgroup G) (σ : Cartan L K)
    (hh : AtOrigin ss Hₛ K σ)
    (ht : CharacterTest (R := R) (c := c) ss χ K σ)
    (δ : bundleLabels A genus L s ss)
    (O : FiniteSlices.{uO,_} (Representatives.ambient
      ((LieCharts.ofComplex e L).complexSemisimple ss) c (toModel (SmoothModel.rep δ).pr)))
    (h : let _ := R.top
      Representatives.CenterCharts.{_,_,_,uE,u,w,0}
        ((LieCharts.ofComplex e L).complexSemisimple ss) c (toModel (SmoothModel.rep δ).pr) O R.T)

/-- Inputs of the normalized CTW chart on the original smooth locus.
The character used below is the signed character of the actual label.
The auxiliary reading is supplied by the fixed-curve correspondence. -/
def OriginalSlices : Prop :=
  hc.ChartConditions ss χ Hₛ K σ hh ht δ O h
    (fun i {_ _} g _ V χ₀ => ∀ hq : ∀ᶠ z in 𝓝 0,
        ∀ v : Subtype (stablePair (rep δ).A (c (O.label i z).1)
          (hodgeGroup L) 1 (ℂ × Coord d)), Quot.mk _ v = (O.label i z).2.val →
        ClassReading (rep δ).A (Isom.rescale (-higgsFactor) v.val)
          (hodgeGroup L) 1 σ.adjoint K (LieCharts.ofComplex e L) (g.value (χ₀ z)),
      MovingLabel.ActualSlice.{u,v,w,uE,uO} (g:=g) V χ₀
        (Classical.choice (moving_label (hc:=hc) (σ:=σ) (δ:=δ) (i:=i) (g:=g) χ₀ hq)))

theorem original_configurations
    (hs : hc.OriginalSlices ss χ Hₛ K σ hh ht δ O h) :
    hc.MarkedConfigurations ss χ Hₛ K σ hh ht δ O h := by
  let _ := R.top
  intro i D d₀ g χ₀ u π₀ T₀ htan hmem h₀ dχ hc₀ hu du he hi
  let V := hc.framed_center ss χ Hₛ K σ hh ht δ O i h hmem u hu du
    (he.mono fun _ h => h.1)
  have hq := hc.moving_signed_class ss χ Hₛ K σ hh ht δ O i h hmem g χ₀ hc₀
  have ha := hs i g χ₀ u htan hmem h₀ dχ hc₀ hu du he hi hq
  exact MovingLabel.marked_configuration (g:=g) V χ₀ _
    (Representatives.marked_base _ c _ O h i) h₀ dχ.continuousAt hc₀ hu du
    (he.mono fun _ h => h.2) ha

end RadialCoordinates.Compatible
end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison.Universal
end
