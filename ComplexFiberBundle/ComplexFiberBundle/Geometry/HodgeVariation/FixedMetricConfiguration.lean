import ComplexFiberBundle.Geometry.HodgeVariation.CoherentRelativeTwist
import ComplexFiberBundle.Geometry.HodgeVariation.SmoothCharacterEnergy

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
    (O : FiniteSlices.{uO,_} (Representatives.ambient ((LieCharts.ofComplex e L).complexSemisimple ss)
      c (toModel (SmoothModel.rep δ).pr)))
    (i : O.I)
local notation "B₀" => (Pi.basisFun ℂ (Fin d))

variable {K σ hc ss χ Hₛ δ O i}
    {n : ℕ} {u : EuclideanSpace ℂ (Fin n) → Coord (O.d i)}
    (V : hc.SignedCenter ss χ Hₛ K σ δ O i u (Pi.basisFun ℂ (Fin d)))
    (χ₀ : Coord (O.d i) → Coord n)
open ComplexFiberBundle.Geometry.PeriodMaps.FlatPeriods

theorem SignedCenter.fixed_configuration (h₀ : χ₀ 0 = 0) (dχ : ContinuousAt χ₀ 0)
    (hi : let _ := R.top
      ∀ᶠ y in 𝓝 0, O.baseExpression i Sigma.fst R.T y = O.baseExpression i Sigma.fst R.T 0 →
        u ((euclideanFiber n).symm (χ₀ y)) = y)
    (hs : SignedCenter.MarkedConfiguration.{u,v,w,uE,uO} V χ₀) :
  let _ := R.top
  let _ : CompactSpace (CurveFiber f s) := FiberChart.compact (A.localChart s)
  let _ : T2Space (CurveFiber f s) := FiberChart.hausdorff (A.localChart s)
  let _ : ConnectedSpace (CurveFiber f s) := (genus s).choose_spec.2.1
  let hg := (LieCharts.ofComplex e L).complexSemisimple ss
  let _ := hg.chartRing
  let _ := hg.chartAlgebra
  ∃ config : HarmonicFields.{uE,_,_,_,_,_,_,_,_,_}
    O i Sigma.fst R.T V.c₁ (euclideanFiber n) χ₀, config.Read := by
  let _ := R.top
  let _ : CompactSpace (CurveFiber f s) := FiberChart.compact (A.localChart s)
  let _ : T2Space (CurveFiber f s) := FiberChart.hausdorff (A.localChart s)
  let _ : ConnectedSpace (CurveFiber f s) := (genus s).choose_spec.2.1
  let hg := (LieCharts.ofComplex e L).complexSemisimple ss
  let _ := hg.chartRing
  let _ := hg.chartAlgebra
  obtain ⟨config,cs,o,a,v,hf,ha⟩ := hs
  let _ := cs
  have hr : config.Read := hc.native_configuration_reading ss δ O i u (euclideanFiber n)
    χ₀ h₀ dχ hi (Pi.basisFun ℂ (Fin d)) V.l V.refineAtlas
    (fun w => V.C.c (V.xw w)) V.r V.labels V.represents V.U V.p V.J V.c₁
    (fun w => (V.fixed w).1) (V.U 0) config a hf ha
  exact ⟨config,hr⟩

end RadialCoordinates.Compatible
end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison.Universal
end
