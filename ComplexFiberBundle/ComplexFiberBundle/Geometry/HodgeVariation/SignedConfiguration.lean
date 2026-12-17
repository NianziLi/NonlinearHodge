import ComplexFiberBundle.Geometry.HodgeVariation.MovingSignedReadout
import ComplexFiberBundle.Geometry.HodgeVariation.NativeConfigurationReading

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

/-- Choose the representatives through the signed fixed-fiber Hodge
correspondence. The chart is held fixed throughout the comparison. -/
def framed_center {n : ℕ}
    (h : let _ := R.top
       Representatives.CenterCharts.{_,_,_,uE,u,w,0}
        ((LieCharts.ofComplex e L).complexSemisimple ss) c (toModel (SmoothModel.rep δ).pr) O R.T)
    (h₀ : O.label i 0 ∈ range (Representatives.forget
      ((LieCharts.ofComplex e L).complexSemisimple ss) c (toModel (SmoothModel.rep δ).pr)))
    (u : EuclideanSpace ℂ (Fin n) → Coord (O.d i)) (hu : u 0 = 0) (du : ContinuousAt u 0)
    (hπ : let _ := R.top
          ∀ᶠ w in 𝓝 0, O.baseExpression i Sigma.fst R.T (u w) =
                         O.baseExpression i Sigma.fst R.T 0) :
    hc.SignedCenter ss χ Hₛ K σ δ O i u B₀ := by
  let _ := R.top
  exact Classical.choice (hc.signed_center ss χ Hₛ K σ δ O i u B₀
    (hc.native_negative_family ss χ Hₛ K σ hh ht δ O i h h₀ u hu du hπ B₀))

variable {K σ hc ss χ Hₛ δ O i}
    {n : ℕ} {u : EuclideanSpace ℂ (Fin n) → Coord (O.d i)}
    (V : hc.SignedCenter ss χ Hₛ K σ δ O i u (Pi.basisFun ℂ (Fin d)))
    (χ₀ : Coord (O.d i) → Coord n)
open ComplexFiberBundle.Geometry.PeriodMaps.FlatPeriods

/-- The marked reading of the same normalized slice in the central
frames of its actual fixed representative. -/
def SignedCenter.MarkedConfiguration : Prop :=
  let _ := R.top
  let _ : CompactSpace (CurveFiber f s) := FiberChart.compact (A.localChart s)
  let _ : T2Space (CurveFiber f s) := FiberChart.hausdorff (A.localChart s)
  let _ : ConnectedSpace (CurveFiber f s) := (genus s).choose_spec.2.1
  let hg := (LieCharts.ofComplex e L).complexSemisimple ss
  let _ := hg.chartRing
  let _ := hg.chartAlgebra
  ∃ config : HarmonicFields.{uE,_,_,_,_,_,_,_,_,_}
    O i Sigma.fst R.T V.c₁ (euclideanFiber n) χ₀,
    let _ := config.nag
    let _ := config.ns
    ∃ cs : ChartedSpace SurfaceMarking.Plane (CurveFiber f s),
      let _ := cs
      ∃ (o : SurfaceOrientation (CurveFiber f s)) (a : Coord (O.d i) → DirectDiffeo o)
        (v : Coord (O.d i) → FixedTensor (CurveFiber f s × G) ((Fin 2 → ℝ) × Coord d) (Coord d)),
        CentralForm (V.U 0) v config.u.form ∧
        (∀ᶠ y in 𝓝 0, config.m.α y = (surfaceHomeo (a y)).symm ∧
          isotopyClass o (a y) = isotopyClass o (MarkedMaps.unitMark o) ∧
          CTWLabel o (markedCurveCharts (surfaceHomeo (a y)) (c (O.label i y).1))
            (rep δ).A (v y) (O.label i y).2.val)

theorem SignedCenter.marked_solution (h₀ : χ₀ 0 = 0) (dχ : ContinuousAt χ₀ 0)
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
  Nonempty (NormalizedSlice.{uE,_,_,_,_,_,_,_,_} (CurveFiber f s) (κ × ℂ) G
    (rep δ).Total (hg.groupFrame (Pi.basisFun ℂ (Fin d))) O i Sigma.fst R.T χ₀) := by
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
  exact ⟨⟨⟨V.l,fun w => (V.U w).asPrincipal (rep δ).pr hg (Pi.basisFun ℂ (Fin d)),
    V.p,V.J,V.c₁,fun w => (V.fixed w).2.2.1⟩,config,hr⟩⟩

end RadialCoordinates.Compatible
end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison.Universal
end
