import ComplexFiberBundle.Geometry.HodgeVariation.SignedReductionChoices
import ComplexFiberBundle.Geometry.HodgeVariation.MovingSignedReduction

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

open ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation
open ComplexFiberBundle.Geometry.PeriodMaps.FlatPeriods
open Dirichlet Dirichlet.Parametric

variable {K σ hc ss χ Hₛ δ O i}
    {D : QuotientChart L (curveCoordinates A)} {d₀ : D.D.Pts}
    {g : ProductGerm.FiberCoordinates D s d₀}
    {u : EuclideanSpace ℂ (Fin g.n) → Coord (O.d i)}
    (V : hc.SignedCenter ss χ Hₛ K σ δ O i u (Pi.basisFun ℂ (Fin d)))
    (χ₀ : Coord (O.d i) → Coord g.n)

open ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation.Connection.Product

variable (M : MovingLabel (hc:=hc) (σ:=σ) (δ:=δ) (i:=i) (g:=g) χ₀)

structure MovingLabel.Frames (T : ∀ y, M.Choices χ₀ y) where
  l : Coord (O.d i) → CurveAtlas (CurveFiber f s) (κ × ℂ)
  refineAtlas : ∀ y, Refines (hc.centerCurve (O.label i (M.b y)).1) (l y) Prod.fst
  U : ∀ y, FramedAtlas (rep δ).A (l y) (hodgeGroup L) (M.r y).val
  p : let hg := ((LieCharts.ofComplex e L).complexSemisimple ss)
      let _ := hg.chartRing
      let _ := hg.chartAlgebra
      ∀ y, HiggsData ((U y).asAdjoint (rep δ).pr hg)
  C : let hg := ((LieCharts.ofComplex e L).complexSemisimple ss)
      let _ := hg.chartRing
      let _ := hg.chartAlgebra
      ∀ y, HitchinConnection (p y) ((U y).asJet (rep δ).pr hg)
  signed : let hg := ((LieCharts.ofComplex e L).complexSemisimple ss)
           let _ := hg.chartRing
           let _ := hg.chartAlgebra
           ∀ y, FramedAtlas.SignedFrame (U y) (rep δ).pr hg σ
             (g.value (χ₀ (M.b y))) (C y)
  reads : let hg := ((LieCharts.ofComplex e L).complexSemisimple ss)
          let _ := hg.chartRing
          let _ := hg.chartAlgebra
          ∀ y, (p y).H.a = (U y).table ∧
            ∀ i z, z ∈ ((l y).e i).target → ∀ h, (rep δ).A.R h ((U y).σ i z) ∈ (T y).val →
              ∀ w, (p y).dag i z w = adjointAt (hodgeGroup L) 1 h
                (σ.adjoint (adjointAt (hodgeGroup L) 1 h⁻¹ w))

theorem MovingLabel.frames (T : ∀ y, M.Choices χ₀ y) :
    Nonempty (M.Frames χ₀ T) := by
  let hg := ((LieCharts.ofComplex e L).complexSemisimple ss)
  let _ := hg.chartRing
  let _ := hg.chartAlgebra
  let _ := charts A (Common.fiber_nonempty genus) s
  let _ : T2Space (CurveFiber f s) := (centerHomeo (A.localChart s)).isEmbedding.t2Space
  let _ : CompactSpace (CurveFiber f s) := (compact_regular A s).1
  let _ : LocallyPathConnectedSpace (CurveFiber f s) := ChartedSpace.locallyPathConnectedSpace ℂ _
  let _ : ConnectedSpace (CurveFiber f s) := (genus s).choose_spec.2.1
  let _ : PathConnectedSpace (CurveFiber f s) := .of_locallyPathConnectedSpace
  have hp (y) := FramedAtlas.moving_signed_reduction (rep δ).pr
    (hc.center_curve_compatible (O.label i (M.b y)).1) σ ss (O.label i (M.b y)).2
    (M.r y) (M.labels y) (g.value (χ₀ (M.b y))) (T y).val (T y).property
  choose l hl U p C hs hr using hp
  exact ⟨⟨l,hl,U,p,C,hs,hr⟩⟩

end RadialCoordinates.Compatible
end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison.Universal
end
