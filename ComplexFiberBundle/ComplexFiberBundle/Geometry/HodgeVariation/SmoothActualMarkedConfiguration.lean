import ComplexFiberBundle.Geometry.HodgeVariation.SmoothOriginalSlices
import ComplexFiberBundle.Geometry.HodgeVariation.SmoothActualMovingFields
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

theorem MovingLabel.smooth_configuration
    (hp : let _ := R.top
      R.T.plots (O.dom i) (Sigma.fst ∘ O.w i))

    (h : MovingLabel.SmoothSlice.{u,v,w,uE,uO} (g:=g) V χ₀ M) :
    let _ := R.top
    let _ : CompactSpace (CurveFiber f s) := FiberChart.compact (A.localChart s)
    let _ : T2Space (CurveFiber f s) := FiberChart.hausdorff (A.localChart s)
    let _ : ConnectedSpace (CurveFiber f s) := (genus s).choose_spec.2.1
    let hg := (LieCharts.ofComplex e L).complexSemisimple ss
    let _ := hg.chartRing
    let _ := hg.chartAlgebra
    ∃ (config : RawCoordinates.{uE,_,_,_,_,_,_,_,_,_}
      O i Sigma.fst R.T V.c₁ (euclideanFiber g.n) χ₀)
      (T : ∀ y, M.Choices χ₀ y) (N : M.Frames χ₀ T)
      (b d : Coord (O.d i) → κ × ℂ → ℂ → Coord (LieCharts.ofComplex e L).dim),
      SmoothField V.l 0 b ∧ SmoothField V.l 0 d ∧
      ∀ᶠ y in 𝓝 0,
        MovingRead (N.p y) (config.F.m ((O.baseExpression i Sigma.fst R.T) y -
          (O.baseExpression i Sigma.fst R.T) 0)) (b y) (d y) := by
  let _ := R.top
  let _ : CompactSpace (CurveFiber f s) := FiberChart.compact (A.localChart s)
  let _ : T2Space (CurveFiber f s) := FiberChart.hausdorff (A.localChart s)
  let _ : ConnectedSpace (CurveFiber f s) := (genus s).choose_spec.2.1
  let hg := (LieCharts.ofComplex e L).complexSemisimple ss
  let _ := hg.chartRing
  let _ := hg.chartAlgebra
  obtain ⟨config,cs,o,a,v,hf,ha,hu',hΦ,hβ,T,lift,hl,hK⟩ := h
  let _ := cs
  let _ := config.nag
  let _ := config.ns
  obtain ⟨N⟩ := M.frames χ₀ T
  have hm := config.m.joint_continuous (ha.mono fun y h => by
    rw [h.1]
    exact (surfaceHomeo (a y)).symm.continuous)
  have hj : ∀ y, FramedAtlas.CurveCompatible (N.l y) (centralSurface A genus s) :=
    fun y => (N.refineAtlas y).curveCompatible (hc.center_curve_compatible _)
  have hM := hc.native_moving_conformal O i Sigma.fst V.refineAtlas N.l
    (ι₁:=Prod.fst) (M.near.mono fun y h => by
      have h' := N.refineAtlas y
      rw [h] at h'
      exact h') hp config.F hβ
  obtain ⟨b,t,hb,ht,hr,_⟩ := smooth_actual_moving_fields (O:=O) (k:=i) (N:=R.T)
    (p:=Sigma.fst) ss σ (rep δ).pr hp (V.U 0) (V.r 0).property.1 hu' hΦ
    N.U config.m config.F (fun y => surfaceHomeo (a y)) lift (fun y => (T y).val) hm
    ((ha.and hl).mono fun _ h => ⟨h.1.1,h.2.1,h.2.2.1,h.2.2.2.1⟩)
    (Eventually.of_forall fun y => ⟨hj y,(M.r y).property.1⟩)
    hM (Eventually.of_forall (fun y => (T y).property.1)) hK N.p config.u hf (Eventually.of_forall N.reads)
  exact ⟨config,T,N,b,_,hb,ht.apply hb,hr⟩

end RadialCoordinates.Compatible
end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison.Universal
end

