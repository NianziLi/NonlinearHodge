import ComplexFiberBundle.Geometry.HodgeVariation.MetricRelativeTwist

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
    {κ : Type} {c : R.Base → κ → OpenPartialHomeomorph (CurveFiber f s) ℂ}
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

open ComplexFiberBundle.Geometry.Energy
open ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation
open ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation.Connection.Product
open BeltramiEnergy Set Dirichlet Dirichlet.Reduction Dirichlet.Parametric
open Dirichlet.Reduction.Harmonic
open ProductVariation
open HiggsJets HiggsJets.QuadraticInvariant HiggsJets.QuadraticIntegral
open ComplexFiberBundle.Geometry.HodgeVariation.ChernFrameTransfer
open ComplexFiberBundle.Geometry.HodgeVariation.ChernFrameTransfer.MovingReduction
open ComplexFiberBundle.Geometry.HodgeVariation.RotatedVerticalRepresentative
open ComplexFiberBundle.Geometry.HodgeVariation.FiberRotationOnHarmonicClasses

theorem MovingLabel.energy_configuration
    (hp : let _ := R.top
      R.T.plots (O.dom i) (Sigma.fst ∘ O.w i))
    (h₀ : χ₀ 0 = 0) (dχ : ContinuousAt χ₀ 0)
    (hc₀ : ∀ᶠ z in 𝓝 0, ∀ y,
      O.label i z = Representatives.forget ((LieCharts.ofComplex e L).complexSemisimple ss)
        c (toModel (SmoothModel.rep δ).pr) y →
      g.value (χ₀ z) = flatValue (hc.readSigned ss χ Hₛ ⟨δ,y⟩))
    (hu : u 0 = 0) (du : ContinuousAt u 0)
    (he : ∀ᶠ w in 𝓝 0, χ₀ (u w) = euclideanFiber g.n w)
    (hi : let _ := R.top
      ∀ᶠ y in 𝓝 0, O.baseExpression i Sigma.fst R.T y = O.baseExpression i Sigma.fst R.T 0 →
        u ((euclideanFiber g.n).symm (χ₀ y)) = y)
    (h : MovingLabel.ActualSlice.{u,v,0,uE,uO} (g:=g) V χ₀ M) :
  let _ := R.top
  let _ : CompactSpace (CurveFiber f s) := FiberChart.compact (A.localChart s)
  let _ : T2Space (CurveFiber f s) := FiberChart.hausdorff (A.localChart s)
  let _ : ConnectedSpace (CurveFiber f s) := (genus s).choose_spec.2.1
  let hg := (LieCharts.ofComplex e L).complexSemisimple ss
  let _ := hg.chartRing
  let _ := hg.chartAlgebra
  ∃ config : HarmonicFields.{uE,_,_,_,_,_,_,_,_,_}
      O i Sigma.fst R.T V.c₁ (euclideanFiber g.n) χ₀,
    config.Read ∧
      ∀ᶠ y in 𝓝 0, ∀ (x : SmoothPart L (curveCoordinates A)) (hx : x.val.1 ∈ R.N.domain),
        (O.label i y).1 = R.φ ⟨x.val.1,hx⟩ →
        markedClass R.N x hx = g.value (χ₀ y) →
        let π := O.baseExpression i Sigma.fst R.T
        productEnergy config.N (harmonicPoint config.F V.c₁)
          (π y - π 0,(euclideanFiber g.n).symm (χ₀ y)) = globalEnergy genus ss K σ x := by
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
  obtain ⟨b,t,hb,ht,hr,_⟩ := actual_moving_fields (O:=O) (k:=i) (N:=R.T)
    (p:=Sigma.fst) ss σ (rep δ).pr hp (V.U 0) (V.r 0).property.1 hu' hΦ
    N.U config.m config.F (fun y => surfaceHomeo (a y)) lift (fun y => (T y).val) hm
    ((ha.and hl).mono fun _ h => ⟨h.1.1,h.2.1,h.2.2.1,h.2.2.2.1⟩)
    (Eventually.of_forall fun y => ⟨hj y,(M.r y).property.1⟩)
    hM (Eventually.of_forall (fun y => (T y).property.1)) hK N.p config.u hf (Eventually.of_forall N.reads)
  let π := O.baseExpression i Sigma.fst R.T
  have hπ : ContinuousAt π 0 := (O.base_analytic i Sigma.fst R.T hp).continuousAt
  have hsmall : ∀ᶠ y in 𝓝 0, admissible (config.F.m (π y - π 0)) 1 := by
    have h' : Tendsto (fun y => π y - π 0) (𝓝 0) (𝓝 0) := by
      simpa [Pi.sub_def] using (hπ.sub (continuousAt_const (y := π 0))).tendsto
    exact h'.eventually (uniform_small config.F)
  have hs : ∀ᶠ y in 𝓝 0,
      FramedAtlas.SignedFrame (N.U y) (rep δ).pr hg σ (g.value (χ₀ y)) (N.C y) := by
    filter_upwards [M.near] with y hy
    have h' := N.signed y
    rw [congrArg χ₀ hy] at h'
    exact h'
  have heq : ∀ᶠ y in 𝓝 0,
      ReadsSolution config.F V.c₁ (fun _ => b y)
        (fun _ i z => t y i z (b y i z))
        (π y - π 0,(euclideanFiber g.n).symm (χ₀ y)) := by
    filter_upwards [V.signed_frame (g:=g) χ₀ h₀ dχ hc₀ hu du he,hs,hsmall,hr]
      with y hy h'y hy' hr'
    exact V.solves_at (g:=g) χ₀ config.F y _ hy' (b y)
      (fun i z => t y i z (b y i z)) (N.l y) (M.r y).property.1 (N.U y) (hj y)
        (N.C y) hy h'y hr'
  let Z := config.withSolution b t hb ht heq
  refine ⟨Z,?_,?_⟩
  · exact hc.native_configuration_reading ss δ O i u (euclideanFiber g.n)
      χ₀ h₀ dχ hi (Pi.basisFun ℂ (Fin d)) V.l V.refineAtlas
      (fun w => V.C.c (V.xw w)) V.r V.labels V.represents V.U V.p V.J V.c₁
      (fun w => (V.fixed w).1) (V.U 0) Z a hf ha
  filter_upwards [M.near,hsmall,hr,heq,hs] with y hy hsmall' hr' heq' hs'
  intro x hx hproj hval _
  have hJ := V.refineAtlas.curveCompatible (hc.center_curve_compatible _)
  obtain ⟨N'⟩ := partition_exists (N.l y)
  refine (heq'.energy config.N).2.trans ?_
  refine (movingRead_norm config.F (π y - π 0) config.N N' hsmall'
    (FramedAtlas.smooth_mixed_coordinates hJ (hj y)) hr').trans ?_
  have hl' := N.refineAtlas y
  rw [hy,hproj] at hl'
  rw [← hval] at hs'
  exact (hc.global_signed_norm ss K σ x hx δ (N.l y) _ (N.U y) (N.C y) N' hl'
    (M.r y).property.1 hs').symm

end RadialCoordinates.Compatible
end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison.Universal
end
