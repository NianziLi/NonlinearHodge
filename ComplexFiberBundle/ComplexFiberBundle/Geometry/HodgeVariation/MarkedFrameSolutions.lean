import ComplexFiberBundle.Geometry.HodgeVariation.SignedFrameReading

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
def SignedCenter.FromReading : Prop :=
    let _ := R.top
    let _ : CompactSpace (CurveFiber f s) := FiberChart.compact (A.localChart s)
    let _ : T2Space (CurveFiber f s) := FiberChart.hausdorff (A.localChart s)
    let _ : ConnectedSpace (CurveFiber f s) := (genus s).choose_spec.2.1
    let hg := (LieCharts.ofComplex e L).complexSemisimple ss
    let _ := hg.chartRing
    let _ := hg.chartAlgebra
    ∀ config : RawCoordinates.{uE,_,_,_,_,_,_,_,_,_}
      O i Sigma.fst R.T V.c₁ (euclideanFiber g.n) χ₀,
      let _ := config.nag
      let _ := config.ns
      ∀ cs : ChartedSpace SurfaceMarking.Plane (CurveFiber f s),
      let _ := cs
      ∀ (o : SurfaceOrientation (CurveFiber f s)) (a : Coord (O.d i) → DirectDiffeo o)
        (v : Coord (O.d i) → FixedTensor (CurveFiber f s × G) ((Fin 2 → ℝ) × Coord d) (Coord d)),
        CentralForm (V.U 0) v config.u.form →
        (∀ᶠ y in 𝓝 0, config.m.α y = (surfaceHomeo (a y)).symm ∧
          isotopyClass o (a y) = isotopyClass o (MarkedMaps.unitMark o) ∧
          CTWLabel o (markedCurveCharts (surfaceHomeo (a y)) (c (O.label i y).1))
            (rep δ).A (v y) (O.label i y).2.val) →
        ∀ (r' : Coord (O.d i) →
          FixedTensor (CurveFiber f s × G) ((Fin 2 → ℝ) × Coord d) (Coord d))
          (l : Coord (O.d i) → CurveAtlas (CurveFiber f s) (κ × ℂ))
          (U' : ∀ y, FramedAtlas (rep δ).A (l y) (hodgeGroup L) (r' y))
          (p' : ∀ y, HiggsData ((U' y).asAdjoint (rep δ).pr hg))
          (C' : ∀ y, HitchinConnection (p' y) ((U' y).asJet (rep δ).pr hg)),
        (∀ᶠ y in 𝓝 0,
          (fixedPair (rep δ).A (hodgeGroup L) 1 (ℂ × Coord d) (r' y)) ∧
          (FramedAtlas.CurveCompatible (l y) (centralSurface A genus s)) ∧
          (FramedAtlas.SignedFrame (U' y) (rep δ).pr hg σ (g.value (χ₀ y)) (C' y))) →
        ∀ b t, RegularField V.l 0 b → RegularAdjoint V.l 0 t →
        (∀ᶠ y in 𝓝 0, MovingRead (p' y) (config.F.m ((O.baseExpression i Sigma.fst R.T) y - (O.baseExpression i Sigma.fst R.T) 0)) (b y)
          (fun i z => t y i z (b y i z))) →
        SignedCenter.MarkedConfiguration.{u,v,w,uE,uO} V χ₀

theorem SignedCenter.marked_of_reading
    (hp : let _ := R.top
      R.T.plots (O.dom i) (Sigma.fst ∘ O.w i))
    (h₀ : χ₀ 0 = 0) (dχ : ContinuousAt χ₀ 0)
    (hc₀ : ∀ᶠ z in 𝓝 0, ∀ y,
      O.label i z = Representatives.forget ((LieCharts.ofComplex e L).complexSemisimple ss)
        c (toModel (SmoothModel.rep δ).pr) y →
      g.value (χ₀ z) = flatValue (hc.readSigned ss χ Hₛ ⟨δ,y⟩))
    (hu : u 0 = 0) (du : ContinuousAt u 0)
    (he : ∀ᶠ w in 𝓝 0, χ₀ (u w) = euclideanFiber g.n w) :
    SignedCenter.FromReading.{u,v,w,uE,uO} (g:=g) V χ₀ := by
  unfold SignedCenter.FromReading
  intro top hCompact hT2 hConnected hg hring halg config nag ns cs _ o a v hf ha
    r' l U' p' C' hs b t hb ht hr
  have hπ : ContinuousAt (O.baseExpression i Sigma.fst R.T) 0 := (O.base_analytic i Sigma.fst R.T hp).continuousAt
  have hsmall : ∀ᶠ y in 𝓝 0, admissible (config.F.m ((O.baseExpression i Sigma.fst R.T) y - (O.baseExpression i Sigma.fst R.T) 0)) 1 := by
    have hh : Tendsto (fun y => (O.baseExpression i Sigma.fst R.T) y - (O.baseExpression i Sigma.fst R.T) 0) (𝓝 0) (𝓝 0) := by
      simpa [Pi.sub_def] using (hπ.sub (continuousAt_const (y := (O.baseExpression i Sigma.fst R.T) 0))).tendsto
    exact hh.eventually (uniform_small config.F)
  have heq : ∀ᶠ y in 𝓝 0,
      ReadsSolution config.F V.c₁ (fun _ => b y)
        (fun _ i z => t y i z (b y i z))
        ((O.baseExpression i Sigma.fst R.T) y - (O.baseExpression i Sigma.fst R.T) 0,(euclideanFiber g.n).symm (χ₀ y)) := by
    filter_upwards [V.signed_frame (g:=g) χ₀ h₀ dχ hc₀ hu du he, hs, hsmall, hr]
      with y hy h'y hy' hr'
    exact V.solves_at (g:=g) χ₀ config.F y _ hy' (b y)
      (fun i z => t y i z (b y i z)) (l y) h'y.1 (U' y) h'y.2.1 (C' y) hy h'y.2.2 hr'
  exact ⟨config.withSolution b t hb ht heq,cs,o,a,v,hf,ha⟩

end RadialCoordinates.Compatible
end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison.Universal
end
