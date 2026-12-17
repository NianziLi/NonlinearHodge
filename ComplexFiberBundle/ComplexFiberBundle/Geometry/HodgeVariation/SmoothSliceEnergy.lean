import ComplexFiberBundle.Geometry.HodgeVariation.MovingEnergyNorm
import ComplexFiberBundle.Geometry.HodgeVariation.NativeLabelProjection
import ComplexFiberBundle.Geometry.HodgeVariation.MarkedSignedNorm
import ComplexFiberBundle.Geometry.HodgeVariation.SmoothActualMarkedConfiguration
import ComplexFiberBundle.Geometry.HodgeVariation.SmoothMovingDensity
noncomputable section
open Set Filter
open scoped Topology ContDiff
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift.HiggsData
open ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault
namespace ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison.Universal

open ComplexFiberBundle.Geometry.HodgeVariation
open OrbitDefect OrbitDefect.BundleTypes OrbitDefect.Marked
open Isom
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6


open SurfaceMarking MarkedAtlas RadialMark DiskParametrix.Projective
open RelativeJoint.Coordinates
open ComplexFiberBundle.Geometry.Energy.HiggsJets
open OrbitDefect.BundleTypes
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

variable {C : GeometricChart (R.actualPlots ss)} {x : C.D.Pts}
    {D : QuotientChart L (curveCoordinates A)} {d₀ : D.D.Pts} {r : S}


local notation "Σ₀" => CurveFiber f s
local notation "B₀" => (Pi.basisFun ℂ (Fin d))
open ComplexFiberBundle.Geometry.PeriodMaps.FlatPeriods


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

variable {x₀ : R.actual ss}
    (q : MarkedPair (hc.negMap ss χ Hₛ) (R.actualPlots ss) (R.projection ss) R.N x₀)

theorem smooth_slice_energy
    (K : Subgroup G) (σ : Cartan L K)
    (hh : AtOrigin ss Hₛ K σ)
    (ht : CharacterTest (R := R) (c := c) ss χ K σ)
    (hp : let _ := R.top
          ProductReadout (R.bundleAtlas ss) c (hodgeGroup L) 1 (hc.jointRead ss χ Hₛ) R.T ∞)
    (hs : let _ := R.top
      let hg := (LieCharts.ofComplex e L).complexSemisimple ss
      let α := fun y => (R.α y).symm
      ∀ δ : bundleLabels A genus L s ss,
        let P := toModel (SmoothModel.rep δ).pr
        Representatives.RelativeCharts hg c R.φ α P R.M ∧
        ∃ (O : FiniteSlices.{uO,_} (Representatives.ambient hg c P))
          (h : Representatives.CenterCharts.{_,_,_,uE,u,w,0} hg c P O R.T),
          hc.SmoothSlices ss χ Hₛ K σ hh ht δ O h)
    (E : SmoothPart L (curveCoordinates A) → ℝ)
    (hE : hc.SignedNorm ss K σ E) :
    ∃ f : Coord q.C.D.dim → ℝ, ContDiffAt ℝ ∞ f q.a.val ∧
      ∀ᶠ u in 𝓝 q.a, f u.val = E (hc.negMap ss χ Hₛ (q.C.c u)).val := by
  let _ := R.top
  let _ : CompactSpace Σ₀ := FiberChart.compact (A.localChart s)
  let _ : T2Space Σ₀ := FiberChart.hausdorff (A.localChart s)
  let _ : ConnectedSpace Σ₀ := (genus s).choose_spec.2.1
  let hg₀ := (LieCharts.ofComplex e L).complexSemisimple ss
  let _ := hg₀.chartRing
  let _ := hg₀.chartAlgebra
  obtain ⟨δ,hd⟩ := choose_germ.{u,v,w,uE,_,uO} hc ss χ Hₛ q.k q.g hp
    (congrArg (R.projection ss) q.point.symm)
  obtain ⟨hrel,O,h,he⟩ := hs δ
  obtain ⟨i,χ₀,hn,⟨v,_,hv⟩,h₀,hχ,hc₀,⟨u,hu,du,hπ,hi⟩,hf⟩ := hd O hrel h
  let V := hc.framed_center ss χ Hₛ K σ hh ht δ O i h ⟨_,hv.symm⟩ u hu du
    (hπ.mono fun _ h => h.1)
  have hq := hc.moving_signed_class ss χ Hₛ K σ hh ht δ O i h ⟨_,hv.symm⟩ q.g χ₀ hc₀
  let M := Classical.choice (moving_label (hc:=hc) (σ:=σ) (δ:=δ) (i:=i) (g:=q.g) χ₀ hq)
  have ha := he i q.g χ₀ u hn ⟨_,hv.symm⟩ h₀ hχ hc₀ hu du hπ hi hq
  have hbase := Representatives.marked_base _ c _ O h i
  obtain ⟨config,T,N,b,d,hb,hd,hr⟩ := MovingLabel.smooth_configuration
    (g:=q.g) V χ₀ M hbase ha
  let _ := config.nag
  let _ := config.ns
  obtain ⟨F,τ,hy,df,_,hl,hg⟩ := hf config.σ config.t
  let π := O.baseExpression i Sigma.fst R.T
  have dπ : ContDiffAt ℝ ∞ π 0 :=
    (O.base_analytic i Sigma.fst R.T hbase).contDiffAt.restrict_scalars ℝ
  have hreg := smooth_moving_density config.F config.N π dπ hb hd
  have rebase {g : Coord (O.d i) → ℝ} (hg : ContDiffAt ℝ ∞ g 0) : ContDiffAt ℝ ∞ g (F q.a.val) := by
    rw [hy]
    exact hg
  have dF : ContDiffAt ℝ ∞ F q.a.val := df.contDiffAt.restrict_scalars ℝ
  refine ⟨_,(rebase hreg).comp _ dF,?_⟩
  have t : Tendsto (fun u : q.C.D.Pts => F u.val) (𝓝 q.a) (𝓝 0) := by
    rw [← hy]
    exact df.continuousAt.tendsto.comp (continuous_subtype_val.tendsto q.a)
  have hsmall : ∀ᶠ y in 𝓝 0, admissible (config.F.m (π y - π 0)) 1 := by
    have hh : Tendsto (fun y => π y - π 0) (𝓝 0) (𝓝 0) := by
      simpa [Pi.sub_def] using (dπ.continuousAt.sub (continuousAt_const (y := π 0))).tendsto
    exact hh.eventually (uniform_small config.F)
  filter_upwards [hl,hg,t.eventually M.near,t.eventually hsmall,t.eventually hr]
    with z hz hg' hnear hsmall' hr'
  let y := F z.val
  let x := hc.negMap ss χ Hₛ (q.C.c z)
  obtain ⟨v,hv,_,hl⟩ := hz
  have hproj : (O.label i (M.b y)).1 = R.φ ⟨x.val.val.1,x.property⟩ := by
    rw [show M.b y = y from hnear]
    exact hc.label_projection ss χ Hₛ (O:=O) (i:=i) (z:=y) ⟨v,hv,hl⟩
  have hsigned : FramedAtlas.SignedFrame (N.U y) (rep δ).pr hg₀ σ
      (markedClass R.N x.val x.property) (N.C y) := by
    rw [show markedClass R.N x.val x.property = q.g.value (χ₀ y) from (hg' x.property).symm]
    have h₁ := N.signed y
    rw [congrArg χ₀ (show M.b y = y from hnear)] at h₁
    exact h₁
  have hJ := V.refineAtlas.curveCompatible (hc.center_curve_compatible _)
  have hJ' := (N.refineAtlas y).curveCompatible (hc.center_curve_compatible _)
  obtain ⟨N'⟩ := partition_exists (N.l y)
  refine (movingRead_norm config.F (π y - π 0) config.N N' hsmall'
    (FramedAtlas.smooth_mixed_coordinates hJ hJ') hr').trans ?_
  have hl' := N.refineAtlas y
  rw [hproj] at hl'
  exact (hE x.val x.property δ (N.l y) _ (N.U y) (N.C y) N' hl'
    (M.r y).property.1 hsigned).symm

end RadialCoordinates.Compatible
end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison.Universal
end
