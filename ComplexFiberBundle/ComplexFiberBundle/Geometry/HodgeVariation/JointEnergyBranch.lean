import ComplexFiberBundle.Geometry.HodgeVariation.MarkedEnergyConfiguration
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
    {κ : Type} {c : R.Base → κ → OpenPartialHomeomorph (CurveFiber f s) ℂ}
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

open ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation
open ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation.Connection.Product

variable {x₀ : R.actual ss}
    (q : MarkedPair (hc.negMap ss χ Hₛ) (R.actualPlots ss) (R.projection ss) R.N x₀)

def JointEnergyBranch (E : SmoothPart L (curveCoordinates A) → ℝ) : Prop :=
  let _ := R.top
  let _ : CompactSpace Σ₀ := FiberChart.compact (A.localChart s)
  let _ : T2Space Σ₀ := FiberChart.hausdorff (A.localChart s)
  let _ : ConnectedSpace Σ₀ := (genus s).choose_spec.2.1
  let hg₀ := (LieCharts.ofComplex e L).complexSemisimple ss
  let _ := hg₀.chartRing
  let _ := hg₀.chartAlgebra
  let α := fun y => (R.α y).symm
  ∃ δ : bundleLabels A genus L s ss,
    let P := toModel (SmoothModel.rep δ).pr
    let f₀ := Representatives.forget hg₀ c P
    let e₀ := Representatives.branchEquiv hg₀ c R.φ α P
    ∃ (O : FiniteSlices.{uO,_} (Representatives.ambient hg₀ c P))
      (i : O.I) (χ₀ : Coord (O.d i) → Coord q.g.n)
      (Z : NormalizedSlice.{uE,_,_,_,_,_,_,_,_}
          Σ₀ (κ × ℂ) G (rep δ).Total (hg₀.groupFrame B₀) O i Sigma.fst R.T χ₀),
      let _ := Z.config.nag
      let _ := Z.config.ns
      χ₀ 0 = 0 ∧ ContDiffAt ℝ ∞ χ₀ 0 ∧
      (∀ᶠ z in 𝓝 0, ∀ y, O.label i z = f₀ y →
        q.g.value (χ₀ z) = flatValue (hc.readSigned ss χ Hₛ ⟨δ,y⟩)) ∧
      ∃ (F : Coord q.C.D.dim → Coord (O.d i)) (τ : q.k.JointReading (Z.family.c 0)),
        F q.a.val = 0 ∧ AnalyticAt ℂ F q.a.val ∧
        (∀ v, τ.total v = Z.config.t.d (fderiv ℂ F q.a.val v)) ∧
        (∀ᶠ u in 𝓝 q.a, ∃ v, hc.toMarked ss (q.C.c u) = Sigma.mk δ v ∧
          F u.val ∈ O.U i ∧ O.label i (F u.val) = f₀ (e₀ v).val.1) ∧
        (∀ᶠ u in 𝓝 q.a,
          let y := F u.val
          let x := hc.negMap ss χ Hₛ (q.C.c u)
          let π := O.baseExpression i Sigma.fst R.T
          (O.label i y).1 = R.φ ⟨x.val.val.1,x.property⟩ ∧
          q.g.value (χ₀ y) = markedClass R.N x.val x.property ∧
          productEnergy Z.config.N (harmonicPoint Z.config.F Z.family.c)
            (π y - π 0,(euclideanFiber q.g.n).symm (χ₀ y)) = E x.val) ∧
        Z.config.Realizes τ q.g (euclideanFiber q.g.n) q.R ∧
      τ.MarkedTwist ∧ τ.ActualMetric E ∧
      (∀ v, q.k.ksTensor v = τ.ksMap (τ.π v)) ∧
      (∀ L, τ.IsResidual L ↔ ∀ μ, L μ = q.k.ksField μ)

theorem joint_energy_branch
    (K : Subgroup G) (σ : Cartan L K)
    (hh : AtOrigin ss Hₛ K σ)
    (ht : CharacterTest (R := R) (c := c) ss χ K σ)
    (hE : SmoothEnergy (globalEnergy (A:=A) genus ss K σ))
    (hp : let _ := R.top
          ProductReadout (R.bundleAtlas ss) c (hodgeGroup L) 1 (hc.jointRead ss χ Hₛ) R.T ∞)
    (hs : let _ := R.top
      let hg := (LieCharts.ofComplex e L).complexSemisimple ss
      let α := fun y => (R.α y).symm
      ∀ δ : bundleLabels A genus L s ss,
        let P := toModel (SmoothModel.rep δ).pr
        Representatives.RelativeCharts hg c R.φ α P R.M ∧
        ∃ (O : FiniteSlices.{uO,_} (Representatives.ambient hg c P))
          (h : Representatives.CenterCharts.{_,_,_,uE,u,0,0} hg c P O R.T),
          hc.OriginalSlices ss χ Hₛ K σ hh ht δ O h) :
    JointEnergyBranch.{u,v,uE,uO} hc ss χ Hₛ q (globalEnergy genus ss K σ) := by
  let _ := R.top
  let _ : CompactSpace Σ₀ := FiberChart.compact (A.localChart s)
  let _ : T2Space Σ₀ := FiberChart.hausdorff (A.localChart s)
  let _ : ConnectedSpace Σ₀ := (genus s).choose_spec.2.1
  let hg₀ := (LieCharts.ofComplex e L).complexSemisimple ss
  let _ := hg₀.chartRing
  let _ := hg₀.chartAlgebra
  obtain ⟨δ,hd⟩ := choose_germ.{u,v,0,uE,_,uO} hc ss χ Hₛ q.k q.g hp
    (congrArg (R.projection ss) q.point.symm)
  obtain ⟨hrel,O,h,he⟩ := hs δ
  obtain ⟨i,χ₀,hn,⟨v,hv₀,hv⟩,h₀,hχ,hc₀,⟨u,hu,du,hπ,hi⟩,hf⟩ := hd O hrel h
  let V := hc.framed_center ss χ Hₛ K σ hh ht δ O i h ⟨_,hv.symm⟩ u hu du
    (hπ.mono fun _ h => h.1)
  have hq := hc.moving_signed_class ss χ Hₛ K σ hh ht δ O i h ⟨_,hv.symm⟩ q.g χ₀ hc₀
  let M := Classical.choice (moving_label (hc:=hc) (σ:=σ) (δ:=δ) (i:=i) (g:=q.g) χ₀ hq)
  have ha := he i q.g χ₀ u hn ⟨_,hv.symm⟩ h₀ hχ hc₀ hu du hπ hi hq
  have hbase := Representatives.marked_base _ c _ O h i
  obtain ⟨config,hr,hconfig⟩ := MovingLabel.energy_configuration (g:=q.g)
    V χ₀ M hbase h₀ hχ.continuousAt hc₀ hu du (hπ.mono fun _ h => h.2) hi ha
  let Z : NormalizedSlice.{uE,_,_,_,_,_,_,_,_}
      Σ₀ (κ × ℂ) G (rep δ).Total (hg₀.groupFrame B₀) O i Sigma.fst R.T χ₀ :=
    ⟨⟨V.l,fun w => (V.U w).asPrincipal (rep δ).pr hg₀ B₀,
      V.p,V.J,V.c₁,fun w => (V.fixed w).2.2.1⟩,config,hr⟩
  let _ := config.nag
  let _ := config.ns
  obtain ⟨F,τ,hy,df,hτ,hl,hm⟩ := hf config.σ config.t
  obtain ⟨g,h₂,hg⟩ := genus s
  have hz := config.realizes τ q.g (euclideanFiber q.g.n)
    (Representatives.marked_base _ _ _ O h i) (V.fixed 0).2.2.1
    hy df.differentiableAt hτ h₀ hχ hm hg h₂ hr q.reset
  refine ⟨δ,O,i,χ₀,Z,h₀,hχ,hc₀,F,τ,hy,df,hτ,hl,?_,hz,
    τ.marked_twist hz.1,?_,τ.ksTensor_eq hz.1,τ.intrinsic_residue hz.1⟩
  · have t : Tendsto (fun u : q.C.D.Pts => F u.val) (𝓝 q.a) (𝓝 0) := by
      rw [← hy]
      exact df.continuousAt.tendsto.comp (continuous_subtype_val.tendsto q.a)
    filter_upwards [hl,hm,t.eventually hconfig] with z hlabel hm' hcfg
    intro y x π
    obtain ⟨v,hv,_,hl⟩ := hlabel
    have hb : (O.label i y).1 = R.φ ⟨x.val.val.1,x.property⟩ :=
      hc.label_projection ss χ Hₛ (O:=O) (i:=i) (z:=y) ⟨v,hv,hl⟩
    exact ⟨hb,hm' x.property,hcfg x.val x.property hb (hm' x.property).symm⟩
  have huψ : DifferentiableAt ℂ q.g.ψ (χ₀ 0) := by
    rw [h₀]
    exact q.g.h.differentiableAt
  have hslice : τ.Slice F config.t.d 0 χ₀ q.g.ψ :=
    τ.from_marked_classes q.g.value hy df.differentiableAt hτ
      (hχ.differentiableAt (by simp)) huψ (by rw [h₀]; exact q.g.value_spec) hm
  let x := hc.negMap ss χ Hₛ (q.C.c q.a)
  have hb : (O.label i 0).1 = R.φ ⟨x.val.val.1,x.property⟩ :=
    hc.label_projection ss χ Hₛ (O:=O) (i:=i) (z:=0) ⟨v,hv₀,hv⟩
  have hread := V.energy_readout (g:=q.g) χ₀ config.N x.val.val.1 x.property
    hb h₀ hχ.continuousAt hc₀ hu du (hπ.mono fun _ h => h.2)
  exact τ.actual_metric q.g hE h₀ hslice config.rates config.hitchin hread

end RadialCoordinates.Compatible
end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison.Universal
end
