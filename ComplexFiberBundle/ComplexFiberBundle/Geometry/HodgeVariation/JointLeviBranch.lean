import ComplexFiberBundle.Geometry.HodgeVariation.MarkedSourceSection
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

def JointLeviBranch (E : SmoothPart L (curveCoordinates A) → ℝ) : Prop :=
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
      (∀ L, τ.IsResidual L ↔ ∀ μ, L μ = q.k.ksField μ) ∧
      let r := R.projection ss x₀
      let b := (O.label i 0).1
      let π := O.baseExpression i Sigma.fst R.T
      let T₀ := euclideanFiber q.g.n
      ∃ (m : Coord (A.baseDimension r) → Coord (R.T.dim b))
        (ν : Coord (A.baseDimension r) × EuclideanSpace ℂ (Fin q.g.n) → q.C.D.Pts),
        let Φ := fun z => (ν z).val
        let e := fun z => E (hc.negMap ss χ Hₛ (q.C.c (ν z))).val
        m 0 = 0 ∧ AnalyticAt ℂ m 0 ∧
        (∀ᶠ x in 𝓝 r, ∀ hx, m ((Common.base A).c r x) =
          R.T.c b (R.φ ⟨x,hx⟩) - R.T.c b b) ∧
        Φ 0 = q.a.val ∧ ContDiffAt ℝ ∞ Φ 0 ∧ Function.Bijective (fderiv ℝ Φ 0) ∧
        (∀ᶠ z in 𝓝 0, q.k.Z (Φ z) = (z.1,q.g.ψ (T₀ z.2)) ∧
          π (F (Φ z)) - π 0 = m z.1 ∧ χ₀ (F (Φ z)) = T₀ z.2) ∧
        e =ᶠ[𝓝 (0,0)] productEnergy Z.config.N
          (harmonicPoint Z.config.F Z.family.c) ∘ Prod.map m id ∧
        ∀ l, RelativeOrthogonal τ q.g T₀ Φ e l ↔ τ.Orthogonal l

theorem joint_levi_branch
    (hs : SmoothInCharts (hc.negMap ss χ Hₛ) (R.actualPlots ss))
    (hbase : (hc.negMap ss χ Hₛ (q.C.c q.a)).val.val.1 = R.projection ss x₀)
    (E : SmoothPart L (curveCoordinates A) → ℝ)
    (h : JointEnergyBranch.{u,v,uE,uO} hc ss χ Hₛ q E) :
    JointLeviBranch.{u,v,uE,uO} hc ss χ Hₛ q E := by
  let _ := R.top
  let _ : CompactSpace Σ₀ := FiberChart.compact (A.localChart s)
  let _ : T2Space Σ₀ := FiberChart.hausdorff (A.localChart s)
  let _ : ConnectedSpace Σ₀ := (genus s).choose_spec.2.1
  let hg₀ := (LieCharts.ofComplex e L).complexSemisimple ss
  let _ := hg₀.chartRing
  let _ := hg₀.chartAlgebra
  obtain ⟨δ,O,i,χ₀,Z,h₀,dχ,hv,F,τ,hy,df,hτ,hl,hj,hz,hβ,hg,hks,hr⟩ := h
  let _ := Z.config.nag
  let _ := Z.config.ns
  refine ⟨δ,O,i,χ₀,Z,h₀,dχ,hv,F,τ,hy,df,hτ,hl,hj,hz,hβ,hg,hks,hr,?_⟩
  intro r b π T₀
  let H := hc.negMap ss χ Hₛ
  have hm : r ∈ R.N.domain := by
    change R.projection ss x₀ ∈ R.N.domain
    rw [← hbase]
    exact (H (q.C.c q.a)).property
  have hb : R.φ ⟨r,hm⟩ = b := by
    have hcent := hj.self_of_nhds.1
    rw [hy] at hcent
    exact (congrArg R.φ (Subtype.ext hbase.symm)).trans hcent.symm
  obtain ⟨m,hm₀,dm,hmap⟩ := R.center_phi r hm b hb
  obtain ⟨ν,hν,dν,hbij,tν,hcoord⟩ := q.k.source_section hs hbase q.g T₀
  let Φ := fun z => (ν z).val
  let e₁ := fun z => E (H (q.C.c (ν z))).val
  have ht : Tendsto (fun z => (H (q.C.c (ν z))).val.val.1) (𝓝 0) (𝓝 r) := by
    have h := (source_base_cont hs q.C q.a).tendsto.comp tν
    rw [hbase] at h
    exact h
  have tΦ : Tendsto Φ (𝓝 0) (𝓝 q.a.val) := hν ▸ dν.continuousAt.tendsto
  have tF : Tendsto (F ∘ Φ) (𝓝 0) (𝓝 0) := by
    rw [← hy]
    exact df.continuousAt.tendsto.comp tΦ
  have tχ : Tendsto (χ₀ ∘ F ∘ Φ) (𝓝 0) (𝓝 0) := by
    rw [← h₀]
    exact dχ.continuousAt.tendsto.comp tF
  have tT : Tendsto (fun z : Coord (A.baseDimension r) × EuclideanSpace ℂ (Fin q.g.n) =>
      T₀ z.2) (𝓝 0) (𝓝 0) := by
    simpa [Function.comp_def] using (T₀.continuous.comp continuous_snd).tendsto
      (0 : Coord (A.baseDimension r) × EuclideanSpace ℂ (Fin q.g.n))
  obtain ⟨U,hU,hi⟩ := q.g.value_injective
  have hread : ∀ᶠ z in 𝓝 0,
      π (F (Φ z)) - π 0 = m z.1 ∧ χ₀ (F (Φ z)) = T₀ z.2 := by
    filter_upwards [ht.eventually hmap,tν.eventually hj,hcoord,tχ.eventually hU,
      tT.eventually hU] with z hm h hc h₁ h₂
    obtain ⟨hx,hval,he⟩ := hc.2
    refine ⟨?_,hi h₁ h₂ (h.2.1.trans hval)⟩
    have h' := hm hx
    rw [he,← h.1] at h'
    exact h'.symm
  have heq : e₁ =ᶠ[𝓝 (0,0)] productEnergy Z.config.N
      (harmonicPoint Z.config.F Z.family.c) ∘ Prod.map m id := by
    filter_upwards [tν.eventually hj,hread] with z h hu
    have he := h.2.2
    change productEnergy Z.config.N (harmonicPoint Z.config.F Z.family.c)
      (π (F (Φ z)) - π 0,T₀.symm (χ₀ (F (Φ z)))) = e₁ z at he
    rw [hu.1,hu.2,T₀.symm_apply_apply] at he
    exact he.symm
  refine ⟨m,ν,hm₀,dm,hmap,hν,dν,hbij,
    (hcoord.and hread).mono fun _ h => ⟨h.1.1,h.2⟩,heq,?_⟩
  exact relative_orthogonal Z.config.N τ q.g Z.config.t T₀ Φ e₁ hz
    df.differentiableAt hτ hν (dν.differentiableAt (by simp)) hbij hy dm hm₀ hread heq

end RadialCoordinates.Compatible
end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison.Universal
end
