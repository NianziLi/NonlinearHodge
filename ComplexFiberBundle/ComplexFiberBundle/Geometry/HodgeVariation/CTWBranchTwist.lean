import ComplexFiberBundle.Geometry.HodgeVariation.CTWMarkedGerm
import ComplexFiberBundle.Geometry.HodgeVariation.NormalizedCTWSlice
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

def CTWAtlas : Prop :=
  let _ := R.top
  let _ : CompactSpace Σ₀ := FiberChart.compact (A.localChart s)
  let _ : T2Space Σ₀ := FiberChart.hausdorff (A.localChart s)
  let _ : ConnectedSpace Σ₀ := (genus s).choose_spec.2.1
  let hg₀ := (LieCharts.ofComplex e L).complexSemisimple ss
  let _ := hg₀.chartRing
  let _ := hg₀.chartAlgebra
  let α := fun y => (R.α y).symm
  ∀ δ : bundleLabels A genus L s ss,
    let P := toModel (SmoothModel.rep δ).pr
    let f₀ := Representatives.forget hg₀ c P
    Representatives.RelativeCharts hg₀ c R.φ α P R.M ∧
    ∃ O : FiniteSlices.{uO,_} (Representatives.ambient hg₀ c P),
      Representatives.CenterCharts.{_,_,_,uE,u,w,0} hg₀ c P O R.T ∧
      ∀ (i : O.I) {D : QuotientChart L (curveCoordinates A)} {d₀ : D.D.Pts}
        (g : ProductGerm.FiberCoordinates D s d₀)
        (χ₀ : Coord (O.d i) → Coord g.n)
        (u : EuclideanSpace ℂ (Fin g.n) → Coord (O.d i)),
        let π₀ := O.baseExpression i Sigma.fst R.T
        let T₀ := euclideanFiber g.n
        Nonempty (FiniteSlices.CenterTangent.{_,_,uE,_,u,w,0} O i Sigma.fst R.T) →
        O.label i 0 ∈ range f₀ →
        χ₀ 0 = 0 → ContDiffAt ℝ ∞ χ₀ 0 →
        (∀ᶠ z in 𝓝 0, ∀ y, O.label i z = f₀ y →
          g.value (χ₀ z) = flatValue (hc.readSigned ss χ Hₛ ⟨δ,y⟩)) →
        u 0 = 0 → ContinuousAt u 0 →
        (∀ᶠ w in 𝓝 0, π₀ (u w) = π₀ 0 ∧ χ₀ (u w) = T₀ w) →
        (∀ᶠ y in 𝓝 0, π₀ y = π₀ 0 → u (T₀.symm (χ₀ y)) = y) →
        Nonempty (NormalizedSlice.{uE,_,_,_,_,_,_,_,_}
          Σ₀ (κ × ℂ) G (rep δ).Total (hg₀.groupFrame B₀) O i Sigma.fst R.T χ₀)

variable {x₀ : R.actual ss}
    (q : MarkedPair (hc.negMap ss χ Hₛ) (R.actualPlots ss) (R.projection ss) R.N x₀)

def BranchTwist : Prop :=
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
        Z.config.Realizes τ q.g (euclideanFiber q.g.n) q.R

theorem branch_twist
    (hp : let _ := R.top
          ProductReadout (R.bundleAtlas ss) c (hodgeGroup L) 1 (hc.jointRead ss χ Hₛ) R.T ∞)
    (hs : CTWAtlas.{u,v,w,uE,uO} hc ss χ Hₛ) :
    BranchTwist.{u,v,w,uE,uO} hc ss χ Hₛ q := by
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
  obtain ⟨Z⟩ := he i q.g χ₀ u hn ⟨_,hv.symm⟩ h₀ hχ hc₀ hu du hπ hi
  let _ := Z.config.nag
  let _ := Z.config.ns
  obtain ⟨F,τ,hy,df,ht,hl,hr⟩ := hf Z.config.σ Z.config.t
  obtain ⟨g,h₂,hg⟩ := genus s
  refine ⟨δ,O,i,χ₀,Z,h₀,hχ,hc₀,F,τ,hy,df,ht,hl,?_⟩
  exact Z.config.realizes τ q.g (euclideanFiber q.g.n)
    (Representatives.marked_base _ _ _ O h i) (Z.family.kernel 0)
    hy df.differentiableAt ht h₀ hχ hr hg h₂ Z.reading q.reset

end RadialCoordinates.Compatible
end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison.Universal
end
