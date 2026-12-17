import ComplexFiberBundle.Geometry.HodgeVariation.SignedConfiguration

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
    (O : FiniteSlices.{uO,_} (Representatives.ambient
      ((LieCharts.ofComplex e L).complexSemisimple ss) c (toModel (SmoothModel.rep δ).pr)))
    (h : let _ := R.top
      Representatives.CenterCharts.{_,_,_,uE,u,w,0}
        ((LieCharts.ofComplex e L).complexSemisimple ss) c (toModel (SmoothModel.rep δ).pr) O R.T)

def ChartConditions
    (input :
      ∀ (i : O.I) {D : QuotientChart L (curveCoordinates A)} {d₀ : D.D.Pts}
        (g : ProductGerm.FiberCoordinates D s d₀)
        (u : EuclideanSpace ℂ (Fin g.n) → Coord (O.d i)),
        hc.SignedCenter ss χ Hₛ K σ δ O i u (Pi.basisFun ℂ (Fin d)) →
        (Coord (O.d i) → Coord g.n) → Prop) : Prop :=
  let _ := R.top
  let hg₀ := (LieCharts.ofComplex e L).complexSemisimple ss
  let f₀ := Representatives.forget hg₀ c (toModel (SmoothModel.rep δ).pr)
  ∀ (i : O.I) {D : QuotientChart L (curveCoordinates A)} {d₀ : D.D.Pts}
    (g : ProductGerm.FiberCoordinates D s d₀)
    (χ₀ : Coord (O.d i) → Coord g.n)
    (u : EuclideanSpace ℂ (Fin g.n) → Coord (O.d i)),
    let π₀ := O.baseExpression i Sigma.fst R.T
    let T₀ := euclideanFiber g.n
    Nonempty (FiniteSlices.CenterTangent.{_,_,uE,_,u,w,0} O i Sigma.fst R.T) →
    ∀ hmem : O.label i 0 ∈ range f₀,
    χ₀ 0 = 0 → ContDiffAt ℝ ∞ χ₀ 0 →
    (∀ᶠ z in 𝓝 0, ∀ y, O.label i z = f₀ y →
      g.value (χ₀ z) = flatValue (hc.readSigned ss χ Hₛ ⟨δ,y⟩)) →
    ∀ (hu : u 0 = 0) (du : ContinuousAt u 0),
    ∀ he : ∀ᶠ w in 𝓝 0, π₀ (u w) = π₀ 0 ∧ χ₀ (u w) = T₀ w,
    (∀ᶠ y in 𝓝 0, π₀ y = π₀ 0 → u (T₀.symm (χ₀ y)) = y) →
    input i g u (hc.framed_center ss χ Hₛ K σ hh ht δ O i h hmem u hu du
      (he.mono fun _ h => h.1)) χ₀

def MarkedConfigurations : Prop :=
  hc.ChartConditions ss χ Hₛ K σ hh ht δ O h
    (fun _ {_ _} _ _ V χ₀ => SignedCenter.MarkedConfiguration.{u,v,w,uE,uO} V χ₀)


theorem atlas_of_configurations
    (hs : let _ := R.top
      let hg := (LieCharts.ofComplex e L).complexSemisimple ss
      let α := fun y => (R.α y).symm
      ∀ δ : bundleLabels A genus L s ss,
        let P := toModel (SmoothModel.rep δ).pr
        Representatives.RelativeCharts hg c R.φ α P R.M ∧
        ∃ (O : FiniteSlices.{uO,_} (Representatives.ambient hg c P))
          (h : Representatives.CenterCharts.{_,_,_,uE,u,w,0} hg c P O R.T),
          hc.MarkedConfigurations ss χ Hₛ K σ hh ht δ O h) :
    CTWAtlas.{u,v,w,uE,uO} hc ss χ Hₛ := by
  let _ := R.top
  intro δ
  obtain ⟨hr,O,h,hs⟩ := hs δ
  refine ⟨hr,O,h,?_⟩
  intro i D d₀ g χ₀ u π₀ T₀ htan hmem h₀ dχ hc₀ hu du he hi
  let V := hc.framed_center ss χ Hₛ K σ hh ht δ O i h hmem u hu du
    (he.mono fun _ h => h.1)
  have hV : SignedCenter.MarkedConfiguration.{u,v,w,uE,uO} V χ₀ :=
    hs i g χ₀ u htan hmem h₀ dχ hc₀ hu du he hi
  exact V.marked_solution χ₀ h₀ dχ.continuousAt hi hV

end RadialCoordinates.Compatible
end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison.Universal
end
