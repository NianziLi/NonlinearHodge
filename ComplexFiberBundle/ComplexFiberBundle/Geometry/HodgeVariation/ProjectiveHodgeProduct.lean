import ComplexFiberBundle.Geometry.HodgeVariation.OriginalCurveCharts

noncomputable section
open Set Filter
open scoped Topology ContDiff
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates

namespace ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison.Universal

set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2400000

open SurfaceMarking MarkedAtlas RadialMark DiskParametrix.Projective
open OrbitDefect OrbitDefect.BundleTypes
universe u v w l

variable {X : Type u} {S : Type v} {G : Type} [TopologicalSpace X] [TopologicalSpace S]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {d : ℕ} {e : OpenPartialHomeomorph G (Coord d)} {f : X → S}
    [T2Space G] [ConnectedSpace G]
    (A : SmoothProjectiveCurves f)
    (genus : ∀ r, ∃ g : ℕ, 2 ≤ g ∧ HasGenus (CurveFiber f r) g)
    (L : ComplexLieChart e) (s : S)


open SmoothModel

namespace RadialCoordinates.Compatible

variable {A genus L s} {R : RadialCoordinates A genus L s}
    {κ : Type*} {c : R.Base → κ → OpenPartialHomeomorph (CurveFiber f s) ℂ}
    (hc : R.Compatible c) (ss : SemisimpleGroup G)
    {Y : bundleLabels A genus L s ss → Type*}
    (χ : ∀ δ : bundleLabels A genus L s ss, ∀ b,
      Marked.GoodFiber (ℂ × Coord d) (rep δ).A (c b) (hodgeGroup L) 1 ≃ Y δ)
    (Hₛ : R.actualCenter ss ≃ FiberSpace L (curveCoordinates A) s)

abbrev atCenter := (hc.onCenter ss).symm.trans Hₛ

abbrev originalMap := (hc.toMarked ss).trans (R.comparison ss c χ (hc.atCenter ss Hₛ))

abbrev originalFixed (t : ↥R.N.domain) :=
  (ChangePlots.fiber (hc.toMarked ss)
    (sourceBase R.N (R.bundleAtlas ss) c (hodgeGroup L) 1 R.φ R.α) t.val).trans
      (R.onCurve ss c χ (hc.atCenter ss Hₛ) t)

theorem original_center : hc.originalFixed ss χ Hₛ ⟨s,R.N.mem⟩ = Hₛ := by
  apply Equiv.ext
  intro x
  change (R.onCurve ss c χ (hc.atCenter ss Hₛ) ⟨s,R.N.mem⟩) (hc.onCenter ss x) = _
  rw [R.center_value]
  exact congrArg Hₛ ((hc.onCenter ss).symm_apply_apply x)

/-- Both the topology and the differential hypotheses on the source
are those of the Higgs quotient in the original projective family
charts. Transport the geometric charts and the tests on each single
curve before applying the comparison in marked coordinates. -/
theorem projective_product :
    let _ := R.top
    let h := hc.atCenter ss Hₛ
    BranchFoliations (R.bundleAtlas ss) c (hodgeGroup L) 1 R.T χ →
    VerticalReadout (R.bundleAtlas ss) c (hodgeGroup L) 1 R.T (R.normalized ss c χ h) →
    HolomorphicSections A (R.actualPlots ss) (R.projection ss) →
    (∀ u : ↥R.N.domain, FixedRegular (R.projection ss) (R.actualPlots ss) u.val
      (hc.originalFixed ss χ Hₛ u)) →
    (∀ z, ∃ D : GeometricChart (R.actualPlots ss), z ∈ range D.c) →
    let _ := familyTopology (R.actualPlots ss)
    ∃ P : R.actual ss ≃ₜ (↥R.N.domain × FiberSpace L (curveCoordinates A) s),
      (∀ z, (P z).1.val = R.projection ss z) ∧
      (∀ x : R.actualCenter ss, P x.val = (⟨s,R.N.mem⟩,Hₛ x)) ∧
      (∀ z, P z = (flatProduct R.N L).τ (hc.originalMap ss χ Hₛ z)) ∧
      (∀ z : R.actual ss, ∀ y : FiberSpace L (curveCoordinates A) z.2.1.val,
        y.val = (hc.originalMap ss χ Hₛ z).val ↔
          flatValue y = pullClass (LieCharts.ofComplex e L) (R.α z.2.1).symm (flatValue (P z).2)) ∧
      SmoothInCharts (hc.originalMap ss χ Hₛ) (R.actualPlots ss) := by
  intro top h hp hv hs hr hd
  let π := sourceBase R.N (R.bundleAtlas ss) c (hodgeGroup L) 1 R.φ R.α
  let _ := familyTopology (R.actualPlots ss)
  let _ := familyTopology (R.plots ss c)
  have h₁ := ChangePlots.sections (hc.toMarked ss) (hc.test ss) π (A := A) hs
  have h₂ (t : ↥R.N.domain) := ChangePlots.fixed (hc.toMarked ss) (hc.test ss) π t.val
    (R.onCurve ss c χ h t) (hr t)
  have h₃ := ChangePlots.cover (hc.toMarked ss) (hc.test ss) hd
  obtain ⟨_,_,_,P,hp',hc',he,hf,hg⟩ :=
    RadialCoordinates.marked_hodge_chart.{u,v,0,0,_,_} R ss c χ h hp hv h₁ h₂ h₃
  refine ⟨(hc.marking ss).trans P,fun z => hp' (hc.toMarked ss z),?_,
    fun z => he (hc.toMarked ss z),fun z y => hf (hc.toMarked ss z) y,?_⟩
  · intro x
    exact (hc' (hc.onCenter ss x)).trans (congrArg (Prod.mk _)
      (congrArg Hₛ ((hc.onCenter ss).symm_apply_apply x)))
  intro C x B y hxy
  exact hg (ChangePlots.chart (hc.toMarked ss) (hc.test ss) C) x B y hxy

end RadialCoordinates.Compatible

end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison.Universal
end
