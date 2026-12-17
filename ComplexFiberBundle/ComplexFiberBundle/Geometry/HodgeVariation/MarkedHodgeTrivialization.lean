import ComplexFiberBundle.Geometry.HodgeVariation.MarkedHodgeFamily
import ComplexFiberBundle.Geometry.HodgeVariation.StandardBundleModel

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

namespace RadialCoordinates

variable {A genus L s} (R : RadialCoordinates A genus L s)
    (ss : SemisimpleGroup G)

/-- No restriction on the dimension model or the numbering of
charts of the original smooth principal bundle is needed. -/
theorem exhaustive (t : ↥R.N.domain) (P : Model.{u,w,l}
    (markedSurface (R.α t).symm (centralSurface A genus s)) (hodgeGroup L)) :
    ∃! δ : bundleLabels A genus L s ss,
      SmoothIsom P.A (familyAtlas R.N (R.bundleAtlas ss) R.φ R.α δ t) := by
  let _ : Nonempty (CurveFiber f t.val) := Common.fiber_nonempty genus t.val
  obtain ⟨Q,hQ⟩ := P.standardRepresentative (R.α t) (R.α t).surjective
  exact all_bundle_types ((LieCharts.ofComplex e L).complexSemisimple ss)
    (R.α t).symm P Q hQ


/-- On the marked open set of the actual projective family, the
relative Dolbeault quotient has a product chart with the central
de Rham fiber. The given Hodge correspondence Hₛ is used on the
preimage of s, and the comparison on every other fiber is read
by pullback of the marked flat class.

The geometric inputs are the smooth isomonodromic foliations on
the universal marked spaces of individual bundle types, the known
fixed-curve regularity on the two sides, and the indicated smooth
loci of the holomorphic Dolbeault fibration. -/
theorem marked_hodge_chart
    {κ : Type*}
    (c : R.Base → κ → OpenPartialHomeomorph (CurveFiber f s) ℂ)
    {Y : bundleLabels A genus L s ss → Type*}
    (χ : ∀ δ : bundleLabels A genus L s ss, ∀ b,
       Marked.GoodFiber (ℂ × Coord d) (rep δ).A (RadialCoordinates.fiberCharts c b)
         (hodgeGroup L) 1 ≃ Y δ)
    (Hₛ : R.center ss c ≃ FiberSpace L (curveCoordinates A) s) :
    let _ := R.top
    let J := R.bundleAtlas ss
    let C := RadialCoordinates.fiberCharts c
    let K := hodgeGroup L
    let π := sourceBase R.N J C K 1 R.φ R.α
    BranchFoliations J C K 1 R.T χ →
    VerticalReadout J C K 1 R.T (R.normalized ss c χ Hₛ) →
    HolomorphicSections A (R.plots ss c) π →
    (∀ u : ↥R.N.domain, FixedRegular π (R.plots ss c) u.val (R.onCurve ss c χ Hₛ u)) →
    (∀ z, ∃ D : GeometricChart (R.plots ss c), z ∈ range D.c) →
    let _ := familyTopology (R.plots ss c)
    IsOpen R.N.domain ∧ s ∈ R.N.domain ∧
    (∀ t : ↥R.N.domain, ∀ B : Model.{u,w,l}
      (markedSurface (R.α t).symm (centralSurface A genus s)) K,
      ∃! δ : bundleLabels A genus L s ss,
        SmoothIsom B.A (familyAtlas R.N J R.φ R.α δ t)) ∧
    ∃ P : R.dolbeault ss c ≃ₜ (↥R.N.domain × FiberSpace L (curveCoordinates A) s),
      (∀ z, (P z).1.val = π z) ∧
      (∀ x : R.center ss c, P x.val = (⟨s,R.N.mem⟩,Hₛ x)) ∧
      (∀ z, P z = (flatProduct R.N L).τ (R.comparison ss c χ Hₛ z)) ∧
      (∀ z : R.dolbeault ss c, ∀ y : FiberSpace L (curveCoordinates A) z.2.1.val,
        y.val = (R.comparison ss c χ Hₛ z).val ↔
          flatValue y = pullClass (LieCharts.ofComplex e L) (R.α z.2.1).symm (flatValue (P z).2)) ∧
      SmoothInCharts (R.comparison ss c χ Hₛ) (R.plots ss c) := by
  intro top J C K π hp hv hs hr hd
  refine ⟨R.N.isOpen,R.N.mem,R.exhaustive ss,?_⟩
  exact marked_hodge_product R.N J C K 1 R.φ R.α χ Hₛ R.M R.T genus ss R.hol R.classified
    R.formula ⟨hp,hv,hs,hr,hd⟩

end RadialCoordinates

end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison.Universal
end
