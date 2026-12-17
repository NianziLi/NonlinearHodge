import ComplexFiberBundle.Geometry.HodgeVariation.OriginalCurveCharts
import ComplexFiberBundle.Geometry.HodgeVariation.ExtendedHiggsAtlas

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

open Marked.OpenRestriction

abbrev presentation := Presentation.ofAtlas (R.localAtlas ss) R.originalCharts

variable (A genus L s) in
abbrev ambient (b : S) :=
  Presentation.{u} ((Fin 2 → ℝ) × Coord d) (CurveFiber f b) G (CurveFiber f s × G)
    X (bundleLabels A genus L s ss)

variable (A genus L s) in
abbrev globalPlots (g : ∀ b, ambient A genus L s ss b) :=
  Marked.totalPlots (Presentation.atlas g) (Presentation.charts g) (hodgeGroup L) 1
    (Common.base A)

variable (A genus L s) in
abbrev globalSpace (g : ∀ b, ambient A genus L s ss b) :=
  Marked.Total (Presentation.atlas g) (Presentation.charts g) (hodgeGroup L) 1

/-- The original quotient over the open set has the subspace topology
in every ambient presentation extending it. Both directions preserve
test families, including the label of the principal bundle. -/
theorem open_restriction (g : ∀ b, ambient A genus L s ss b)
    (hg : ∀ t : ↥R.N.domain, g t.val = R.presentation ss t) :
    let _ := familyTopology (R.actualPlots ss)
    let _ := familyTopology (globalPlots A genus L s ss g)
    ∃ e : R.actual ss ≃ₜ {z : globalSpace A genus L s ss g // z.2.1 ∈ R.N.domain},
      (∀ z, (e z).val.1 = z.1 ∧ (e z).val.2.1 = R.projection ss z) ∧
      ∀ (Q : Parameter) (q : Q.Pts → R.actual ss), R.actualPlots ss Q q ↔
        globalPlots A genus L s ss g Q (fun t => (e (q t)).val) :=
  Presentation.over_open (X := fun b => CurveFiber f b)
    (R.presentation ss) (hodgeGroup L) 1 R.N.isOpen R.base_iff g hg

/-- The given local product is also a product on the actual inverse
image of the open set with its induced topology. -/
def OnPreimage :
    let _ := familyTopology (R.actualPlots ss)
    (R.actual ss ≃ₜ (↥R.N.domain × FiberSpace L (curveCoordinates A) s)) → Prop :=
  let _ := familyTopology (R.actualPlots ss)
  fun P => ∀ (g : ∀ b, ambient A genus L s ss b), (∀ t : ↥R.N.domain, g t.val = R.presentation ss t) →
    let _ := familyTopology (globalPlots A genus L s ss g)
    let D := {z : globalSpace A genus L s ss g // z.2.1 ∈ R.N.domain}
    ∃ (j : R.actual ss ≃ₜ D) (Q : D ≃ₜ (↥R.N.domain × FiberSpace L (curveCoordinates A) s)),
      (∀ z, (j z).val.1 = z.1 ∧ (j z).val.2.1 = R.projection ss z) ∧
      (∀ z, Q (j z) = P z) ∧ (∀ y, (Q y).1.val = y.val.2.1) ∧
      ∀ (W : Parameter) (q : W.Pts → R.actual ss), R.actualPlots ss W q ↔
        globalPlots A genus L s ss g W (fun t => (j (q t)).val)

theorem on_preimage :
    let _ := familyTopology (R.actualPlots ss)
    ∀ P : R.actual ss ≃ₜ (↥R.N.domain × FiberSpace L (curveCoordinates A) s),
      (∀ z, (P z).1.val = R.projection ss z) → R.OnPreimage ss P := by
  intro top P h g hg
  let _ := familyTopology (globalPlots A genus L s ss g)
  obtain ⟨j,hj,hp⟩ := R.open_restriction ss g hg
  refine ⟨j,j.symm.trans P,hj,fun z => congrArg P (j.symm_apply_apply z),?_,hp⟩
  intro y
  exact (h (j.symm y)).trans ((hj (j.symm y)).2.symm.trans
    (congrArg (fun z => z.val.2.1) (j.apply_symm_apply y)))

end RadialCoordinates

end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison.Universal
end