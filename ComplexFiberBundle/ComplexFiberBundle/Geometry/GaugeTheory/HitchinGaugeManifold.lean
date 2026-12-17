import ComplexFiberBundle.Geometry.GaugeTheory.HitchinAdjointSection

/-! # From radial gauge formulas to smooth sections on a manifold -/

noncomputable section

open Bundle Set Filter CategoryTheory
open scoped Manifold Topology ContDiff

namespace NonlinearHodge.PaperGeometry.RelativeHolonomy

variable {M E A : Type*} [TopologicalSpace M] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [ChartedSpace E M] [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

/-- The pointwise gauge is smooth at a point when the recovered
transport and its variation agree with radial transport on a coordinate
neighborhood. This transfers the coordinate calculation to the manifold. -/
theorem contMDiffAt_groupoidGauge_of_radialChart
    (D : TransportVariation (FundamentalGroupoid M) A) (z : FundamentalGroupoid M → A)
    (gauge : ∀ {p r : FundamentalGroupoid M} (P : p ⟶ r),
      D.variation P = z r * (D.transport P : A) - (D.transport P : A) * z p)
    (x : M) (domain : Set E) (openDomain : IsOpen domain) (center : chartAt E x x ∈ domain)
    (a h : C(E,E →L[ℝ] A)) (ha : ContDiffOn ℝ ∞ a domain) (hh : ContDiffOn ℝ ∞ h domain)
    (paths : ∀ y ∈ domain, ∀ᶠ v in 𝓝 (0 : E),
      ∃ P : (FundamentalGroupoid.equiv M).symm ((chartAt E x).symm y) ⟶
          (FundamentalGroupoid.equiv M).symm ((chartAt E x).symm (y + v)),
        ↑(D.transport P) = radialTransport a y v ∧
        D.variation P = radialTransportVariation a h y v) :
    ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,A) ∞ (fun y : M => -(z ((FundamentalGroupoid.equiv M).symm y))) x := by
  let e := chartAt E x
  let point : E → FundamentalGroupoid M := fun y => (FundamentalGroupoid.equiv M).symm (e.symm y)
  let value : M → A := fun y => -(z ((FundamentalGroupoid.equiv M).symm y))
  have dx (y : E) (hy : y ∈ domain) :
      HasFDerivAt (fun t => z (point t)) (gaugeDerivative (a y) (h y) (z (point y))) y :=
    hasFDerivAt_gauge_of_radialPaths D point z gauge a h y (paths y hy)
  have hcoord : ContDiffAt ℝ ∞ (value ∘ e.symm) (e x) :=
    ((contDiffOn_gauge_of_covariant_derivative domain openDomain a h
      (fun y => z (point y)) ha hh dx).neg (e x) center).contDiffAt
        (openDomain.mem_nhds center)
  have hx : x ∈ e.source := mem_chart_source E x
  have near : value =ᶠ[𝓝 x] (value ∘ e.symm) ∘ e := by
    filter_upwards [e.open_source.mem_nhds hx] with y hy
    change value y = value (e.symm (e y))
    rw [e.left_inv hy]
  have continuous : ContinuousAt value x :=
    (hcoord.continuousAt.comp (e.continuousAt hx)).congr_of_eventuallyEq near
  apply contMDiffAt_iff.mpr
  refine ⟨continuous,?_⟩
  simpa [value,e,mfld_simps] using hcoord.contDiffWithinAt (s := range (𝓘(ℝ,E) : ModelWithCorners ℝ E E))

end NonlinearHodge.PaperGeometry.RelativeHolonomy
