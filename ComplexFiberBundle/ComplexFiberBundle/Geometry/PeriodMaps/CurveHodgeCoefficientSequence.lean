import ComplexFiberBundle.Geometry.PeriodMaps.RelativePeriodOperations

noncomputable section
open Set Filter Topology TopologicalSpace
open scoped ContDiff Manifold
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.HolomorphicConnections.TangentExtensionEvaluation
open NzLean.HolomorphicConnections.TangentExtensionEvaluation.GeometricLeray
open NonlinearHodge.PaperGeometry.MultiComplexRegularity
namespace ComplexFiberBundle.Geometry.PeriodMaps.DirectImage.RealPeriod.Cohomology
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 250000

open scoped TensorProduct
open LocalSheaf
namespace Flat

open MovingData
variable {S X D E : Type} [TopologicalSpace S] [TopologicalSpace X] {f : X → S}
  [NormedAddCommGroup D] [NormedSpace ℂ D] [ChartedSpace D X]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E S]
  (hf : ContMDiff 𝓘(ℂ,D) 𝓘(ℂ,E) ⊤ f) (family : SmoothProjectiveCurves f)
  [T2Space X] [FiniteDimensional ℂ D] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,D) 1 X] [IsManifold 𝓘(ℂ,E) 1 S]
  (surj : ∀ x, Function.Surjective (mfderiv 𝓘(ℂ,D) 𝓘(ℂ,E) f x))
  (dim : 1 = Module.finrank ℂ D - Module.finrank ℂ E)


open NonlinearHodge.PaperGeometry
open RelativeDifferential

/-- The fiber of the first image consists of period classes of
holomorphic one-forms on the fiber. Moreover *every* such class is the
specialization of a period of a relative holomorphic form. -/
def HodgeFiberImage : Prop :=
  ∃ (W : CoverDolbeault.OpenCover X X)
    (k : AdaptedFrames.Atlas (E := D) (B := E) f W (Coord 1))
    (hk : k.InverseHolomorphic), ∀ s,
    letI : ChartedSpace (Coord 1) (CurveFiber f s) := k.fiberChartedSpace s
    letI : IsManifold 𝓘(ℂ,Coord 1) ∞ (CurveFiber f s) :=
      k.fiber_isManifold_of_inverseHolomorphic s hk
    ∀ u : TopOne (CurveFiber f s),
      (∃! w : CurveDifferentials (CurveFiber f s), curvePeriods w = u) ↔
      ∃ (U : Opens S) (hu : s ∈ U)
        (w : Omega D E f (preOpen hf.continuous U)),
        evalFlat (E := E) family hu (periods D E family hf surj dim U w) = u

theorem hodge_fiber_image : HodgeFiberImage hf family surj dim := by
  obtain ⟨W,k,hk,im⟩ := (holomorphic_hodge_bundles hf family surj dim).2
  refine ⟨W,k,hk,fun s => ?_⟩
  let _ : ChartedSpace (Coord 1) (CurveFiber f s) := k.fiberChartedSpace s
  let _ : IsManifold 𝓘(ℂ,Coord 1) ∞ (CurveFiber f s) :=
    k.fiber_isManifold_of_inverseHolomorphic s hk
  let _ : CompactSpace (CurveFiber f s) := (CompactFamilyCharts.compact_regular family s).1
  intro u
  apply Iff.trans _ (im s u)
  have hz : zeroO 1 (CurveFiber f s) = (0 : HolOne 1 (CurveFiber f s)) := cls_zero _
  have h := curve_kernel (C := CurveFiber f s) u
  rw [hz] at h
  exact h.symm

/-- The quantifier ranges over holomorphic cartesian squares of smooth
projective curve families. The isomorphisms act on the given total
spaces. Projection from a flat class, projection from an integral
class, and the map from differentials all commute with pullback. -/
def Compatible : Prop :=
  ∀ {T Y Z F : Type} [TopologicalSpace T] [TopologicalSpace Y]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z] [FiniteDimensional ℂ Z]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    [T2Space Y] [ChartedSpace Z Y] [IsManifold 𝓘(ℂ,Z) 1 Y]
    [ChartedSpace F T] [IsManifold 𝓘(ℂ,F) 1 T]
    {h : Y → T} {g : T → S} {e : Y → X}
    (q : PullSquare f h e g)
    (hh : ContMDiff 𝓘(ℂ,Z) 𝓘(ℂ,F) ⊤ h)
    (he : ContMDiff 𝓘(ℂ,Z) 𝓘(ℂ,D) ⊤ e)
    (hg : ContMDiff 𝓘(ℂ,F) 𝓘(ℂ,E) ⊤ g)
    (_hc : AnalyticCartesian F D Z f h e g)
    (family' : SmoothProjectiveCurves h)
    (surj' : ∀ y, Function.Surjective (mfderiv 𝓘(ℂ,Z) 𝓘(ℂ,F) h y))
    (dim' : 1 = Module.finrank ℂ Z - Module.finrank ℂ F),
    HodgeChange q hf hh he hg family family' ∧
    QuotientChange hf family surj dim q hh he hg family' surj' dim' ∧
    (∀ (V : Opens S) (w : Omega D E f (preOpen q.hf V)),
      flatPull E family F family' q hg V (periods D E family hf surj dim V w) =
        periods Z F family' hh surj' dim' (along g q.hg V)
          (omegaPull D E hf Z F q hg he hh surj dim V w)) ∧
    ∀ (V : Opens S) (x : flatSections E family V),
      q.pullSections (PullSquare.ox D Z he) V (hodgeMap D E family hf V x) =
        hodgeMap Z F family' hh (along g q.hg V) (flatPull E family F family' q hg V x)

theorem compatible : Compatible hf family surj dim := by
  intro T Y Z F _ _ _ _ _ _ _ _ _ _ _ _ _ h g e q hh he hg hc family' surj' dim'
  refine ⟨hodgeBundleBaseChange q hf hh he hg hc surj dim family surj' dim' family',
    quotient_change hf family surj dim q hh he hg family' surj' dim' hc,?_,?_⟩
  · intro V w
    exact periods_pull (D := D) (E := E) (family := family) (hf := hf) (surj := surj)
      (dim := dim) (Z := Z) (F := F) (family' := family') (q := q) (hg := hg)
      (he := he) (hh := hh) (surj' := surj') (dim' := dim') V w
  · intro V x
    exact hodgeMap_pull (D := D) (E := E) (family := family) (hf := hf) (Z := Z) (F := F)
      (family' := family') (q := q) (hg := hg) (he := he) (hh := hh) V x

/-- Exactness and the integral coefficient formula on an arbitrary
open. The locally split assertion is given by `LocalFrames` below. -/
def ExactOn (V : Opens S) : Prop :=
  Function.Injective (periods D E family hf surj dim V) ∧
  Function.Injective (inclusion hf family V) ∧
  LinearMap.range (inclusion hf family V) = LinearMap.ker (hodgeLinear D E family hf V) ∧
  (∀ w, inclusion hf family V (periodsEquiv hf family surj dim V w) =
      periods D E family hf surj dim V w) ∧
  (∀ (A B : ↥((ring_O E).sectionRing V))
    (u v : Omega D E f (preOpen hf.continuous V)),
    let P := periodsEquiv hf family surj dim V
    let w := P.symm (linComb A B (P u) (P v))
    ∀ x (c : RelativeCurve.Projection D E f x) z (hz : f z ∈ V),
      z ∈ c.c.source →
        w.coeff x c z =
          analyticValue E (f z) (A.val ⟨f z,hz⟩) * u.coeff x c z +
          analyticValue E (f z) (B.val ⟨f z,hz⟩) * v.coeff x c z) ∧
  (∀ x : flatModule E family V, x ∈ LinearMap.ker (hodgeLinear D E family hf V) ↔
    ∃! w : Omega D E f (preOpen hf.continuous V), periods D E family hf surj dim V w = x) ∧
  (∀ u : integralSections family V,
    (∀ s : V, (unitIntegral E family V u).val s =
      (1 : AnalyticStalk E s.val) ⊗ₜ[ℤ] (show lattice (productsOfCurve family) s.val from u.val s)) ∧
    hodgeMap D E family hf V (unitIntegral E family V u) =
      (integerToOx D family.continuous).mapSections family.continuous V u) ∧
  (∀ (U : Opens S) (i : U ≤ V) (w : Omega D E f (preOpen hf.continuous V)),
    periods D E family hf surj dim U (Omega.res (pre_le hf.continuous i) w) =
      restrict i (periods D E family hf surj dim V w)) ∧
  (∀ (U : Opens S) (i : U ≤ V) (x : flatSections E family V),
    hodgeMap D E family hf U (restrict i x) =
      continuousRes hf.continuous i (hodgeMap D E family hf V x))

omit [T2Space X] in
theorem exact_on (V : Opens S) : ExactOn hf family surj dim V := by
  have h := relativeHodgeKernel D E family hf surj dim V
  exact ⟨h.1,inclusion_injective hf family V,inclusion_exact hf family V,
    periodsEquiv_apply hf family surj dim V,periodsEquiv_coeff hf family surj dim V,
    periods_kernel_linear D E family hf surj dim V,
    h.2.2⟩

/-- Relative Hodge sequence of a smooth projective family of curves.
The middle bundle is presented by integral scalar extension and by
inverse-image coefficients. The period injection is an isomorphism
onto the first Hodge subbundle. The canonical quotient is an isomorphism
of holomorphic sheaves, sends the projected lattice onto the coefficient
image, and is natural under analytic base change. -/
theorem curveHodgeCoefficientSequence :
    Realizes (OReg E) (sourceReg E (productsOfCurve family)) (HReg E (productsOfCurve family))
      (scalarMap E (productsOfCurve family)) ∧
    (∀ V, ExactOn hf family surj dim V) ∧
    (∀ s, LocalFrames hf family surj dim s) ∧
    HodgeFiberImage hf family surj dim ∧
    (∀ s, Function.Surjective (analyticToOxLinear E D hf (productsOfCurve family) s)) ∧
    Realizes (OReg E) (quotientReg hf family) (oxReg E D hf)
      (quotientEquiv hf family surj dim) ∧
    (∀ s x, quotientEquiv hf family surj dim s (Submodule.Quotient.mk x) =
      analyticToOxLinear E D hf (productsOfCurve family) s x) ∧
    (∀ s, quotientEquiv hf family surj dim s '' Set.range (latticeProjection hf family s) =
      Set.range (mapIntToOx E D hf (productsOfCurve family) s)) ∧
    Compatible hf family surj dim :=
  ⟨eta_iso E (productsOfCurve family),exact_on hf family surj dim,
    (holomorphic_hodge_bundles hf family surj dim).1,hodge_fiber_image hf family surj dim,
    fun s => (locally_split_direct_image hf family surj dim s).1,
    quotient_realizes hf family surj dim,quotientEquiv_mk hf family surj dim,
    quotient_lattice hf family surj dim,compatible hf family surj dim⟩

end Flat
end ComplexFiberBundle.Geometry.PeriodMaps.DirectImage.RealPeriod.Cohomology
end
