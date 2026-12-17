import ComplexFiberBundle.Geometry.PeriodMaps.CurveAnalyticComparison

/-!
# The polarized cotangent quotient and its realization on a family of curves

The general quotient and the charts used on curves have the very same
fiber, flat structure and holomorphic atlas. In the curve specialization a
marking describes what it means for this variation to be the given
integral Hodge variation of the family. The comparison is made on every
analytic test family, after any holomorphic base change, and on every
period chart. See `Curve.Represents` for the coordinate and pullback laws.
-/

noncomputable section
open Set Filter Topology TopologicalSpace
open scoped ContDiff Manifold TensorProduct
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open NzLean.VariationNonabelianHodgeStructure.PeriodCharts
open NzLean.VariationNonabelianHodgeStructure.PeriodCharts.Variation
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.HolomorphicConnections.TangentExtensionEvaluation
open NzLean.HolomorphicConnections.TangentExtensionEvaluation.GeometricLeray
open NonlinearHodge.PaperGeometry.MultiComplexRegularity
open ComplexFiberBundle.Geometry.PeriodMaps.DirectImage.RealPeriod.Cohomology
open ComplexFiberBundle.Geometry.PeriodMaps.DirectImage.RealPeriod.Cohomology.Flat
open ComplexFiberBundle.Geometry.PeriodMaps.DirectImage.RealPeriod.Cohomology.Picard
open ComplexFiberBundle.Geometry.PeriodMaps.DirectImage.RealPeriod.Cohomology.Torus
open ComplexFiberBundle.Geometry.PeriodMaps.DirectImage.RealPeriod.Cohomology.ScalarHiggs
open ComplexFiberBundle.Geometry.PeriodMaps.DirectImage.RelativeDifferential
open ComplexFiberBundle.Geometry.PeriodMaps.DirectImage
open ComplexFiberBundle.Geometry.PeriodMaps.DirectImage.RealPeriod.Cohomology.Curve

namespace ComplexFiberBundle.Geometry.PeriodMaps
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

/-- The quotient biholomorphisms and their analytic interpretation on curves.
The section identities hold on all commuting squares. For the identification
of the map germs with the moduli of the pullback family the square is
Cartesian in the analytic category. -/
theorem polarizedCotangentQuotient
    {S Es I : Type} {k : ℕ} [TopologicalSpace S] [TopologicalSpace (Point S k)]
    [NormedAddCommGroup Es] [NormedSpace ℂ Es] (V : Variation S Es I k) :
    ((∀ s, Function.Injective (fun m : ZVec k => (V.fiber s).p (integerIn k m)) ∧
        (∀ b, b ∈ periodGroup (V.fiber s) ↔
          ∃ m : ZVec k, (V.fiber s).p (integerIn k m) = b) ∧
        DiscreteTopology ↥(periodGroup (V.fiber s)) ∧
        Submodule.span ℝ (periodGroup (V.fiber s) : Set (PeriodCharts.D k)) = ⊤ ∧
        CompactSpace (PeriodCharts.D k ⧸ periodGroup (V.fiber s))) ∧
      (∀ x y, V.sumOrbit x = V.sumOrbit y ↔
        ∃ m : ZVec k, y = ⟨shift V.fiber m x.base, x.val⟩) ∧
      (∀ x, V.productEquiv (V.sumOrbit x) = ⟨orbitMap V.fiber x.base, x.val⟩) ∧
      V.quotientAtlas.topology = V.orbitSumTopology ∧
      (∀ (i : Sheet V) z, z ∈ (V.quotientAtlas.chart i).target →
        z ∈ (V.sumAtlas.chart i.id).target ∧
        (V.quotientAtlas.chart i).symm z = V.sumOrbit ((V.sumAtlas.chart i.id).symm z)) ∧
      V.quotientAtlas.Hol V.productAtlas V.productEquiv ∧
      V.productAtlas.Hol V.quotientAtlas V.productEquiv.symm ∧
      V.productAtlas.Hol V.cotangentAtlas V.cotangentEquiv ∧
      V.cotangentAtlas.Hol V.productAtlas V.cotangentEquiv.symm ∧
      (∀ (i j : Sheet V) (z : Es × PeriodCharts.D k), z ∈ i.e.target → i.e.symm z ∈ j.e.source →
        ∀ (l : Cov k) (v : PeriodCharts.D k), (V.dualFrame j (i.e.symm z) l)
          (fderiv ℂ (fun u : PeriodCharts.D k => (j.e (i.e.symm (z.1, u))).2) z.2 v) =
          V.dualFrame i (i.e.symm z) l v) ∧
      (∀ (x : LPoint (OrbitSpace V.fiber) (PeriodCharts.D k)) (v : PeriodCharts.H k),
        let a := V.fiber (orbitBase V.fiber x.base)
        (V.cotangentEquiv x).base = x.base ∧ (V.cotangentEquiv x).val (a.p v) = a.q v (a.j x.val))) ∧
    ∀ [ChartedSpace Es S] {X D : Type} [TopologicalSpace X] {f : X → S}
    [NormedAddCommGroup D] [NormedSpace ℂ D] [ChartedSpace D X]
    (hf : ContMDiff 𝓘(ℂ, D) 𝓘(ℂ, Es) ⊤ f) (family : SmoothProjectiveCurves f)
    [T2Space X] [RegularSpace X] [FiniteDimensional ℂ D] [FiniteDimensional ℂ Es]
    [IsManifold 𝓘(ℂ, D) 1 X] [IsManifold 𝓘(ℂ, Es) 1 S]
    (surj : ∀ x, Function.Surjective (mfderiv 𝓘(ℂ, D) 𝓘(ℂ, Es) f x))
    (dim : 1 = Module.finrank ℂ D - Module.finrank ℂ Es)
    {T Y Z F : Type} [TopologicalSpace T] [TopologicalSpace Y]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z] [FiniteDimensional ℂ Z]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    [T2Space Y] [RegularSpace Y] [ChartedSpace Z Y] [IsManifold 𝓘(ℂ, Z) 1 Y]
    [ChartedSpace F T] [IsManifold 𝓘(ℂ, F) 1 T]
    {h : Y → T} {g : T → S} {e : Y → X}
    (q : PullSquare f h e g)
    (hh : ContMDiff 𝓘(ℂ, Z) 𝓘(ℂ, F) ⊤ h)
    (he : ContMDiff 𝓘(ℂ, Z) 𝓘(ℂ, D) ⊤ e)
    (hg : ContMDiff 𝓘(ℂ, F) 𝓘(ℂ, Es) ⊤ g)
    (family' : SmoothProjectiveCurves h)
    (surj' : ∀ y, Function.Surjective (mfderiv 𝓘(ℂ, Z) 𝓘(ℂ, F) h y))
    (dim' : 1 = Module.finrank ℂ Z - Module.finrank ℂ F),
    (∀ (U W : Opens S) (i : U ≤ W) (a : ASections hf family surj dim W),
      picIso hf family surj dim U (restrictA hf family surj dim i a) =
        abSectionsWithRes family.continuous (degreeZeroGroup D family) i (picIso hf family surj dim W a)) ∧
    (∀ (W : Opens S) (a : ASections hf family surj dim W),
      picIso hh family' surj' dim' _
        (pullA hf family surj dim q hh he hg family' surj' dim' W a) =
      pullPicSections D family Z family' q he W (picIso hf family surj dim W a)) ∧
    (∀ (U W : Opens S) (i : U ≤ W) (a : ProductSections hf family surj dim W),
      dolIso hf family surj dim U (resPeriods hf family i a.1, restrictA hf family surj dim i a.2) =
        restrictHiggs hf family surj dim i (dolIso hf family surj dim W a)) ∧
    (∀ (W : Opens S) (a : ProductSections hf family surj dim W),
      dolIso hh family' surj' dim' _
        (pullPeriods hf family surj dim q hh he hg family' surj' dim' W a.1,
         pullA hf family surj dim q hh he hg family' surj' dim' W a.2) =
      pullHiggs hf family surj dim q hh he hg family' surj' dim' W
        (dolIso hf family surj dim W a)) ∧
    ∀ (m : Marking hf family V) (_ : AnalyticCartesian F D Z f h e g) (t : T),
      ∃ (P : PicGerm Z family' t ≃ V.OrbitGerm (testMap F g t) (center F t))
        (H : HiggsGerm hh family' t ≃ V.ProductGerm (testMap F g t) (center F t)),
        Represents surj dim q hh he hg family' surj' dim' m t P H := by
  refine ⟨V.periodCotangent,?_⟩
  intro _ X D _ f _ _ _ hf family _ _ _ _ _ _ surj dim
    T Y Z F _ _ _ _ _ _ _ _ _ _ _ _ _ _ h g e q hh he hg family' surj' dim'
  exact ⟨fun _ _ i a => picIso_restrict hf family surj dim i a,
    fun W a => picIso_pull hf family surj dim q hh he hg family' surj' dim' W a,
    fun _ _ i a => dolIso_restrict hf family surj dim i a,
    fun W a => dolIso_pull hf family surj dim q hh he hg family' surj' dim' W a,
    fun m hc t => analyticComparison surj dim q hh he hg family' surj' dim' hc m t⟩

end ComplexFiberBundle.Geometry.PeriodMaps
end
