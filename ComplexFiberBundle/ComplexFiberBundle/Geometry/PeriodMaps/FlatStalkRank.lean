import ComplexFiberBundle.Geometry.PeriodMaps.LocallySplitDirectImage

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

variable (C : Type) [TopologicalSpace C]

def diagonalCode (a : diagonalCocycles ℂ C ℂ) : Code (complexCoeff C) ⊤ where
  rep x y := a.val (x,y)
  lift x _ := by
    refine ⟨fun z => a.val (x,z),?_⟩
    filter_upwards [a.property.2 x] with y hy
    refine ⟨-a.val (x,y),?_⟩
    filter_upwards [hy] with z hz
    change a.val (y,z) - a.val (x,z) = -a.val (x,y)
    rw [hz]
    abel

def diagonalCycles : diagonalCocycles ℂ C ℂ →ₗ[ℂ] TopOne C where
  toFun a := cls _ (diagonalCode C a)
  map_add' a b := cls_add _ (diagonalCode C a) (diagonalCode C b)
  map_smul' r a := cls_smul _ r (diagonalCode C a)

def diagonalMap : DiagonalHOne ℂ C ℂ →ₗ[ℂ] TopOne C := by
  refine (diagonalBoundaries ℂ C ℂ).liftQ (diagonalCycles C) ?_
  rintro a ⟨b,_,hb⟩
  apply LinearMap.mem_ker.mpr
  change cls _ (diagonalCode C a) = 0
  apply Eq.trans _ (cls_zero _)
  symm
  refine (eq_classes _ _).mpr ⟨b,fun x _ => ⟨-b x,?_⟩⟩
  filter_upwards [hb x] with y hy
  change a.val (x,y) - 0 - b y = -b x
  rw [hy]
  abel

theorem diagonalMap_injective [CompactSpace C] : Function.Injective (diagonalMap C) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x
  obtain ⟨a,rfl⟩ := (diagonalBoundaries ℂ C ℂ).mkQ_surjective x
  intro h
  change cls _ (diagonalCode C a) = 0 at h
  obtain ⟨b,hb⟩ := (eq_classes _ _).mp ((cls_zero _).trans h.symm)
  have hd (x : C) : a.val (x,x) = 0 := by
    have he := (a.property.2 x).self_of_nhds.self_of_nhds
    exact (left_eq_add.mp he)
  have he (x : C) : ∀ᶠ y in 𝓝 x, a.val (x,y) = b y - b x := by
    obtain ⟨r,hr⟩ := hb x trivial
    have h₁ := hr.self_of_nhds
    change a.val (x,x) - 0 - b x = r at h₁
    filter_upwards [hr] with y hy
    change a.val (x,y) - 0 - b y = r at hy
    rw [hd] at h₁
    linear_combination hy - h₁
  exact (diagonalClass_zero_iff _ _ _ a).mpr
    ⟨b,finite_range_of_diagonal_potential a b he,he⟩

def tensorEquiv (R : Type) [CommRing R] [Algebra ℂ R] [Module.IsTorsionFree ℤ R] :
    R ⊗[ℂ] DiagonalHOne ℂ C ℂ ≃ₗ[R] DiagonalHOne R C R :=
  (((diagonalExtension C ℂ).symm.baseChange ℂ R _ _).trans
    (TensorProduct.AlgebraTensorModule.cancelBaseChange ℤ ℂ R R _)).trans
    (diagonalExtension C R)

variable {S X : Type} [TopologicalSpace S] [TopologicalSpace X] {f : X → S}
  (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E S]

def constantsMap (s : S) : ℂ →+* AnalyticStalk E s where
  toFun z := ⟨↑(fun _ : S => z),(analyticGerms_iff E s _).mpr
    (Eventually.of_forall fun _ => contMDiffAt_const)⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

/-- The stalk has a finite free presentation, with the upper bound obtained
by embedding diagonal cohomology in the unrestricted-function resolution. -/
theorem free_bound (family : SmoothProjectiveCurves f) (s : S)
    [FiniteDimensional ℂ (TopOne (CurveFiber f s))] :
    ∃ n : ℕ, n ≤ Module.finrank ℂ (TopOne (CurveFiber f s)) ∧
      Nonempty (holomorphic E (productsOfCurve family) s ≃ₗ[AnalyticStalk E s]
        (Fin n → AnalyticStalk E s)) := by
  let _ : CompactSpace (CurveFiber f s) := (CompactFamilyCharts.compact_regular family s).1
  let _ : Algebra ℂ (AnalyticStalk E s) := (constantsMap E s).toAlgebra
  let D := DiagonalHOne ℂ (CurveFiber f s) ℂ
  let _ : FiniteDimensional ℂ D :=
    FiniteDimensional.of_injective _ (diagonalMap_injective (CurveFiber f s))
  let b := (Module.finBasis ℂ D).baseChange (AnalyticStalk E s)
  refine ⟨Module.finrank ℂ D,
    LinearMap.finrank_le_finrank_of_injective (diagonalMap_injective (CurveFiber f s)),?_⟩
  exact ⟨((linearCoords (productsOfCurve family) (analytic_local E)
    (analyticCoordinates E) s).trans (tensorEquiv (CurveFiber f s)
    (AnalyticStalk E s)).symm).trans b.equivFun⟩

end Flat
end ComplexFiberBundle.Geometry.PeriodMaps.DirectImage.RealPeriod.Cohomology
end
