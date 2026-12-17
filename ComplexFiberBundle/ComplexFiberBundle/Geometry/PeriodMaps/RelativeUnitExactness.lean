import ComplexFiberBundle.Geometry.PeriodMaps.DegreeZeroPicardSections
import ComplexFiberBundle.Geometry.PeriodMaps.LatticeGermAddition

noncomputable section
open Filter Topology TopologicalSpace Set
open scoped Manifold TensorProduct
open NonlinearHodge.PaperGeometry.Submersion
open NzLean.HolomorphicConnections.TangentExtensionEvaluation
open NzLean.HolomorphicConnections.TangentExtensionEvaluation.GeometricLeray
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates

namespace ComplexFiberBundle.Geometry.PeriodMaps.DirectImage
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable (D : Type) [NormedAddCommGroup D] [NormedSpace ℂ D]
  {X : Type} [TopologicalSpace X] [ChartedSpace D X]
  {S : Type} [TopologicalSpace S] {f : X → S} {U : Opens X}


variable (E : Type) [FiniteDimensional ℂ D] [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,D) 1 X] [ChartedSpace E S] [IsManifold 𝓘(ℂ,E) 1 S]
  [RegularSpace X] (family : SmoothProjectiveCurves f)
  (hf : ContMDiff 𝓘(ℂ,D) 𝓘(ℂ,E) ⊤ f)
  (surj : ∀ x, Function.Surjective (mfderiv 𝓘(ℂ,D) 𝓘(ℂ,E) f x))

/-- The exponential viewed on the structure-sheaf cohomology module. -/
def exponential (s : S) : oxGerm E D hf s →+ PicGerm D family s :=
  (expPicGerm D family s).comp (oxAbEquiv E D hf s).toAddMonoidHom

include surj in
theorem exact_on_stalks (s : S) :
    Function.Injective (intOxHom E D hf (productsOfCurve family) s) ∧
    Function.Exact (intOxHom E D hf (productsOfCurve family) s)
      (exponential D E family hf s) ∧
    Function.Surjective (exponential D E family hf s) := by
  refine ⟨?_,?_,?_⟩
  · exact fun _ _ e => integerToOx_injective D E family hf surj s e
  · intro a
    exact expPicGerm_exact D family s (oxAbEquiv E D hf s a)
  · exact (expPicGerm_surjective D family s).comp (oxAbEquiv E D hf s).surjective

omit [RegularSpace X] in
include surj in
theorem good_relative_class {V : Opens S}
    (p : Code (unitCoeff D X) (preOpen family.continuous V)) :
    GoodBaseClass family.continuous (unitCoeff_pull E D hf)
      (degreeZeroAt D family.continuous) V
      (classModuloBase family.continuous (unitCoeff_pull E D hf) V (clQ p)) ↔
    ∀ s ∈ V, ∀ c : ConnectedComponents (CurveFiber f s),
      FiberChernZero D p (componentPart {x | f x = s} c) := by
  unfold GoodBaseClass
  apply forall_congr'
  intro s
  apply forall_congr'
  intro hs
  rw [baseQuotientStalkEquiv_open]
  exact degreeZero_components D E hf surj hs p

omit [FiniteDimensional ℂ D] [IsManifold 𝓘(ℂ,D) 1 X] in
/-- The integral map and exponential commute with pullback. No
transversality or local-invertibility condition on the test map is used. -/
theorem exponential_natural {Y T : Type} [TopologicalSpace Y] [TopologicalSpace T]
    [RegularSpace Y] {h : Y → T} {e : Y → X} {g : T → S}
    (Z : Type) [NormedAddCommGroup Z] [NormedSpace ℂ Z] [ChartedSpace Z Y]
    (other : SmoothProjectiveCurves h)
    (q : PullSquare f h e g) (he : ContMDiff 𝓘(ℂ,Z) 𝓘(ℂ,D) ⊤ e) :
    (∀ t (a : abGerm q.hf (integralCoeff f) (g t)),
      pullAbGerm q (PullSquare.ox D Z he) t (integralProjection D family _ a) =
        integralProjection Z other t
          (pullAbGerm q (q.inv integerCoordinates integerCoordinates (pullsIntegerGerms g q.hg)) t a)) ∧
    (∀ t (a : abGerm q.hf (oxCoeff D X) (g t)),
      pullPicGerm D family Z other q he t (expPicGerm D family (g t) a) =
        expPicGerm Z other t (pullAbGerm q (PullSquare.ox D Z he) t a)) ∧
    (∀ V (a : abSections q.hf (oxCoeff D X) V),
      pullPicSections D family Z other q he V (expPicSections D family V a) =
        expPicSections Z other _ (pullAbSections q (PullSquare.ox D Z he) V a)) :=
  ⟨integralProjection_pull D family Z other q he,expPicGerm_pull D family Z other q he,
    expPicSections_pull D family Z other q he⟩

include surj in
/-- Relative exponential exactness. The Picard term is the sheafification
of the quotient by base bundles. The local and global kernel statements
and the local surjectivity assertion are all explicit. -/
theorem relativeUnitExactness :
    (∀ s, Function.Injective (intOxHom E D hf (productsOfCurve family) s) ∧
      Function.Exact (intOxHom E D hf (productsOfCurve family) s)
        (exponential D E family hf s) ∧
      Function.Surjective (exponential D E family hf s)) ∧
    (∀ V : Opens S, Function.Exact
      (mapAbSections (integerToOx D family.continuous) family.continuous V)
        (expPicSections D family V)) ∧
    (∀ V (a : PicSections D family V) (s : V),
      ∃ (U : Opens S) (_ : s.val ∈ U) (i : U ≤ V)
        (u : abSections family.continuous (oxCoeff D X) U),
        expPicSections D family U u =
          abSectionsWithRes family.continuous (degreeZeroGroup D family) i a) ∧
    (∀ V, Nonempty (RelativePicardClasses D family E hf V ≃ PicSections D family V)) ∧
    (∀ (V : Opens S) (p : Code (unitCoeff D X) (preOpen family.continuous V)),
      GoodBaseClass family.continuous (unitCoeff_pull E D hf)
        (degreeZeroAt D family.continuous) V
        (classModuloBase family.continuous (unitCoeff_pull E D hf) V (clQ p)) ↔
      ∀ s ∈ V, ∀ c : ConnectedComponents (CurveFiber f s),
        FiberChernZero D p (componentPart {x | f x = s} c)) ∧
    (∀ (A : Opens X) (a : Cech.Cocycle (oxCoeff D X) A),
      (expCoeff D X).mapHOne A (comparison (oxCompare D) (Cech.cl a)) =
        lineClasses D A (Cech.cl (expTransitions D a))) :=
  ⟨exact_on_stalks D E family hf surj, expPicSections_exact D family E hf surj,
    expPicSections_local D family, fun V => ⟨picardEquiv D family E hf V⟩,
    fun _ p => good_relative_class D E family hf surj p,fun _ a => expTransitions_class D a⟩

end ComplexFiberBundle.Geometry.PeriodMaps.DirectImage
end
