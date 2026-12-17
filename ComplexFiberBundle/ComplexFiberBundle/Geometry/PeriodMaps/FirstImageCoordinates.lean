import ComplexFiberBundle.Geometry.PeriodMaps.ProductCechDirectImageStalk
import ComplexFiberBundle.Geometry.PeriodMaps.SmoothProjectiveFamilyCharts

noncomputable section
open Filter Topology TopologicalSpace Set
open scoped Manifold TensorProduct
open NonlinearHodge.PaperGeometry.Submersion
open NzLean.HolomorphicConnections.TangentExtensionEvaluation
open NzLean.HolomorphicConnections.TangentExtensionEvaluation.GeometricLeray
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
namespace ComplexFiberBundle.Geometry.PeriodMaps.DirectImage
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 250000

variable {S X T : Type} [TopologicalSpace S] [TopologicalSpace X] [TopologicalSpace T]
  {f : X → S} {g : T → S}
  (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E S]
  (F : Type) [NormedAddCommGroup F] [NormedSpace ℂ F] [ChartedSpace F T]

/-- Local products are data used to compute cohomology. The stalk
sets and their local representatives only involve the continuous map. -/
structure Products (f : X → S) where
  cont : Continuous f
  C : S → Type
  [top : ∀ s, TopologicalSpace (C s)]
  [compact : ∀ s, CompactSpace (C s)]
  [regular : ∀ s, RegularSpace (C s)]
  chart : ∀ s, FamilyChart f s (C s)

instance productsTopology (p : Products f) (s : S) : TopologicalSpace (p.C s) := p.top s
instance productsCompact (p : Products f) (s : S) : CompactSpace (p.C s) := p.compact s
instance productsRegular (p : Products f) (s : S) : RegularSpace (p.C s) := p.regular s

def productsOfCurve (family : SmoothProjectiveCurves f) : Products f where
  cont := family.continuous
  C := CurveFiber f
  compact s := (CompactFamilyCharts.compact_regular family s).1
  regular s := (CompactFamilyCharts.compact_regular family s).2
  chart s := (CompactFamilyCharts.smoothProjectiveFamilyChart family s).2.2.choose

def Products.change (p : Products f) (hg : Continuous g) :
    Products (changedProjection f g) where
  cont := continuous_fst.comp continuous_subtype_val
  C t := p.C (g t)
  chart t := (p.chart (g t)).change g hg

def second (f : X → S) (g : T → S) (q : ChangedSpace f g) : X := q.val.2
omit [TopologicalSpace S] in
theorem continuous_second (f : X → S) (g : T → S) : Continuous (second f g) :=
  continuous_snd.comp continuous_subtype_val
omit [TopologicalSpace S] [TopologicalSpace X] [TopologicalSpace T] in
theorem cartesian (q : ChangedSpace f g) : f (second f g q) = g (changedProjection f g q) :=
  q.property.symm

variable (p : Products f)
  {A : Type} [CommRing A] {P : ∀ t : S, Germ (𝓝 t) A → Prop}
  {M : S → Type} [∀ t, CommRing (M t)]
  (hp : ∀ s, BaseGermsLocal s P) (G : ∀ t, GermCoordinates t P (M t))

/-- The actual stalk of the associated sheaf. It is computed on the
preimages of open sets in S using the unrestricted-function resolution,
not on products. -/
def ROne (p : Products f) (_hp : ∀ s, BaseGermsLocal s P)
    (G : ∀ t, GermCoordinates t P (M t)) (s : S) :=
  ContinuousGerm p.cont (invCoeff f P G) s

def chartsToStalk (s : S) : ProductCechHOne (p.C s) s P ≃ ROne p hp G s :=
  continuousStalkEquiv p.cont (p.chart s) G

def diagonalCoords (s : S) : ROne p hp G s ≃ DiagonalHOne (M s) (p.C s) (M s) :=
  (chartsToStalk p hp G s).symm.trans (productCechComparison (p.C s) (hp s) (G s))

instance rOneGroup (s : S) : AddCommGroup (ROne p hp G s) :=
  (diagonalCoords p hp G s).addCommGroup
instance rOneModule (s : S) : Module (M s) (ROne p hp G s) :=
  AddEquiv.module _ (diagonalCoords p hp G s).addEquiv
def linearCoords (s : S) :
    ROne p hp G s ≃ₗ[M s] DiagonalHOne (M s) (p.C s) (M s) :=
  AddEquiv.linearEquiv _ (diagonalCoords p hp G s).addEquiv

abbrev lattice (s : S) := ROne p integerGerms_local integerCoordinates s
abbrev holomorphic (s : S) := ROne p (analytic_local E) (analyticCoordinates E) s

def zChart (s : S) : lattice p s ≃ₗ[ℤ] CechZ (p.C s) s :=
  (diagonalCoords p integerGerms_local integerCoordinates s).addEquiv.toIntLinearEquiv.trans
    (linearZ (p.C s) s).symm

def oChart (s : S) : holomorphic E p s ≃ₗ[AnalyticStalk E s] CechO E (p.C s) s :=
  (linearCoords p (analytic_local E) (analyticCoordinates E) s).trans
    (linearO E (p.C s) s).symm

theorem zChart_symm (s : S) (x : CechZ (p.C s) s) :
    (zChart p s).symm x = chartsToStalk p integerGerms_local integerCoordinates s x := by
  apply (linearCoords p integerGerms_local integerCoordinates s).injective
  change (diagonalCoords p integerGerms_local integerCoordinates s)
    ((diagonalCoords p integerGerms_local integerCoordinates s).symm (coordsZ (p.C s) s x)) = _
  rw [Equiv.apply_symm_apply]
  exact (congrArg (productCechComparison (p.C s) (integerGerms_local s) (integerCoordinates s))
    ((chartsToStalk p integerGerms_local integerCoordinates s).symm_apply_apply x)).symm

theorem oChart_symm (s : S) (x : CechO E (p.C s) s) :
    (oChart E p s).symm x =
      chartsToStalk p (analytic_local E) (analyticCoordinates E) s x := by
  apply (linearCoords p (analytic_local E) (analyticCoordinates E) s).injective
  rw [oChart,LinearEquiv.symm_trans_apply,LinearEquiv.apply_symm_apply]
  exact (congrArg (productCechComparison (p.C s) (analytic_local E s) (analyticCoordinates E s))
    ((chartsToStalk p (analytic_local E) (analyticCoordinates E) s).symm_apply_apply x)).symm

end ComplexFiberBundle.Geometry.PeriodMaps.DirectImage
end
