import ComplexFiberBundle.Geometry.PeriodMaps.IntegralTrace
import ComplexFiberBundle.Geometry.PeriodMaps.ComplexPeriodsCech
import ComplexFiberBundle.Geometry.PeriodMaps.LatticeGermAddition
import ComplexFiberBundle.Geometry.PeriodMaps.FlatSpecialization
import ComplexFiberBundle.Geometry.PeriodMaps.RankOneFlatPeriodQuotient

/-! Compatibility of the integral stalk, its image in the variable
complex cohomology, and the exponential monodromy of `RankOneFlatPeriodQuotient`. -/

noncomputable section
open Filter Topology TopologicalSpace Set
open scoped unitInterval
open ComplexFiberBundle.Geometry.PeriodMaps.SingularPath
open NzLean.HolomorphicConnections.TangentExtensionEvaluation
open NzLean.HolomorphicConnections.TangentExtensionEvaluation.GeometricLeray
namespace ComplexFiberBundle.Geometry.PeriodMaps.FlatPeriods.CechPeriod

variable {X Y A B : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [AddCommGroup A] [AddCommGroup B]

open DirectImage
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates

variable {S C : Type} [TopologicalSpace S] [TopologicalSpace C]
  {f : X → S} {s : S} {U : Opens S}

set_option maxHeartbeats 2400000

open RealPeriod Cohomology

/-- Evaluation after actual restriction is additive for the group law
on the neighborhood colimit, hence for the transferred lattice law. -/
def evaluateStalk (p : Products f) (s : S) : lattice p s →+ VZ f s where
  toFun n := evaluate _ ℤ (traceZ p s n)
  map_zero' := by
    let e := latticeAbEquiv p s
    change evaluate _ ℤ (traceZ p s (e 0)) = 0
    rw [map_zero]
    apply AddMonoidHom.ext
    intro z
    let a := unrestricted (locallyZ f) (preOpen p.cont ⊤) 0
    let b := restrictZ p (s := s) (U := ⊤) trivial a
    have h : Tracks b 0 := fun i => ⟨Set.univ,isOpen_univ,trivial,fun _ _ => (sub_self (0 : ℤ)).symm⟩
    exact h.cycles_eq z
  map_add' x y := by
    let e := latticeAbEquiv p s
    let k (n : abGerm p.cont (locallyZ f) s) := evaluate _ ℤ (traceZ p s n)
    change k (e (x + y)) = k (e x) + k (e y)
    rw [map_add]
    obtain ⟨U,hs,a,b,hx,hy⟩ := abGerm.exists_pair (e x) (e y)
    rw [hx,hy,abGerm.ofOpen_add]
    refine Quot.inductionOn a ?_
    intro u
    refine Quot.inductionOn b ?_
    intro v
    exact AddMonoidHom.ext (cycles_add (restrictZ p hs u) (restrictZ p hs v)
      (restrictZ p hs (codeSum u v)) (fun _ _ => rfl))

def latticeEquiv (p : Products f) (s : S) [ConnectedSpace (CurveFiber f s)]
    (hl : HasLocalContractions (CurveFiber f s)) : lattice p s ≃ₗ[ℤ] VZ f s :=
  (AddEquiv.ofBijective (evaluateStalk p s)
    ((evaluate_bijective hl).comp ⟨traceZ_injective p s,traceZ_surjective p s⟩)).toIntLinearEquiv

/-- Complex specialization of the image of an actual integral germ
is the integral singular period vector, with the same sign. -/
theorem specialize_integral (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [ChartedSpace E S] (p : Products f) (s : S) (n : lattice p s) :
    complexEval _ (Flat.specialization E p s (coefficient E p s n)) =
      integral (evaluateStalk p s n) := by
  refine Quot.inductionOn n ?_
  rintro ⟨U,hs,a⟩
  refine Quot.inductionOn a ?_
  intro u
  exact AddMonoidHom.ext (cycles_map (restrictZ p hs u) (Int.castRingHom ℂ).toAddMonoidHom
    (castRep (restrictZ p hs u)) (fun _ _ => rfl))

theorem specialize_lattice (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [ChartedSpace E S] (p : Products f) (s : S) [ConnectedSpace (CurveFiber f s)]
    (hl : HasLocalContractions (CurveFiber f s)) (n : lattice p s) :
    Flat.specialization E p s (coefficient E p s n) =
      complexEquiv hl (integral (latticeEquiv p s hl n)) := by
  apply (complexEquiv hl).symm.injective
  rw [LinearEquiv.symm_apply_apply]
  exact specialize_integral E p s n

theorem marked_specialization (D : ProductMark f s) (u : ↥D.U)
    (v : TopOne (CurveFiber f u.val)) :
    complexEval _ (pull (D.homeo u) (D.homeo u).continuous v) =
      D.linearCoord u (complexEval _ v) :=
  complexEval_pull (cm (D.homeo u)) v

theorem marked_integer (D : ProductMark f s) (u : ↥D.U)
    (v : One (CurveFiber f u.val) ℤ) :
    evaluate _ ℤ (restrictClass (cm (D.homeo u)) v) =
      D.integralCoord u (evaluate _ ℤ v) := by
  refine Quot.inductionOn v ?_
  intro a
  exact AddMonoidHom.ext (cycles_pull a (cm (D.homeo u)) (restrictRep (cm (D.homeo u)) a)
    (fun _ _ => rfl))

/-- The flat moduli point assigned by `RankOneFlatPeriodQuotient` is the horizontal atlas
with exponential transitions obtained from the Čech representative. -/
theorem atlas_exponential (B : FlatComparison f)
    (h : ∀ s, HasLocalContractions (CurveFiber f s)) (s : S) (a : Rep (CurveFiber f s) ℂ) :
    ∃ L : AbsoluteLine (CurveFiber f s),
      (∀ i y, L.1.weight i y = DirectImage.expUnit (a.rep i y)) ∧
      flatClass L = B.atlas h s (reduce (complexEval _ (cls _ a))) := by
  obtain ⟨L,hw,he⟩ := horizontal_frames a
  refine ⟨L,hw,?_⟩
  apply (atlasEquiv (h s)).injective
  rw [B.lift_atlas]
  apply (B.data s).a.holonomyEquiv.injective
  change monodromy (line (FlatPeriods.transport L)) = monodromy (B.compare s _)
  rw [he]
  apply AddMonoidHom.ext
  intro z
  exact value_injective (B.formula s _ z).symm

end ComplexFiberBundle.Geometry.PeriodMaps.FlatPeriods.CechPeriod
end
