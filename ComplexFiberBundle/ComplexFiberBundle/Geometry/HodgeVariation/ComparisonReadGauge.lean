import ComplexFiberBundle.Geometry.HodgeVariation.GaugeClassReading
import ComplexFiberBundle.Geometry.HodgeVariation.HiggsGaugeEquality
import ComplexFiberBundle.Geometry.HodgeVariation.TransportInFamilyQuotients

noncomputable section
open Set Filter
open scoped Topology ContDiff
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates

namespace ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli

set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2400000

namespace Comparison



open ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect
open ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked
namespace Isom

variable {P Q R S T G E F D ι ν ξ Z κ η : Type*}
  [TopologicalSpace P] [TopologicalSpace Q] [TopologicalSpace R]
  [TopologicalSpace S] [TopologicalSpace T] [Group G] [TopologicalSpace G]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup Z] [NormedSpace ℂ Z]


variable {A : Atlas P E S G ι} {B : Atlas Q F S G ν}
    {H : Charts G Z η} {k : η} {c : κ → OpenPartialHomeomorph S ℂ}
    {κ₁ : Type*} {c' : κ₁ → OpenPartialHomeomorph S ℂ}
    {M : Type*} [NormedAddCommGroup M] [NormedSpace ℂ M]
    {δ : Type*} [NormedAddCommGroup δ] [NormedSpace ℂ δ]

/-- Equality of marked Higgs points means an actual isomorphism of
representatives on the unmarked curve, including both Higgs tensors. -/
def Same (x : stableClasses A c H k M) (y : stableClasses B c' H k δ) : Prop :=
  ∃ (u : Subtype (stablePair A c H k M)) (v : Subtype (stablePair B c' H k δ)),
    Quot.mk _ u = x ∧ Quot.mk _ v = y ∧ gauge A B u.val v.val

theorem same_mk (u : Subtype (stablePair A c H k M)) (v : Subtype (stablePair B c' H k δ)) :
    Same (Quot.mk _ u : stableClasses A c H k M) (Quot.mk _ v : stableClasses B c' H k δ) ↔
      gauge A B u.val v.val := by
  constructor
  · rintro ⟨u',v',hu,hv,e⟩
    exact ((same_iff u u').mp hu.symm).trans (e.trans ((same_iff v' v).mp hv))
  · exact fun e => ⟨u,v,rfl,rfl,e⟩

theorem same_eq (x y : stableClasses A c H k M) : Same x y ↔ x = y := by
  refine Quot.inductionOn x ?_
  intro u
  refine Quot.inductionOn y ?_
  intro v
  exact (same_mk u v).trans (same_iff u v).symm

/-- The flat germ quotient records the parallel sections of the
connection determined by the reduction and the Higgs field. -/
def reads (adjoint : Z → Z) (K : Subgroup G) (L : LieCharts G)
    (x : stableClasses A c H k M) (q : FlatClass L S) : Prop :=
  Quot.lift (fun u : Subtype (stablePair A c H k M) =>
    ClassReading A u.val H k adjoint K L q) (by
      intro u v h
      exact propext ((show gauge A A u.val v.val from h).class_iff q)) x

variable {adjoint : Z → Z} {K : Subgroup G} {L : LieCharts G}

theorem Same.reads_iff {x : stableClasses A c H k M} {y : stableClasses B c' H k δ}
    (h : Same x y) (q : FlatClass L S) :
    reads adjoint K L x q ↔ reads adjoint K L y q := by
  obtain ⟨u,v,rfl,rfl,he⟩ := h
  exact he.class_iff q

theorem read_marked (m : T ≃ₜ S)
    (x : stableClasses (markedPullbackAtlas m A) (markedCurveCharts m c) H k M)
    (q : FlatClass L S) :
    reads adjoint K L x (pullClass L m q) ↔
      reads adjoint K L ((markedClassEquiv m A c H k M).symm x) q := by
  refine Quot.inductionOn x ?_
  intro u
  exact marked_class_iff m q

theorem read_marked_fiber (m : T ≃ₜ S)
    (x : GoodFiber M (markedPullbackAtlas m A) (markedCurveCharts m c) H k)
    (q : FlatClass L S) :
    reads adjoint K L x.val.val (pullClass L m q) ↔
      reads adjoint K L (fiberMap M A c H k m x).val.val q :=
  read_marked m x.val.val q

end Isom

end Comparison
end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli
end
