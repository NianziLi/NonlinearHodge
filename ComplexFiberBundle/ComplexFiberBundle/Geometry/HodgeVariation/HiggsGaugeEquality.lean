import ComplexFiberBundle.Geometry.HodgeVariation.ComparisonGauge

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
    {u v : FixedTensor ι E Z} {w : FixedTensor ν F Z}
    {K : Charts G Z η} {k : η} {c : κ → OpenPartialHomeomorph S ℂ}
    {M : Type*} [NormedAddCommGroup M] [NormedSpace ℂ M]

theorem gauge.refl (h : fixedPair A K k M u) : gauge A A u u := by
  have he : tensor A A u u (Homeomorph.refl P) := by
    intro i j x hx hj
    refine ⟨A.change i j x hx hj,fun z => ?_⟩
    have ht := congrArg Prod.snd (h.1.transition 0 (mem_univ _) i j x hx hj (0,z))
    exact ⟨by simpa [tangentChange,total,Function.comp_def] using ht,h.1.formOverlap 0 (mem_univ _) i j x hx hj z⟩
  exact ⟨Homeomorph.refl _,fun _ => rfl,fun _ _ => rfl,he,he⟩

theorem same_iff
    (x y : Subtype (stablePair A c K k M)) :
    (Quot.mk _ x : stableClasses A c K k M) = Quot.mk _ y ↔ gauge A A x.val y.val := by
  let t : stableClasses A c K k M → Prop :=
    Quot.lift (fun z => gauge A A x.val z.val) (by
      intro a b hab
      have e : gauge A A a.val b.val := hab
      exact propext ⟨fun h => h.trans e,fun h => h.trans e.symm⟩)
  constructor
  · intro e
    change t (Quot.mk _ y)
    rw [← e]
    exact gauge.refl x.property.1
  · exact fun h => Quot.sound h

end Isom

end Comparison
end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli
end
