import NonlinearBKNMorphism.Geometry.HarmonicMetric.RuledProjectiveParams
import Mathlib.Geometry.Manifold.Submersion

/-!
# Holomorphic submersions of the ruled family

In each chart the projection to the product curve keeps the first
two coordinates. Projection to the parameter curve keeps the first
one. These are local normal forms for both maps.
-/

noncomputable section
namespace NonlinearBKNMorphism.Polarized.Jumping.Ruled

open Filter Set Topology Examples DegreeChange
open scoped Manifold ContDiff NonlinearBKNMorphism.Examples.Square

local notation "J" => 𝓘(ℂ,ℂ)
local notation "F" => (ℂ × ℂ)

local notation "M" => ((ℂ × ℂ) × ℂ)
variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]

namespace Atlas
variable (A : Atlas S)

local notation "K" => 𝓘(ℂ,M)
local notation "P" => (ModelWithCorners.prod J J)
local notation "V" => (ModelWithCorners.prod P 𝓘(ℂ,F))


open Manifold

def base (x : A.Projective) := (A.proj x).1

theorem base_project (i s : S) (z : ℂ) (v : F) :
    A.base (A.project i s z v) = s := rfl

theorem base_surj : Function.Surjective A.base :=
  fun s => ⟨A.project s s 0 (1,0),rfl⟩

theorem base_hol [IsManifold J ∞ S] : ContMDiff K J ∞ A.base :=
  A.proj_hol.fst

theorem base_continuous : Continuous A.base := A.proj_continuous.fst

theorem base_proper [T2Space S] [CompactSpace S] : IsProperMap A.base :=
  A.base_continuous.isProperMap

theorem base_submersion_of_le {n : ℕ∞ω} [IsManifold J n S] (hn : n ≤ ∞) :
    IsSubmersion K J n A.base := by
  have := A.projective_manifold hn
  refine ⟨F,inferInstance,inferInstance,?_⟩
  intro p
  obtain ⟨i,s,a,b,hp⟩ := A.chart_cover p
  have ht (q : A.Projective) (hq : q ∈ (A.localChart i s a b).source) :
      A.base q ∈ (chartAt ℂ s).source := ((A.chart_source i s a b q).mp hq).2.1.1
  refine IsSubmersionAtOfComplement.mk_of_charts
    (ContinuousLinearEquiv.prodAssoc ℂ ℂ ℂ ℂ) (A.localChart i s a b) (chartAt ℂ s) hp (ht _ hp)
    (IsManifold.subset_maximalAtlas (A.chart_mem i s a b))
    (IsManifold.chart_mem_maximalAtlas s) (fun q hq => ht q hq) ?_
  intro x hx
  rw [OpenPartialHomeomorph.extend_target] at hx
  have h : x ∈ (A.localChart i s a b).target := hx.1
  exact congrArg (fun y : M => y.1.1) ((A.localChart i s a b).right_inv h)

theorem proj_submersion_of_le {n : ℕ∞ω} [IsManifold J n S] (hn : n ≤ ∞) :
    IsSubmersion K P n A.proj := by
  have := A.projective_manifold hn
  have : IsManifold J n Square.Torus := IsManifold.of_le (n := ∞) hn
  refine ⟨ℂ,inferInstance,inferInstance,?_⟩
  intro p
  obtain ⟨i,s,a,b,hp⟩ := A.chart_cover p
  let e := (chartAt ℂ s).prod (Square.chart a)
  have ht (q : A.Projective) (hq : q ∈ (A.localChart i s a b).source) : A.proj q ∈ e.source :=
    ((A.chart_source i s a b q).mp hq).2.1
  have he : e ∈ atlas (ModelProd ℂ ℂ) (S × Square.Torus) :=
    ⟨_,chart_mem_atlas ℂ s,_,⟨a,rfl⟩,rfl⟩
  refine IsSubmersionAtOfComplement.mk_of_charts
    (ContinuousLinearEquiv.refl ℂ M) (A.localChart i s a b) e hp (ht _ hp)
    (IsManifold.subset_maximalAtlas (A.chart_mem i s a b))
    (IsManifold.subset_maximalAtlas he) (fun q hq => ht q hq) ?_
  intro x hx
  rw [OpenPartialHomeomorph.extend_target] at hx
  have h : x ∈ (A.localChart i s a b).target := hx.1
  exact congrArg Prod.fst ((A.localChart i s a b).right_inv h)

theorem base_submersion [IsManifold J ∞ S] : IsSubmersion K J ∞ A.base :=
  A.base_submersion_of_le le_rfl

theorem proj_submersion [IsManifold J ∞ S] : IsSubmersion K P ∞ A.proj :=
  A.proj_submersion_of_le le_rfl

end Atlas
end NonlinearBKNMorphism.Polarized.Jumping.Ruled
