import ComplexFiberBundle.Geometry.WeilCriterion.Cech.WeilLocalFrames

/-! # Local adapted frames and descent of the scalar trace test

A refinement may subdivide each original chart into arbitrarily small
opens. There is no finiteness, disc or acyclicity requirement on this
subdivision, and different endomorphisms may use different subdivisions.
-/

noncomputable section

open TopologicalSpace Topology Filter
open scoped Manifold

namespace NonlinearHodge.PaperGeometry.Weil.Remak

local notation "IC" => 𝓘(ℂ, ℂ)
variable {S ι κ V : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
  {O : ι → Opens S} {J : ι → ι → S → ℂ →L[ℂ] ℂ}
  [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- A primitive on a subdivision glues on each original chart. Comparing
two coboundary equations with a common target cancels both the cocycle
and the target term. -/
theorem scalarExact_of_subdivision {U : κ → Opens S} (r : κ → ι)
    (covers : ∀ i s, s ∈ O i → ∃ a, r a = i ∧ s ∈ U a)
    (z : ι → ι → S → ℂ → ℂ)
    (fine : ScalarExact U (fun a b => J (r a) (r b)) (fun a b => z (r a) (r b))) :
    ScalarExact O J z := by
  classical
  obtain ⟨b,hb,h⟩ := fine
  have all := covers
  choose u hu using all
  let c := fun i s => if hs : s ∈ O i then b (u i s hs) s else 0
  have agree (i : ι) (s : S) (hi : s ∈ O i) (a : κ) (ha : r a = i) (hs : s ∈ U a) :
      c i s = b a s := by
    dsimp only [c]
    rw [dif_pos hi]
    obtain ⟨he,hm⟩ := hu i s hi
    apply ContinuousLinearMap.ext
    intro v
    have h₁ := h (u i s hi) a s hm hs v
    have h₂ := h a a s hs hs v
    dsimp only at h₁ h₂
    rw [he,ha] at h₁
    rw [ha] at h₂
    exact sub_right_inj.mp (h₁.symm.trans h₂)
  refine ⟨c,?_,?_⟩
  · intro i s hi
    obtain ⟨a,ha,hs⟩ := covers i s hi
    apply MDifferentiableAt.mdifferentiableWithinAt
    apply ((hb a).mdifferentiableAt ((U a).isOpen.mem_nhds hs)).congr_of_eventuallyEq
    filter_upwards [(O i).isOpen.mem_nhds hi,(U a).isOpen.mem_nhds hs] with y hy hz
    exact agree i y hy a ha hz
  · intro i j s hi hj v
    obtain ⟨a,ha,hs⟩ := covers i s hi
    obtain ⟨d,hd,ht⟩ := covers j s hj
    rw [agree i s hi a ha hs, agree j s hj d hd ht]
    simpa only [ha,hd] using h a d s hs ht v

variable (e : CurveFrames O J) (A : Bundle O V)

/-- The geometric input on nilpotent endomorphisms is local on the base.
Each chart is allowed its own open cover by adapted trivializations. -/
def AdaptedNilpotents : Prop :=
  ∀ L : Hom A A, (∀ i s, s ∈ O i → IsNilpotent (L.matrix i s)) →
  ∃ (κ : Type) (U : κ → Opens S) (r : κ → ι) (sub : ∀ a, U a ≤ O (r a)),
    (∀ i s, s ∈ O i → ∃ a, r a = i ∧ s ∈ U a) ∧
      HasAdaptedFrame (A.restrict r sub) (L.restrict r sub)

theorem local_nilpotent_test_exact [FiniteDimensional ℂ V]
    (adapt : AdaptedNilpotents A) (L : Hom A A)
    (nil : ∀ i s, s ∈ O i → IsNilpotent (L.matrix i s)) :
    ScalarExact O J ((atiyah e A).test L) := by
  obtain ⟨κ,U,r,sub,covers,h⟩ := adapt L nil
  exact scalarExact_of_subdivision r covers _
    (nilpotent_test_exact (e.restrict r sub) _ (L.restrict r sub) h)

end NonlinearHodge.PaperGeometry.Weil.Remak
