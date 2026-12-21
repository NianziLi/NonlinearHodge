import Mathlib.Topology.Connected.Basic
import Mathlib.Basic.Real.Basic

/-!
# Local connectivity of strict sublevel sets near a critical point

The neighborhoods in this definition need only be neighborhoods. Both
the smaller neighborhood and the connected sets are chosen after the
ambient neighborhood is fixed.
-/

open Filter Set
open scoped Topology

namespace NonlinearBKNMorphism.ProjectiveMonodromy

/-- Strictly lower values accumulate at the point, and any two nearby
points with strictly lower value can be joined in the prescribed
neighborhood without reaching the critical value. -/
def LowerLink {X : Type*} [TopologicalSpace X] (f : X → ℝ) (p : X) : Prop :=
  p ∈ closure {x | f x < f p} ∧
  ∀ O ∈ 𝓝 p, ∃ V ∈ 𝓝 p, V ⊆ O ∧
    ∀ a ∈ V, ∀ b ∈ V, f a < f p → f b < f p →
      ∃ S ⊆ O ∩ {x | f x < f p}, IsPreconnected S ∧ a ∈ S ∧ b ∈ S

end NonlinearBKNMorphism.ProjectiveMonodromy
