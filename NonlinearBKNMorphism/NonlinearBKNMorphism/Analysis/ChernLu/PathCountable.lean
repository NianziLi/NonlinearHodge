import NonlinearBKNMorphism.Geometry.Correspondence.MonodromyConnection
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.Compactness.Lindelof

/-!
# Second countability of the path-class cover

Lift the evaluation homotopy on based paths. Its time-one map is a
continuous surjection onto any path-connected covering space. This
makes that space Lindelöf, so its coordinate charts admit a countable
subcover.
-/

open Set unitInterval
open NzLean.NonlinearHarmonicMetrics.Definition520

namespace NonlinearBKNMorphism.ChernLu.Normal

universe u

private theorem coverLindelof {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]
    [PathConnectedSpace E] [SecondCountableTopology X] {p : E → X}
    (cov : IsCoveringMap p) (o : E) : LindelofSpace E := by
  let A := {γ : C(I, X) // γ 0 = p o}
  let H : C(I × A, X) := ⟨fun t => t.2.val t.1,
    (continuous_subtype_val.comp continuous_snd).eval continuous_fst⟩
  let f := ContinuousMap.const A o
  have h₀ (a : A) : H (0, a) = p (f a) := a.property
  let L := cov.liftHomotopy H f h₀
  let F : A → E := fun a => L (1, a)
  have hc : Continuous F := L.continuous.comp (continuous_const.prodMk continuous_id)
  have hs : Function.Surjective F := by
    intro q
    let δ := PathConnectedSpace.somePath o q
    let a : A := ⟨⟨p ∘ δ, cov.continuous.comp δ.continuous⟩, congrArg p δ.source⟩
    have e : p ∘ (fun t => L (t, a)) = p ∘ δ :=
      funext fun t => congrFun (cov.liftHomotopy_lifts H f h₀) (t, a)
    have e₀ : L (0, a) = δ 0 := (cov.liftHomotopy_zero H f h₀ a).trans δ.source.symm
    have h := cov.eq_of_comp_eq
      (L.continuous.comp (continuous_id.prodMk continuous_const)) δ.continuous e 0 e₀
    exact ⟨a, (congrFun h 1).trans δ.target⟩
  have h := isLindelof_range hc
  rw [hs.range_eq] at h
  exact isLindelof_univ_iff.mp h

/-- The path-class space carries its original covering topology. -/
theorem pathCountable (K : KahlerBase.{u}) :
    SecondCountableTopology (Graphs.Suspension.PathCover K) := by
  let : LindelofSpace (Graphs.Suspension.PathCover K) :=
    coverLindelof (Graphs.Suspension.PathCover.quotientCovering K).isCoveringMap
      (Graphs.Suspension.PathCover.origin K)
  obtain ⟨s, hs, h⟩ := countable_cover_nhds
    (fun p : Graphs.Suspension.PathCover K => chart_source_mem_nhds K.S.model p)
  exact ChartedSpace.secondCountable_of_countable_cover K.S.model h hs

end NonlinearBKNMorphism.ChernLu.Normal
