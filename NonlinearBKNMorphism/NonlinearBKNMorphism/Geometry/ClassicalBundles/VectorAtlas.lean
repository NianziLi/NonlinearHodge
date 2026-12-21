import Mathlib.Geometry.Manifold.VectorBundle.Basic
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Analysis.Complex.Basic

/-!
# Smooth complex vector bundles in linear frames

The transition functions of a complex vector bundle core are smooth
as functions of the real base variables. A fiber is expressed in its
preferred frame, which is allowed to vary with the point.
-/

noncomputable section

open Filter Bundle
open scoped Manifold ContDiff Topology

namespace NonlinearBKNMorphism.ClassicalBundles.Vector

/-- A smooth complex vector bundle in the atlas presentation. -/
structure Atlas (B S V ι : Type*) [NormedAddCommGroup B] [NormedSpace ℝ B]
    [TopologicalSpace S] [ChartedSpace B S]
    [NormedAddCommGroup V] [NormedSpace ℂ V] extends VectorBundleCore ℂ S V ι where
  smooth : ∀ i j, ContMDiffOn 𝓘(ℝ,B) 𝓘(ℝ,V →L[ℂ] V) ∞ (coordChange i j)
    (baseSet i ∩ baseSet j)

namespace Atlas

variable {B S V ι : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
  [TopologicalSpace S] [ChartedSpace B S]
  [NormedAddCommGroup V] [NormedSpace ℂ V]
  (A : Atlas B S V ι) {s : S} {i j : ι}

/-- Components of a fiber vector in a given frame. -/
def frame (i : ι) (s : S) : V →L[ℂ] V := A.coordChange (A.indexAt s) i s

/-- The vector with the prescribed components in a given frame. -/
def unframe (i : ι) (s : S) : V →L[ℂ] V := A.coordChange i (A.indexAt s) s

theorem change_frame (hi : s ∈ A.baseSet i) (hj : s ∈ A.baseSet j) (v : V) :
    A.coordChange i j s (A.frame i s v) = A.frame j s v :=
  A.coordChange_comp _ _ _ s ⟨⟨A.mem_baseSet_at s,hi⟩,hj⟩ v

theorem frame_unframe (hi : s ∈ A.baseSet i) (v : V) :
    A.frame i s (A.unframe i s v) = v :=
  (A.coordChange_comp i (A.indexAt s) i s ⟨⟨hi,A.mem_baseSet_at s⟩,hi⟩ v).trans
    (A.coordChange_self i s hi v)

theorem unframe_frame (hi : s ∈ A.baseSet i) (v : V) :
    A.unframe i s (A.frame i s v) = v :=
  (A.change_frame hi (A.mem_baseSet_at s) v).trans
    (A.coordChange_self _ s (A.mem_baseSet_at s) v)

theorem unframe_change (hi : s ∈ A.baseSet i) (hj : s ∈ A.baseSet j) (v : V) :
    A.unframe j s (A.coordChange i j s v) = A.unframe i s v :=
  A.coordChange_comp _ _ _ s ⟨⟨hi,hj⟩,A.mem_baseSet_at s⟩ v

theorem frame_preferred (s : S) (v : V) : A.frame (A.indexAt s) s v = v :=
  A.coordChange_self _ s (A.mem_baseSet_at s) v

theorem unframe_preferred (s : S) (v : V) : A.unframe (A.indexAt s) s v = v :=
  A.frame_preferred s v

theorem change_inverse (hi : s ∈ A.baseSet i) (hj : s ∈ A.baseSet j) (v : V) :
    A.coordChange j i s (A.coordChange i j s v) = v :=
  (A.coordChange_comp _ _ _ s ⟨⟨hi,hj⟩,hi⟩ v).trans (A.coordChange_self i s hi v)

def frameEquiv (hi : s ∈ A.baseSet i) : V ≃L[ℂ] V :=
  ContinuousLinearEquiv.equivOfInverse (A.frame i s) (A.unframe i s)
    (A.unframe_frame hi) (A.frame_unframe hi)

theorem change_smooth (hi : s ∈ A.baseSet i) (hj : s ∈ A.baseSet j) :
    ContMDiffAt 𝓘(ℝ,B) 𝓘(ℝ,V →L[ℂ] V) ∞ (A.coordChange i j) s :=
  (A.smooth i j).contMDiffAt
    (((A.isOpen_baseSet i).inter (A.isOpen_baseSet j)).mem_nhds ⟨hi,hj⟩)

end Atlas
end NonlinearBKNMorphism.ClassicalBundles.Vector
