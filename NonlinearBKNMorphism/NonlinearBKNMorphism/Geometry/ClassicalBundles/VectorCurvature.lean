import NonlinearBKNMorphism.Geometry.ClassicalBundles.VectorPullback

/-!
# Classical and nonlinear curvature on a vector bundle

The two real arguments are expressed in the preferred chart of the base.
The three complex components are independent of the choice of bundle
frame, and the nonlinear curvature is minus the classical curvature
applied to the section.
-/

noncomputable section

open Filter Bundle
open scoped Manifold ContDiff Topology

namespace NonlinearBKNMorphism.ClassicalBundles.Vector

namespace Atlas

set_option maxHeartbeats 450000

universe u
variable {B V : Type u} {S ι : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
  [TopologicalSpace S] [ChartedSpace B S]
  [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedSpace ℂ B] [IsManifold 𝓘(ℝ,B) ∞ S]
  {A : Atlas B S V ι} {s : S} {i j : ι}

open NzLean.DifferentialGeometry.Lemma232
open NzLean.ComplexGeometry.AssociatedBundle
open NonlinearBKNMorphism.Linearization

namespace Connection

variable (D : Connection A)

/-- The curvature of the linear connection, in one bidegree. -/
def curv (p q : Bool) (s : S) (v w : B) : V →L[ℂ] V :=
  curvature p q (D.part p (A.indexAt s) s v) (D.part q (A.indexAt s) s w)
    (chartAt B s s) v w

/-- One component of the nonlinear curvature, pulled back to the section. -/
def pulledCurv (p q : Bool) (u : S → V) (s : S) (v w : B) : A.Vertical s (u s) :=
  A.iota s (u s) (chartCurvature p q (field (D.part p (A.indexAt s) s v))
    (field (D.part q (A.indexAt s) s w)) (chartAt B s s,u s) v w)

theorem pulledCurv_frame (p q : Bool) (hi : s ∈ A.baseSet i) (u : S → V) (v w : B) :
    A.readVertical i (D.pulledCurv p q u s v w) =
      chartCurvature p q (field (D.part p i s v)) (field (D.part q i s w))
        (chartAt B s s,A.frame i s (u s)) v w := by
  have hx := A.mem_baseSet_at s
  have h := curvature_changeOfFrame p q
    (D.part_diff p hx v) (D.part_diff q hx w) (D.part_diff p hi v) (D.part_diff q hi w)
    ((A.transition_smooth hx hi).of_le (by simp))
    (D.gauge_part p hx hi v) (D.gauge_part q hx hi w) (u s)
  rw [A.transition_center] at h
  exact h.symm

omit [IsManifold 𝓘(ℝ,B) ∞ S] in
theorem pulledCurv_eq (p q : Bool) (u : S → V) (s : S) (v w : B) :
    D.pulledCurv p q u s v w = A.iota s (u s) (-(D.curv p q s v w (u s))) := by
  have hx := A.mem_baseSet_at s
  exact congrArg (A.iota s (u s))
    (vectorCurvature p q (D.part_diff p hx v) (D.part_diff q hx w) (fun _ => u s) v w)

theorem curv_frame (p q : Bool) (hi : s ∈ A.baseSet i) (v w : B) (r : V) :
    A.frame i s (D.curv p q s v w r) =
      curvature p q (D.part p i s v) (D.part q i s w)
        (chartAt B s s) v w (A.frame i s r) := by
  have h := D.pulledCurv_frame p q hi (fun _ => r) v w
  rw [D.pulledCurv_eq,read_iota,map_neg,
    vectorCurvature p q (D.part_diff p hi v) (D.part_diff q hi w) (fun _ => A.frame i s r)] at h
  exact neg_inj.mp h

/-- In each frame the classical operator is the actual square on smooth sections. -/
theorem curv_square (p q : Bool) (hi : s ∈ A.baseSet i) {u : S → V}
    (hu : A.Smooth u) (v w : B) :
    let L := D.part p i s v
    let R := D.part q i s w
    let U := A.localValue u i s
    A.frame i s (D.curv p q s v w (u s)) =
      classical p L (fun t => classical q R U t w) (chartAt B s s) v -
        classical q R (fun t => classical p L U t v) (chartAt B s s) w := by
  dsimp only
  rw [D.curv_frame p q hi,
    connectionSquare p q (D.part_diff p hi v) (D.part_diff q hi w)
      ((A.localValue_smooth hi hu).of_le (by simp)),A.localValue_center]

/-- Evaluation on real inputs sums the (2,0) and (0,2) components
and the two orders of the mixed component. -/
def totalCurv (s : S) (v w : B) : V →L[ℂ] V :=
  D.curv true true s v w + (D.curv true false s v w + D.curv false true s v w) +
    D.curv false false s v w

def pulledTotal (u : S → V) (s : S) (v w : B) : A.Vertical s (u s) :=
  D.pulledCurv true true u s v w +
    (D.pulledCurv true false u s v w + D.pulledCurv false true u s v w) +
    D.pulledCurv false false u s v w

omit [IsManifold 𝓘(ℝ,B) ∞ S] in
theorem pulledTotal_eq (u : S → V) (s : S) (v w : B) :
    (A.iota s (u s)).symm (D.pulledTotal u s v w) = -(D.totalCurv s v w (u s)) := by
  simp only [pulledTotal,pulledCurv_eq,map_add,LinearEquiv.symm_apply_apply,totalCurv,
    add_apply,neg_add]

end Connection
end Atlas
end NonlinearBKNMorphism.ClassicalBundles.Vector
