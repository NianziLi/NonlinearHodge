import NonlinearBKNMorphism.Geometry.ClassicalBundles.VectorDolbeault
import NonlinearBKNMorphism.Geometry.ClassicalBundles.VectorLinearHiggs

/-!
# Pseudo-curvature for a partial connection

The formula for the nonlinear pseudo-curvature applies to a given
linear Dolbeault operator, without extending it to a full connection.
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

namespace Dolbeault

variable (D : Dolbeault A) (T : Higgs A)

/-- The square of the classical total operator, as an endomorphism of
the fiber in its preferred frame. -/
def pseudo (s : S) (v w : B) : V →L[ℂ] V :=
  let L := fun a => D.part (A.indexAt s) s a + T.part (A.indexAt s) s a
  curvature false false (L v) (L w) (chartAt B s s) v w

theorem pseudo_frame (hi : s ∈ A.baseSet i) (v w : B) (z : V) :
    A.frame i s (D.pseudo T s v w z) =
      curvature false false (D.part i s v + T.part i s v) (D.part i s w + T.part i s w)
        (chartAt B s s) v w (A.frame i s z) := by
  have hx := A.mem_baseSet_at s
  have h := pseudo_changeOfFrame
    (D.part_diff hx v) (D.part_diff hx w) (D.part_diff hi v) (D.part_diff hi w)
    (T.part_diff hx v) (T.part_diff hx w) (T.part_diff hi v) (T.part_diff hi w)
    ((A.transition_smooth hx hi).of_le (by simp))
    (D.gauge _ _ _ hx hi v) (D.gauge _ _ _ hx hi w)
    (T.gauge_part hx hi v) (T.gauge_part hx hi w) z
  rw [A.transition_center] at h
  exact h.symm

theorem pseudo_square (hi : s ∈ A.baseSet i) {u : S → V} (hu : A.Smooth u) (v w : B) :
    let L := D.part i s v + T.part i s v
    let R := D.part i s w + T.part i s w
    let U := A.localValue u i s
    A.frame i s (D.pseudo T s v w (u s)) =
      classical false L (fun z => classical false R U z w) (chartAt B s s) v -
        classical false R (fun z => classical false L U z v) (chartAt B s s) w := by
  dsimp only
  rw [D.pseudo_frame T hi,
    connectionSquare false false ((D.part_diff hi v).add (T.part_diff hi v))
      ((D.part_diff hi w).add (T.part_diff hi w))
      ((A.localValue_smooth hi hu).of_le (by simp)),A.localValue_center]

/-- Evaluate the three nonlinear components, transported back from
any local frame through the canonical vertical identification. -/
theorem nonlinear_sum (hi : s ∈ A.baseSet i) (u : S → V) (v w : B) :
    let x := chartAt B s s
    let z := A.frame i s (u s)
    let L := field (D.part i s v)
    let R := field (D.part i s w)
    let P := field (T.part i s v)
    let Q := field (T.part i s w)
    (A.iota s (u s)) (A.unframe i s
      (chartCurvature false false L R (x,z) v w +
        (mixedPseudo R P (x,z) w - mixedPseudo L Q (x,z) v) +
        fieldBracket (fun r => P (x,r)) (fun r => Q (x,r)) z)) =
      A.iota s (u s) (-(D.pseudo T s v w (u s))) := by
  dsimp only
  have h := vectorPseudoCurvature (D.part_diff hi v) (D.part_diff hi w)
    (T.part_diff hi v) (T.part_diff hi w) (fun _ => A.frame i s (u s)) v w
  rw [← add_sub_assoc,h,← D.pseudo_frame T hi,map_neg,A.unframe_frame hi]

end Dolbeault
end Atlas
end NonlinearBKNMorphism.ClassicalBundles.Vector
