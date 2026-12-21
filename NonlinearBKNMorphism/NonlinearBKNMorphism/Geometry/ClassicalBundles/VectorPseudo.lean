import NonlinearBKNMorphism.Geometry.ClassicalBundles.VectorCurvature
import NonlinearBKNMorphism.Geometry.ClassicalBundles.VectorLinearHiggs

/-!
# The pseudo-curvature identity in the vertical pullback

We take the square of the classical operator and compare it with the
sum of the three nonlinear components. Both expressions descend in
arbitrary smooth linear frames.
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

namespace Higgs

variable (T : Higgs A) (D : Connection A)

/-- The local coefficients of the classical operator. -/
def totalPart (i : ι) (s : S) (v : B) : B → V →L[ℂ] V :=
  D.part false i s v + T.part i s v

/-- Classical pseudo-curvature on a fiber, evaluated on real arguments. -/
def pseudo (s : S) (v w : B) : V →L[ℂ] V :=
  curvature false false (T.totalPart D (A.indexAt s) s v)
    (T.totalPart D (A.indexAt s) s w) (chartAt B s s) v w

theorem pseudo_frame (hi : s ∈ A.baseSet i) (v w : B) (z : V) :
    A.frame i s (T.pseudo D s v w z) =
      curvature false false (T.totalPart D i s v) (T.totalPart D i s w)
        (chartAt B s s) v w (A.frame i s z) := by
  have hx := A.mem_baseSet_at s
  have h := pseudo_changeOfFrame
    (D.part_diff false hx v) (D.part_diff false hx w)
    (D.part_diff false hi v) (D.part_diff false hi w)
    (T.part_diff hx v) (T.part_diff hx w)
    (T.part_diff hi v) (T.part_diff hi w)
    ((A.transition_smooth hx hi).of_le (by simp))
    (D.gauge_part false hx hi v) (D.gauge_part false hx hi w)
    (T.gauge_part hx hi v) (T.gauge_part hx hi w) z
  rw [A.transition_center] at h
  exact h.symm

/-- Identification with the exterior square of the classical total
operator in each frame, on every smooth section. -/
theorem pseudo_square (hi : s ∈ A.baseSet i) {u : S → V} (hu : A.Smooth u) (v w : B) :
    let L := T.totalPart D i s v
    let R := T.totalPart D i s w
    let U := A.localValue u i s
    A.frame i s (T.pseudo D s v w (u s)) =
      classical false L (fun z => classical false R U z w) (chartAt B s s) v -
        classical false R (fun z => classical false L U z v) (chartAt B s s) w := by
  have hd (b : B) : DifferentiableAt ℝ (T.totalPart D i s b) (chartAt B s s) :=
    (D.part_diff false hi b).add (T.part_diff hi b)
  dsimp only
  rw [T.pseudo_frame D hi,
    connectionSquare false false (hd v) (hd w)
      ((A.localValue_smooth hi hu).of_le (by simp)),A.localValue_center]

/-- The sum of nonlinear components in a fixed frame before descent. -/
def localPseudo (i : ι) (s : S) (v w : B) (z : V) : V :=
  let x := chartAt B s s
  let L := field (D.part false i s v)
  let R := field (D.part false i s w)
  let P := field (T.part i s v)
  let Q := field (T.part i s w)
  chartCurvature false false L R (x,z) v w +
    (mixedPseudo R P (x,z) w - mixedPseudo L Q (x,z) v) +
    fieldBracket (fun r => P (x,r)) (fun r => Q (x,r)) z

omit [IsManifold 𝓘(ℝ,B) ∞ S] in
theorem localPseudo_eq (hi : s ∈ A.baseSet i) (v w : B) (z : V) :
    T.localPseudo D i s v w z =
      -(curvature false false (T.totalPart D i s v) (T.totalPart D i s w)
        (chartAt B s s) v w z) := by
  unfold localPseudo
  dsimp only
  rw [← add_sub_assoc]
  exact vectorPseudoCurvature (D.part_diff false hi v) (D.part_diff false hi w)
    (T.part_diff hi v) (T.part_diff hi w) (fun _ => z) v w

def pulledPseudo (u : S → V) (s : S) (v w : B) : A.Vertical s (u s) :=
  A.iota s (u s) (T.localPseudo D (A.indexAt s) s v w (u s))

omit [IsManifold 𝓘(ℝ,B) ∞ S] in
/-- Lemma 2.34(ii) with the canonical fiber identification. -/
theorem pulledPseudo_eq (u : S → V) (s : S) (v w : B) :
    (A.iota s (u s)).symm (T.pulledPseudo D u s v w) = -(T.pseudo D s v w (u s)) := by
  rw [pulledPseudo,LinearEquiv.symm_apply_apply,T.localPseudo_eq D (A.mem_baseSet_at s)]
  rfl

theorem pulledPseudo_frame (hi : s ∈ A.baseSet i) (u : S → V) (v w : B) :
    A.readVertical i (T.pulledPseudo D u s v w) =
      T.localPseudo D i s v w (A.frame i s (u s)) := by
  change A.frame i s ((A.iota s (u s)).symm (T.pulledPseudo D u s v w)) = _
  rw [T.pulledPseudo_eq,map_neg,T.pseudo_frame D hi,T.localPseudo_eq D hi]

end Higgs
end Atlas
end NonlinearBKNMorphism.ClassicalBundles.Vector
