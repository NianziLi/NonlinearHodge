import NonlinearBKNMorphism.Geometry.ClassicalBundles.VectorComponents

/-!
# Pullback of the vertical tangent bundle along a section

At each point the canonical identification with the original vector
bundle intertwines the connection, and both operators on sections.
All quantities on the vertical side take values in the kernel of the
differential of the total projection.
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

/-- Vertical vector fields along the graph. -/
abbrev Along (A : Atlas B S V ι) (u : S → V) := (s : S) → A.Vertical s (u s)

/-- The canonical bundle identification on sections. -/
def alongEquiv (A : Atlas B S V ι) (u : S → V) : (S → V) ≃ₗ[ℂ] A.Along u where
  toFun W s := A.iota s (u s) (W s)
  invFun W s := (A.iota s (u s)).symm (W s)
  left_inv _ := funext fun _ => LinearEquiv.symm_apply_apply _ _
  right_inv _ := funext fun _ => LinearEquiv.apply_symm_apply _ _
  map_add' _ _ := funext fun _ => map_add _ _ _
  map_smul' _ _ := funext fun _ => map_smul _ _ _

def readVertical (A : Atlas B S V ι) (i : ι) {s : S} {w : V}
    (r : A.Vertical s w) : V := A.frame i s r.val.2

omit [IsManifold 𝓘(ℝ,B) ∞ S] in
theorem read_iota (i : ι) (s : S) (v w : V) :
    A.readVertical i (A.iota s v w) = A.frame i s w := rfl

omit [IsManifold 𝓘(ℝ,B) ∞ S] in
theorem read_change (hi : s ∈ A.baseSet i) (hj : s ∈ A.baseSet j)
    {w : V} (r : A.Vertical s w) :
    A.coordChange i j s (A.readVertical i r) = A.readVertical j r :=
  A.change_frame hi hj _

namespace Connection

variable (D : Connection A)

/-- Take the two complex components of the actual real difference
between the section differential and its horizontal lift. -/
def nonlinear (p : Bool) (u : S → V) (s : S) (v : B) : A.Vertical s (u s) :=
  let L (r : B) := (show B × V from mfderiv 𝓘(ℝ,B) 𝓘(ℝ,B × V) (A.graph u) s r) -
    D.horizontal s (u s) r
  A.iota s (u s) (splitC p (L v).2 (L (Complex.I • v)).2)

theorem nonlinear_eq (p : Bool) {u : S → V} (hu : A.Smooth u) (s : S) (v : B) :
    D.nonlinear p u s v = A.iota s (u s) (D.deriv p u s v) := by
  simp only [nonlinear,D.covariant_eq hu,A.iota_apply,D.deriv_eq p hu]

theorem nonlinear_frame (p : Bool) (hi : s ∈ A.baseSet i) {u : S → V}
    (hu : A.Smooth u) (v : B) :
    A.readVertical i (D.nonlinear p u s v) =
      defect p (field (D.part p i s v)) (A.localValue u i s) v (chartAt B s s) := by
  rw [D.nonlinear_eq p hu,read_iota,D.defect_frame p hi hu]

/-- Vertical connection along the graph, with the fiberwise trivial
connection. Its expression in every frame is given below. -/
def pullback (p : Bool) (u : S → V) (W : A.Along u) (s : S) (v : B) : A.Vertical s (u s) :=
  let i := A.indexAt s
  A.iota s (u s) (pullbackD p 0 (field (D.part p i s v)) (A.localValue u i s)
    v (A.localValue ((A.alongEquiv u).symm W) i s) (chartAt B s s))

omit [IsManifold 𝓘(ℝ,B) ∞ S] in
theorem pullback_eq (p : Bool) (u W : S → V) (s : S) (v : B) :
    D.pullback p u (A.alongEquiv u W) s v =
      A.iota s (u s) (D.deriv p W s v) := by
  simp only [pullback,LinearEquiv.symm_apply_apply,vectorPullback,deriv]

theorem pullback_any_frame (p : Bool) (hi : s ∈ A.baseSet i) (u : S → V)
    {W : A.Along u} (hW : A.Smooth ((A.alongEquiv u).symm W)) (v : B) :
    A.readVertical i (D.pullback p u W s v) =
      pullbackD p 0 (field (D.part p i s v)) (A.localValue u i s)
        v (A.localValue ((A.alongEquiv u).symm W) i s) (chartAt B s s) := by
  obtain ⟨Z,rfl⟩ := (A.alongEquiv u).surjective W
  rw [LinearEquiv.symm_apply_apply] at hW
  rw [D.pullback_eq,read_iota,LinearEquiv.symm_apply_apply,D.pullback_frame p hi u hW]

end Connection
end Atlas
end NonlinearBKNMorphism.ClassicalBundles.Vector
