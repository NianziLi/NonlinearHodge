module
public import NonlinearBKNMorphism.Geometry.Vertical.Metric
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Algebra.BigOperators.Module

/-!
# Pullback along a section in a local frame

The maps r and s are pullback along the section and along the projection.
A tangent vector field v on the base is extended to X along the graph:
r ((L v) a) = v (r a). We use this chain rule to show that the pullback
does not depend on the extension of the differentiated section.
-/

@[expose] public section
noncomputable section
namespace NonlinearBKNMorphism.Vertical

open scoped BigOperators
variable {A B ι : Type*} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]
    {C : Chart A} {D : Horizontal C}

/-- Pullbacks of functions, a frame of the vertical bundle, and an
extension of the tangent of the graph in product coordinates. -/
structure SectionChart (C : Chart A) (B ι : Type*) [CommRing B] [Algebra ℂ B] where
  r : A →ₐ[ℂ] B
  s : B →ₐ[ℂ] A
  section_eq : ∀ b, r (s b) = b
  frame : C.V ≃ₗ[A] (ι → A)
  L : Fields B →+ Fields A
  chain : ∀ v a, r (L v a) = v (r a)
  mul : ∀ (g : B) (v : Fields B), L (g • v) = s g • L v

namespace SectionChart
variable (P : SectionChart C B ι)

def restrict (W : C.V) (i : ι) : B := P.r (P.frame W i)

def extend (w : ι → B) : C.V := P.frame.symm (fun i => P.s (w i))

@[simp] theorem restrict_extend (w : ι → B) : P.restrict (P.extend w) = w := by
  funext i
  simp [restrict, extend, P.section_eq]

@[simp] theorem restrict_add (W U : C.V) :
    P.restrict (W + U) = P.restrict W + P.restrict U := by
  funext i
  simp [restrict]

@[simp] theorem restrict_sub (W U : C.V) :
    P.restrict (W - U) = P.restrict W - P.restrict U := by
  funext i
  simp [restrict]

@[simp] theorem restrict_mul (a : A) (W : C.V) :
    P.restrict (a • W) = P.r a • P.restrict W := by
  funext i
  simp [restrict]

@[simp] theorem extend_add (w u : ι → B) :
    P.extend (w + u) = P.extend w + P.extend u := by
  apply P.frame.injective
  ext i
  simp [extend]

@[simp] theorem extend_mul (g : B) (w : ι → B) :
    P.extend (g • w) = P.s g • P.extend w := by
  apply P.frame.injective
  ext i
  simp [extend]

variable (F : D.FiberConnection)

/-- Definition 2.19 using the explicit frame extension. -/
def pullback (v : Fields B) (w : ι → B) : ι → B :=
  P.restrict (D.connection F (P.L v) (P.extend w))

theorem add_left (v t : Fields B) (w : ι → B) :
    P.pullback F (v + t) w = P.pullback F v w + P.pullback F t w := by
  simp only [pullback, map_add, Horizontal.add_left, restrict_add]

theorem add_right (v : Fields B) (w u : ι → B) :
    P.pullback F v (w + u) = P.pullback F v w + P.pullback F v u := by
  simp only [pullback, extend_add, Horizontal.add_right, restrict_add]

theorem smul_left (g : B) (v : Fields B) (w : ι → B) :
    P.pullback F (g • v) w = g • P.pullback F v w := by
  rw [pullback, P.mul, Horizontal.smul_left, restrict_mul, P.section_eq]
  rfl

theorem leibniz (g : B) (v : Fields B) (w : ι → B) :
    P.pullback F v (g • w) = (v g) • w + g • P.pullback F v w := by
  simp only [pullback, extend_mul, Horizontal.leibniz, restrict_add, restrict_mul,
    restrict_extend, P.chain, P.section_eq]

variable [Fintype ι]

/-- Any section vanishing along the graph is locally a sum of products
of functions vanishing there with individual frame vectors. -/
theorem vanish_induction {Q : C.V → Prop}
    (h₀ : Q 0) (ha : ∀ W U, Q W → Q U → Q (W + U))
    (hm : ∀ (a : A) (W : C.V), P.r a = 0 → Q (a • W))
    (W : C.V) (hw : P.restrict W = 0) : Q W := by
  classical
  let e : ι → C.V := fun i => P.frame.symm (Pi.single i 1)
  have he : W = ∑ i, P.frame W i • e i := by
    apply P.frame.injective
    ext j
    simp [e, Finset.sum_apply, Pi.single_apply]
  rw [he]
  apply Finset.sum_induction _ Q ha h₀
  intro i _
  exact hm _ _ (congrFun hw i)

theorem restrict_connection_zero (v : Fields B) (W : C.V) (hw : P.restrict W = 0) :
    P.restrict (D.connection F (P.L v) W) = 0 := by
  apply P.vanish_induction (Q := fun U => P.restrict (D.connection F (P.L v) U) = 0)
    _ _ _ W hw
  · have h := D.add_right F (P.L v) 0 0
    rw [add_zero] at h
    have h' : D.connection F (P.L v) 0 = 0 := (add_left_cancel (h.symm.trans
      (add_zero (D.connection F (P.L v) 0)).symm))
    funext i
    simp [h', restrict]
  · intro U Y hu hy
    rw [D.add_right, P.restrict_add, hu, hy, add_zero]
  · intro a U ha
    rw [D.leibniz, P.restrict_add, P.restrict_mul, P.restrict_mul, P.chain, ha]
    simp

/-- The right side of Definition 2.19 is independent of the extension
of W through the graph. -/
theorem pullback_eq (v : Fields B) (w : ι → B)
    (W : C.V) (hw : P.restrict W = w) :
    P.pullback F v w = P.restrict (D.connection F (P.L v) W) := by
  have hz := P.restrict_connection_zero F v (P.extend w - W) (by simp [hw])
  rw [pullback]
  calc
    _ = P.restrict (D.connection F (P.L v) ((P.extend w - W) + W)) := by rw [sub_add_cancel]
    _ = _ := by rw [D.add_right, P.restrict_add, hz, zero_add]

omit [Fintype ι] in
/-- Lemma 2.20. In adapted holomorphic coordinates the vertical frame
components are evaluation on the fiber coordinate functions zᵢ. -/
theorem pullback_dbar_holomorphic (hd : D.FiberDolbeault F)
    (z : ι → A) (hol : ∀ i X, X ∈ C.anti → X (z i) = 0)
    (frame : ∀ W : C.V, ∀ i, P.frame W i = W.val (z i))
    (v : Fields B) (hv : P.L v ∈ C.anti) (w : ι → B) :
    P.pullback F v w = fun i => v (w i) := by
  let Z : C.anti := ⟨P.L v,hv⟩
  funext i
  change P.r (P.frame (D.connection F Z (P.extend w)) i) = v (w i)
  rw [D.vert01_induced_dbar F hd, frame, C.dbar_coordinate Z _ _ (hol i), ← frame]
  change P.r (P.L v _) = _
  rw [P.chain]
  exact congrArg v (congrFun (P.restrict_extend w) i)

end SectionChart
end NonlinearBKNMorphism.Vertical
