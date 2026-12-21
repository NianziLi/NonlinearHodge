import NonlinearBKNMorphism.Geometry.Suspension.Suspension
import Mathlib.Topology.Path

/-! # Path lifts in the suspension -/

noncomputable section
open Topology

namespace NonlinearHodge.PaperGeometry.Suspension

variable {S E Γ Y : Type*} [Group Γ] [MulAction Γ E] [MulAction Γ Y]
  [TopologicalSpace S] [TopologicalSpace E] [TopologicalSpace Y]
  [TopologicalSpace Γ] [DiscreteTopology Γ] [ContinuousConstSMul Γ Y]

variable {a b : E}

/-- A lift of a base path to the cover gives the lift with constant fiber
coordinate upstairs, projected to the diagonal quotient. -/
def liftPath (path : Path a b) (y : Y) :
    Path (quotientMap (Γ := Γ) (a,y)) (quotientMap (Γ := Γ) (b,y)) := by
  let g : E → Total Γ E Y := fun z => quotientMap (z,y)
  have hg : Continuous g := continuous_quotient_mk'.comp (continuous_id.prodMk continuous_const)
  exact path.map hg

omit [TopologicalSpace Γ] [DiscreteTopology Γ] [ContinuousConstSMul Γ Y] in
@[simp] theorem liftPath_apply (path : Path a b) (y : Y) (t : unitInterval) :
    liftPath (Γ := Γ) path y t = quotientMap (path t,y) := rfl

omit [TopologicalSpace S] [TopologicalSpace Γ] [DiscreteTopology Γ] [ContinuousConstSMul Γ Y] in
theorem liftPath_projects (p : E → S) (invariant : ∀ g : Γ, ∀ z : E, p (g • z) = p z)
    (path : Path a b) (y : Y) (t : unitInterval) :
    project p invariant (liftPath (Γ := Γ) path y t) = p (path t) := rfl

omit [TopologicalSpace Γ] [DiscreteTopology Γ] [ContinuousConstSMul Γ Y] in
/-- If a lift on the covering ends at a deck translate, the endpoint
in the original suspension fiber is expressed by the inverse action. -/
theorem liftPath_monodromy (path : Path a b) (y : Y) (g : Γ) (h : b = g • a) :
    liftPath (Γ := Γ) path y 1 = quotientMap (Γ := Γ) (a,g⁻¹ • y) := by
  rw [liftPath_apply, path.target, h]
  apply Quotient.sound
  exact ⟨g, Prod.ext rfl (by simp [smul_smul])⟩

section Horizontality

variable (p : E → S) (invariant : ∀ g : Γ, ∀ z : E, p (g • z) = p z)
  {O : Set S} (C : DeckChart p invariant O)

/-- On a path segment contained in one base chart, the covering deck
coordinate is constant. Here the domain is the connected unit interval,
and the deck group carries the discrete topology. -/
theorem deckCoordinate_constant (path : Path a b) (inPatch : ∀ t, p (path t) ∈ O)
    (r t : unitInterval) :
    (C.product ⟨path r, inPatch r⟩).2 = (C.product ⟨path t, inPatch t⟩).2 := by
  let d (z : unitInterval) := (C.product ⟨path z, inPatch z⟩).2
  have hd : Continuous d :=
    (C.product.continuous_toFun.comp (path.continuous.subtype_mk inPatch)).snd
  have h := (isPreconnected_range hd).subsingleton
  exact h (Set.mem_range_self r) (Set.mem_range_self t)

omit [TopologicalSpace Y] [ContinuousConstSMul Γ Y] in
/-- The lifted path has constant fiber coordinate in each product chart.
This is horizontality for the product horizontal distribution. -/
theorem liftPath_horizontal (path : Path a b) (inPatch : ∀ t, p (path t) ∈ O)
    (y : Y) (r t : unitInterval) :
    (chartOnRep p invariant C ⟨(path r, y), inPatch r⟩).2 =
      (chartOnRep p invariant C ⟨(path t, y), inPatch t⟩).2 := by
  change (C.product ⟨path r, inPatch r⟩).2⁻¹ • y =
    (C.product ⟨path t, inPatch t⟩).2⁻¹ • y
  rw [deckCoordinate_constant p invariant C path inPatch r t]

end Horizontality


section Complete

variable (p : E → S) (invariant : ∀ g : Γ, ∀ z : E, p (g • z) = p z)

/-- Existence of lifts of paths with prescribed starting point on the
cover. The lifted endpoint is retained as data. -/
def HasCoverPathLifts : Prop :=
  ∀ (x : E) {s : S} (γ : Path (p x) s), ∃ (z : E) (lift : Path x z),
    ∀ t, p (lift t) = γ t

variable (h : HasCoverPathLifts p)

include h in
omit [TopologicalSpace Γ] [DiscreteTopology Γ] [ContinuousConstSMul Γ Y] in
/-- Projection of covering lifts gives a lift through every initial point
of the suspension, on the entire unit interval. -/
theorem hasLiftedPaths (x : Total Γ E Y) {s : S}
    (γ : Path (project p invariant x) s) :
    ∃ z : Total Γ E Y, ∃ lift : Path x z, ∀ t, project p invariant (lift t) = γ t := by
  induction x using Quotient.inductionOn with
  | h a =>
    obtain ⟨z, ℓ, he⟩ := h a.1 γ
    exact ⟨quotientMap (z, a.2), liftPath (Γ := Γ) ℓ a.2, he⟩

end Complete

end NonlinearHodge.PaperGeometry.Suspension
