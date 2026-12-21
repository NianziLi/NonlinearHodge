import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.LocallyConstant.Basic
import NonlinearBKNMorphism.Geometry.Suspension.SuspensionPath

/-! # Complete horizontal lifts in a suspension over a covering space -/

noncomputable section
open Topology

namespace NonlinearHodge.PaperGeometry.Suspension

variable {E S : Type*} [TopologicalSpace E] [TopologicalSpace S]
  {p : E → S} (cover : IsCoveringMap p)

include cover

/-- The path lift hypothesis used for suspension paths follows from the
covering-map property, including for paths on the entire closed interval. -/
theorem hasCoverPathLifts_of_covering : HasCoverPathLifts p := by
  intro x s γ
  obtain ⟨e, he, hzero⟩ := cover.exists_path_lifts γ.toContinuousMap x γ.source
  exact ⟨e 1, ⟨e, hzero, rfl⟩, fun t => congrFun he t⟩

variable {Γ Y : Type*} [Group Γ] [MulAction Γ E] [MulAction Γ Y] [TopologicalSpace Y]
  (invariant : ∀ g : Γ, ∀ z : E, p (g • z) = p z)

/-- Every suspension point lifts a prescribed base path on its full domain. -/
theorem hasLiftedPaths_of_covering (x : Total Γ E Y) {s : S}
    (γ : Path (project p invariant x) s) :
    ∃ z : Total Γ E Y, ∃ lift : Path x z, ∀ t, project p invariant (lift t) = γ t :=
  hasLiftedPaths p invariant (hasCoverPathLifts_of_covering cover) x γ

omit [TopologicalSpace Y] in
/-- Parallel transport through a chosen representative has the same terminal
point for paths homotopic relative to their endpoints. -/
theorem transport_endpoint_homotopy {x : E} {s : S} (γ δ : Path (p x) s)
    (h : γ.Homotopic δ) (y : Y) :
    quotientMap (Γ := Γ) (cover.liftPath γ.toContinuousMap x γ.source 1, y) =
      quotientMap (Γ := Γ) (cover.liftPath δ.toContinuousMap x δ.source 1, y) := by
  exact congrArg (fun e => quotientMap (Γ := Γ) (e, y))
    (cover.liftPath_apply_one_eq_of_homotopicRel h x γ.source δ.source)

section Horizontal

variable [TopologicalSpace Γ] [DiscreteTopology Γ]

/-- In flat suspension charts, a path is horizontal when the fiber
coordinate is locally constant on each chart preimage. -/
def ChartHorizontal (hp : Continuous p) (α : unitInterval → Total Γ E Y) : Prop :=
  ∀ (O : Set S) (hO : IsOpen O) (C : DeckChart p invariant O),
    IsLocallyConstant (fun t : {t : unitInterval // project p invariant (α t) ∈ O} =>
      (toProduct p invariant C hp hO ⟨α t.val, t.property⟩).2)

omit cover in
theorem liftPath_chartHorizontal {a b : E} (η : Path a b) (y : Y) (hp : Continuous p) :
    ChartHorizontal invariant hp (liftPath (Γ := Γ) η y) := by
  intro O hO C
  let Z := {t : unitInterval // p (η t) ∈ O}
  let d (t : Z) := (C.product ⟨η t.val, t.property⟩).2
  have hd : Continuous d :=
    (C.product.continuous_toFun.comp
      ((η.continuous.comp continuous_subtype_val).subtype_mk _)).snd
  have hl := ((IsLocallyConstant.iff_continuous d).2 hd).comp (fun g : Γ => g⁻¹ • y)
  change IsLocallyConstant (fun t : Z =>
    (toProduct p invariant C hp hO (restrictedQuotient p invariant ⟨(η t.val,y),t.property⟩)).2)
  simp_rw [toProduct_onRep]
  exact hl

/-- Complete horizontal lifting for any base path starting at an arbitrary
point in the suspension, measured in all the flat covering charts. -/
theorem exists_horizontal_lift (x : Total Γ E Y) {s : S} (γ : Path (project p invariant x) s) :
    ∃ z : Total Γ E Y, ∃ lift : Path x z,
      (∀ t, project p invariant (lift t) = γ t) ∧ ChartHorizontal invariant cover.continuous lift := by
  induction x using Quotient.inductionOn with
  | h a =>
    obtain ⟨b, η, hη⟩ := hasCoverPathLifts_of_covering cover a.1 γ
    exact ⟨quotientMap (b,a.2), liftPath (Γ := Γ) η a.2, hη,
      liftPath_chartHorizontal invariant η a.2 cover.continuous⟩

end Horizontal
end NonlinearHodge.PaperGeometry.Suspension
