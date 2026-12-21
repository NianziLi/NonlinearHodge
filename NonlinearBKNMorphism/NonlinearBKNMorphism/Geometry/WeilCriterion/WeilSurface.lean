import NonlinearBKNMorphism.Geometry.WeilCriterion.Weil
import Mathlib.GroupTheory.PresentedGroup
import Mathlib.GroupTheory.Subgroup.Center
import Mathlib.Tactic.Group

/-! # The characteristic element of a surface representation (Lemma 3.23) -/

namespace NonlinearHodge.PaperGeometry.Weil

variable {Γ G H : Type*} [Group Γ] [Group G] [Group H]

/-- Evaluate the oriented surface relator on a list of handle indices. -/
def handleWord {ι : Type*} (u : ι × Bool → G) (indices : List ι) : G :=
  liftedSurfaceWord (indices.map fun i => (u (i, false), u (i, true)))

theorem map_handleWord {ι : Type*} (p : G →* H) (u : ι × Bool → G) (indices : List ι) :
    p (handleWord u indices) = handleWord (p ∘ u) indices := by
  induction indices with
  | nil => exact p.map_one
  | cons i tail ih =>
    change p ((u (i,false) * u (i,true) * (u (i,false))⁻¹ * (u (i,true))⁻¹) *
      handleWord u tail) = _
    simp only [map_mul, map_inv, ih]
    rfl

/-- The algebraically presented orientable surface group in genus g. -/
def surfaceRelator (g : ℕ) : FreeGroup (Fin g × Bool) :=
  handleWord FreeGroup.of (List.finRange g)

abbrev SurfaceGroup (g : ℕ) := PresentedGroup ({surfaceRelator g} : Set _)

theorem representation_relation {g : ℕ} (ρ : SurfaceGroup g →* G) :
    handleWord (fun j => ρ (PresentedGroup.of j)) (List.finRange g) = 1 := by
  let q := PresentedGroup.mk ({surfaceRelator g} : Set _)
  have rel := PresentedGroup.one_of_mem (rels := ({surfaceRelator g} : Set _))
    (Set.mem_singleton (surfaceRelator g))
  have h : (ρ.comp q) (surfaceRelator g) = 1 := by
    change ρ (q (surfaceRelator g)) = 1
    rw [show q (surfaceRelator g) = 1 from rel, map_one]
  change (ρ.comp q) (handleWord FreeGroup.of (List.finRange g)) = 1 at h
  rw [map_handleWord] at h
  exact h

private theorem comm_twist (a b c d : Γ) (hc : c ∈ Subgroup.center Γ)
    (hd : d ∈ Subgroup.center Γ) :
    (a * c) * (b * d) * (a * c)⁻¹ * (b * d)⁻¹ = a * b * a⁻¹ * b⁻¹ := by
  calc
    _ = a * (c * (b*d)) * c⁻¹ * a⁻¹ * (b*d)⁻¹ := by group
    _ = a * b * (d * a⁻¹) * d⁻¹ * b⁻¹ := by
      rw [← (Subgroup.mem_center_iff.mp hc (b*d))]
      group
    _ = _ := by
      rw [← (Subgroup.mem_center_iff.mp hd a⁻¹)]
      group

theorem handleWord_lift_independent {ι : Type*} (p : Γ →* G)
    (central : p.ker ≤ Subgroup.center Γ) {u v : ι × Bool → Γ}
    (same : ∀ j, p (u j) = p (v j)) (indices : List ι) :
    handleWord u indices = handleWord v indices := by
  have hc (j) : (v j)⁻¹ * u j ∈ Subgroup.center Γ := by
    apply central
    change p ((v j)⁻¹ * u j) = 1
    simp [same]
  induction indices with
  | nil => rfl
  | cons i tail ih =>
    have h := comm_twist (v (i,false)) (v (i,true)) _ _ (hc (i,false)) (hc (i,true))
    simp only [mul_inv_cancel_left] at h
    exact congrArg₂ (· * ·) h ih

/-- The product of commutators is a deck transformation for every choice of
lifts of the generators of a surface representation. -/
def deckWord {g : ℕ} (p : Γ →* G) (ρ : SurfaceGroup g →* G)
    (u : Fin g × Bool → Γ) (hu : ∀ j, p (u j) = ρ (PresentedGroup.of j)) : p.ker :=
  ⟨handleWord u (List.finRange g), by
    change p (handleWord u _) = 1
    rw [map_handleWord, show p ∘ u = _ from funext hu]
    exact representation_relation ρ⟩

theorem deckWord_independent {g : ℕ} (p : Γ →* G) (central : p.ker ≤ Subgroup.center Γ)
    (ρ : SurfaceGroup g →* G) (u v : Fin g × Bool → Γ) (hu hv) :
    deckWord p ρ u hu = deckWord p ρ v hv :=
  Subtype.ext (handleWord_lift_independent p central (fun j => (hu j).trans (hv j).symm) _)

/-- Vanishing of the deck word is exactly the obstruction to lifting the
surface representation through a central extension. -/
theorem deckWord_eq_one_iff_lift {g : ℕ} (p : Γ →* G) (central : p.ker ≤ Subgroup.center Γ)
    (ρ : SurfaceGroup g →* G) (u : Fin g × Bool → Γ) (hu) :
    deckWord p ρ u hu = 1 ↔ ∃ σ : SurfaceGroup g →* Γ, p.comp σ = ρ := by
  constructor
  · intro h
    have relation : ∀ w ∈ ({surfaceRelator g} : Set _), FreeGroup.lift u w = 1 := by
      intro w hw
      obtain rfl := Set.mem_singleton_iff.mp hw
      rw [surfaceRelator, map_handleWord]
      have he : FreeGroup.lift u ∘ FreeGroup.of = u := funext fun _ => FreeGroup.lift_apply_of
      rw [he]
      exact congrArg Subtype.val h
    refine ⟨PresentedGroup.toGroup relation, PresentedGroup.ext fun j => ?_⟩
    simpa only [MonoidHom.comp_apply, PresentedGroup.toGroup.of] using hu j
  · rintro ⟨σ, hσ⟩
    apply Subtype.ext
    change handleWord u _ = 1
    rw [handleWord_lift_independent p central (v := fun j => σ (PresentedGroup.of j))
      (fun j => (hu j).trans (congrArg (fun f : SurfaceGroup g →* G => f (PresentedGroup.of j)) hσ.symm)) _]
    exact representation_relation σ

section Reductive
variable {A L : Type*} [CommGroup A] [Group L]

/-- For a covering group written as a product of the central and semisimple
factors, the kernel of the first projection on the deck group embeds in
the kernel of the covering map restricted to the second factor. -/
theorem finite_central_projection_kernel (p : A × L →* G)
    [Finite (p.comp (MonoidHom.inr A L)).ker] :
    Finite ((MonoidHom.fst A L).comp p.ker.subtype).ker := by
  let toSemisimple (z : ((MonoidHom.fst A L).comp p.ker.subtype).ker) :
      (p.comp (MonoidHom.inr A L)).ker :=
    ⟨z.val.val.2, by
      have h1 : z.val.val.1 = 1 := z.property
      change p (1, z.val.val.2) = 1
      rw [← h1]
      exact z.val.property⟩
  apply Finite.of_injective toSemisimple
  intro z w h
  apply Subtype.ext
  apply Subtype.ext
  exact Prod.ext (z.property.trans w.property.symm)
    (congrArg (fun a : (p.comp (MonoidHom.inr A L)).ker => a.val) h)

/-- Lemma 3.23 for the deck element of an actual surface representation,
under the reductive product decomposition and finite semisimple kernel. -/
theorem deckWord_is_torsion {g : ℕ} (p : A × L →* G)
    [Finite (p.comp (MonoidHom.inr A L)).ker]
    (ρ : SurfaceGroup g →* G) (u : Fin g × Bool → A × L) (hu) :
    IsOfFinOrder (deckWord p ρ u hu) := by
  letI := finite_central_projection_kernel p
  exact surface_characteristic_is_torsion p.ker (MonoidHom.fst A L) _
    ((List.finRange g).map fun i => (u (i,false), u (i,true))) rfl

end Reductive
end NonlinearHodge.PaperGeometry.Weil
