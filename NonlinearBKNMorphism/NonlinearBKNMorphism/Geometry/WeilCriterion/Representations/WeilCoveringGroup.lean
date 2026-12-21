import NonlinearBKNMorphism.Geometry.WeilCriterion.WeilSurface
import NonlinearBKNMorphism.Geometry.Coverings.CoverDeckGroup
import Mathlib.Topology.Algebra.Group.Basic

/-! # The deck kernel of a topological group covering -/

noncomputable section

open Topology CategoryTheory

namespace NonlinearHodge.PaperGeometry.Weil

open Suspension

universe u
variable {U G : Type u} [Group U] [TopologicalSpace U] [IsTopologicalGroup U]
  [Group G] [TopologicalSpace G]
  (p : U →* G) (cover : IsCoveringMap p)

include cover in
/-- The kernel of a covering homomorphism from a connected topological
group is central. Conjugating a kernel element and keeping it constant
give two lifts of the same map, with equal values at the identity. -/
theorem covering_kernel_le_center [PreconnectedSpace U] :
    p.ker ≤ Subgroup.center U := by
  intro k hk
  have hp : p k = 1 := hk
  have hcomp : p ∘ (fun a : U => a * k * a⁻¹) = p ∘ (fun _ => k) := by
    funext a
    change p (a * k * a⁻¹) = p k
    simp [hp]
  have eq : (fun a : U => a * k * a⁻¹) = fun _ => k :=
    cover.eq_of_comp_eq ((continuous_id.mul continuous_const).mul continuous_inv)
      continuous_const hcomp 1 (by simp)
  apply Subgroup.mem_center_iff.mpr
  intro a
  have h := congrFun eq a
  change a * k * a⁻¹ = k at h
  have h' := congrArg (fun x : U => x * a) h
  simpa [mul_assoc] using h'

variable (onto : Function.Surjective p)

/-- Choose a lift at every point, choosing the identity over the identity. -/
private def groupCoverFrame (s : G) : CoverFiber p s := by
  classical
  exact if h : s = 1 then ⟨1, p.map_one.trans h.symm⟩ else
    ⟨(onto s).choose, (onto s).choose_spec⟩

omit [TopologicalSpace U] [IsTopologicalGroup U] [TopologicalSpace G] in
private theorem groupCoverFrame_one :
    groupCoverFrame p onto 1 = ⟨1,p.map_one⟩ := by
  classical
  simp [groupCoverFrame]

omit [TopologicalSpace U] [IsTopologicalGroup U] [TopologicalSpace G] in
private theorem groupCover_invariant (g : p.ker) (u : U) : p (g • u) = p u := by
  have h : p g.val = 1 := g.property
  change p (g.val * u) = p u
  rw [map_mul, h, one_mul]

omit [TopologicalSpace U] [IsTopologicalGroup U] [TopologicalSpace G] in
private theorem groupCover_free (s : G) (g : p.ker)
    (h : g • (groupCoverFrame p onto s).val = (groupCoverFrame p onto s).val) :
    g = 1 := by
  apply Subtype.ext
  apply mul_right_cancel (b := (groupCoverFrame p onto s).val)
  exact h.trans (one_mul _).symm

omit [TopologicalSpace U] [IsTopologicalGroup U] [TopologicalSpace G] in
private theorem groupCover_transitive (s : G) (b : CoverFiber p s) :
    ∃ g : p.ker, g • (groupCoverFrame p onto s).val = b.val := by
  let a := groupCoverFrame p onto s
  refine ⟨⟨b.val * a.val⁻¹, ?_⟩, ?_⟩
  · change p (b.val * a.val⁻¹) = 1
    rw [map_mul, map_inv, b.property, a.property, mul_inv_cancel]
  · change b.val * a.val⁻¹ * a.val = b.val
    rw [inv_mul_cancel_right]

/-- The actual fundamental group at the identity is the kernel of the
simply connected covering homomorphism. The identification uses inverse
endpoint displacement, as in the fundamental-group convention of the
suspension construction. -/
def fundamentalGroupEquivCoverKernel [SimplyConnectedSpace U] :
    FundamentalGroup G (1 : G) ≃* p.ker :=
  deckGroupEquiv cover (groupCover_invariant p) (groupCoverFrame p onto)
    (groupCover_free p onto) (groupCover_transitive p onto) 1

attribute [local instance] Path.Homotopic.setoid

/-- The based fundamental-group identification is computed by lifting
the actual loop through the identity in the covering group. -/
theorem fundamentalGroupEquivCoverKernel_fromPath [SimplyConnectedSpace U]
    (γ : Path (1 : G) 1) :
    (fundamentalGroupEquivCoverKernel p cover onto (FundamentalGroup.fromPath (X := TopCat.of G) (x := 1) ⟦γ⟧)).val =
      (coverEndpoint cover γ ⟨1,p.map_one⟩).val⁻¹ := by
  let d := displacement cover (groupCoverFrame p onto) (groupCover_transitive p onto) γ
  change d.val⁻¹ = _
  have h := displacement_spec cover (groupCoverFrame p onto) (groupCover_transitive p onto) γ
  change d.val * (groupCoverFrame p onto 1).val = (coverEndpoint cover γ (groupCoverFrame p onto 1)).val at h
  rw [groupCoverFrame_one, mul_one] at h
  exact congrArg Inv.inv h

section Surface

variable {A L : Type u} [CommGroup A] [Group L]
  [TopologicalSpace (A × L)] [IsTopologicalGroup (A × L)] [SimplyConnectedSpace (A × L)]
  (q : A × L →* G) (cov : IsCoveringMap q) (surj : Function.Surjective q)

/-- The lifted surface relator determines an element of the actual
fundamental group of the structure group via its simply connected cover. -/
def surfaceFundamentalClass {g : ℕ} (ρ : SurfaceGroup g →* G)
    (lifts : Fin g × Bool → A × L)
    (hl : ∀ j, q (lifts j) = ρ (PresentedGroup.of j)) : FundamentalGroup G (1 : G) :=
  (fundamentalGroupEquivCoverKernel q cov surj).symm (deckWord q ρ lifts hl)

/-- The class is independent of the choices of lifts of the generators.
Centrality here follows from the covering homomorphism. -/
theorem surfaceFundamentalClass_independent {g : ℕ} (ρ : SurfaceGroup g →* G)
    (lifts lifts' : Fin g × Bool → A × L) (hl hl') :
    surfaceFundamentalClass q cov surj ρ lifts hl = surfaceFundamentalClass q cov surj ρ lifts' hl' := by
  unfold surfaceFundamentalClass
  rw [deckWord_independent q (covering_kernel_le_center q cov) ρ lifts lifts' hl hl']

/-- Lemma 3.23 at the level of the topological fundamental group for
the commutator class of the flat representation. -/
theorem surfaceFundamentalClass_is_torsion {g : ℕ} [Finite (q.comp (MonoidHom.inr A L)).ker]
    (ρ : SurfaceGroup g →* G) (lifts : Fin g × Bool → A × L) (hl) :
    IsOfFinOrder (surfaceFundamentalClass q cov surj ρ lifts hl) := by
  obtain ⟨n,hn,h⟩ := isOfFinOrder_iff_pow_eq_one.mp (deckWord_is_torsion q ρ lifts hl)
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨n,hn,?_⟩
  unfold surfaceFundamentalClass
  rw [← map_pow, h, map_one]

end Surface

end NonlinearHodge.PaperGeometry.Weil
