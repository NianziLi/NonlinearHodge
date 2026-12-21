import NonlinearBKNMorphism.Analysis.ChernLu.SimpleIdeals
import Batteries.Tactic.OpenPrivate

/-!
# The tangent summands of a symmetric pair

For a simple ideal S the horizontal part of S is irreducible under
the infinitesimal isotropy action. A nonzero invariant subspace T
generates the ideal T + [T,T]. Killing orthogonality proves that
directions normal to T commute with T.
-/

noncomputable section
namespace NonlinearBKNMorphism.ChernLu.Normal

open Filter Bochner Coupling.Global Coupling.Associated Semisimple NonlinearHodge.PaperGeometry
open ComplexFiberBundle.Algebra.LieGroups
open scoped Manifold ContDiff Topology InnerProductSpace
open private orthogonalProjection pullForm from
  NonlinearBKNMorphism.Algebra.LieTheory.OrthogonalCommutator

attribute [local instance high] InnerProductSpace.complexToReal

universe u v

variable {G : Type*} {E : Type v} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E G]
    [LieGroup 𝓘(ℝ,E) ∞ G] [FiniteDimensional ℝ E]

namespace Semisimple

theorem killing_assoc (a b c : E) :
    killing G E (commutator G a b) c = killing G E a (commutator G b c) := by
  let _ := tangentRing G E
  let _ := tangentAlgebra G E
  have he (a b : E) : commutator G a b = ⁅a,b⁆ := (bracket_apply G E a b).symm
  rw [he,he]
  exact LieModule.traceForm_apply_lie_apply ℝ E E a b c

end Semisimple

namespace HomogeneousOrbit

variable {Y : ComplexManifold.{u}} {η : Subfibrations.TwoForm Y.model Y.carrier}
    (P : HomogeneousOrbit G E η)
    (hη : Subfibrations.Hermitian (baseComplex Y.model Y.carrier) η)
    (hG : GroupSemisimple G E) (hk : IsCompact (P.isotropy : Set G))
    (hs : P.NoncompactType)

/-- The symmetric-pair bracket relation on the Killing complement. -/
def Symmetric : Prop :=
  ∀ a ∈ P.complement, ∀ b ∈ P.complement, D E Y.model P.π 1 (commutator G a b) = 0

variable (hc : P.Symmetric)
    {T : Submodule ℝ E} (ht : T ≤ P.complement)
    (hi : ∀ a, D E Y.model P.π 1 a = 0 → ∀ x ∈ T, commutator G a x ∈ T)

include hs ht in
private theorem project (a : E) (ha : a ∈ P.complement) :
    ∃ t ∈ T, ∀ x ∈ T, killing G E (a-t) x = 0 := by
  let _ := tangentRing G E
  let _ := tangentAlgebra G E
  let B := pullForm P.complement.subtype (killingForm ℝ E)
  have hsym (x y : P.complement) : B x y = B y x := killing_symmetric (G := G) (x:E) (y:E)
  have hp (x : P.complement) (hx : x ≠ 0) : 0 < B x x :=
    hs x x.property (fun h => hx (Subtype.ext h))
  obtain ⟨y,hy,he⟩ := orthogonalProjection B hsym hp (T.comap P.complement.subtype) ⟨a,ha⟩
  exact ⟨y,hy,fun x hx => he ⟨x,ht hx⟩ hx⟩

include hs ht hc hi hG hk in
private theorem bracket_rep (a : E) (ha : a ∈ P.complement) :
    ∃ t ∈ T, ∀ x ∈ T, commutator G a x = commutator G t x := by
  obtain ⟨t,ht',he⟩ := P.project hs ht a ha
  refine ⟨t,ht',?_⟩
  intro x hx
  let w := commutator G (a-t) x
  have hw : D E Y.model P.π 1 w = 0 := hc _ (P.complement.sub_mem ha (ht ht')) _ (ht hx)
  have hw' : commutator G x w ∈ T := by
    rw [commutator_swap]
    exact T.neg_mem (hi _ hw _ hx)
  have hz : w = 0 := by
    by_contra hn
    apply (P.killing_negative hG hk w hw hn).ne
    exact (killing_assoc (G := G) (a-t) x w).trans (he _ hw')
  unfold w at hz
  rw [← bracket_apply,map_sub,sub_apply,bracket_apply,bracket_apply] at hz
  exact sub_eq_zero.mp hz

include hη hG hk in
private theorem split (a : E) :
    ∃ x ∈ P.complement, D E Y.model P.π 1 (a-x) = 0 := by
  have hneg (a : E) (h : P.projection hη a = 0) (h₀ : a ≠ 0) : killing G E a a < 0 :=
    P.killing_negative hG hk a ((P.vertical_iff hη a).mp h) h₀
  obtain ⟨x,hx,hx'⟩ := horizontal_rep (P.projection hη) (killing G E) hneg a
  refine ⟨x,fun y hy => hx' y ((P.vertical_iff hη y).mpr hy),?_⟩
  exact (P.vertical_iff hη _).mp (by rw [map_sub,hx,sub_self])

include hη hG hk hs hc hi ht in
private theorem generate :
    ∃ J : Submodule ℝ E, T ≤ J ∧
      (∀ a, ∀ x ∈ J, commutator G a x ∈ J) ∧
      (∀ S : Submodule ℝ E, SimpleIdeal G S → T ≤ S → J ≤ S) ∧
      J ⊓ P.complement ≤ T := by
  let A : Set E := {z | ∃ x ∈ T, ∃ y ∈ T, z = commutator G x y}
  let U := Submodule.span ℝ A
  let J := T ⊔ U
  have hT : T ≤ J := le_sup_left
  have hU : U ≤ J := le_sup_right
  have hu (x : E) (hx : x ∈ T) (y : E) (hy : y ∈ T) : commutator G x y ∈ U :=
    Submodule.subset_span (s := A) ⟨x,hx,y,hy,rfl⟩
  have hv : U ≤ LinearMap.ker (D E Y.model P.π 1).toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x,hx,y,hy,rfl⟩
    exact hc _ (ht hx) _ (ht hy)
  refine ⟨J,hT,?_,?_,?_⟩
  · intro a
    obtain ⟨m,hm,hk'⟩ := P.split hη hG hk a
    obtain ⟨t,ht',he⟩ := P.bracket_rep hG hk hs hc ht hi m hm
    let k := a-m
    have h₁ (x : E) (hx : x ∈ T) : commutator G a x ∈ J := by
      rw [show a = k+m by exact (sub_add_cancel a m).symm,← bracket_apply,map_add,
        add_apply,bracket_apply,bracket_apply,he _ hx]
      exact J.add_mem (hT (hi _ hk' _ hx)) (hU (hu _ ht' _ hx))
    have h₂ (x : E) (hx : x ∈ T) (y : E) (hy : y ∈ T) :
        commutator G (commutator G a x) y ∈ J := by
      rw [show a = k+m by exact (sub_add_cancel a m).symm,← bracket_apply G E (k+m),map_add,
        add_apply,bracket_apply,bracket_apply,← bracket_apply,map_add,
        add_apply,bracket_apply,bracket_apply]
      exact J.add_mem (hU (hu _ (hi _ hk' _ hx) _ hy)) (hT (hi _ (hc _ hm _ (ht hx)) _ hy))
    have h₃ : J ≤ J.comap (Semisimple.bracket G E a).toLinearMap := by
      apply sup_le
      · intro x hx
        change Semisimple.bracket G E a x ∈ J
        rw [bracket_apply]
        exact h₁ _ hx
      · apply Submodule.span_le.mpr
        rintro _ ⟨x,hx,y,hy,rfl⟩
        change Semisimple.bracket G E a (commutator G x y) ∈ J
        rw [← bracket_apply,bracket_jacobi]
        simp only [bracket_apply]
        apply J.add_mem (h₂ _ hx _ hy)
        rw [commutator_swap]
        exact J.neg_mem (h₂ _ hy _ hx)
    intro x hx
    rw [← bracket_apply]
    exact h₃ hx
  · intro S hS h
    refine sup_le h (Submodule.span_le.mpr ?_)
    rintro _ ⟨x,hx,y,hy,rfl⟩
    exact hS.stable _ _ (h hy)
  · intro x hx
    obtain ⟨t,ht',u,hu',rfl⟩ := Submodule.mem_sup.mp hx.1
    have hum : u ∈ P.complement := by
      simpa using P.complement.sub_mem hx.2 (ht ht')
    have he : u = 0 := by
      by_contra hn
      exact (hs _ hum hn).ne' (hum _ (hv hu'))
    rwa [he,add_zero]

include hη hG hk hs hc in
theorem simple_tangent {S : Submodule ℝ E} (hS : SimpleIdeal G S)
    (T : Submodule ℝ E) (hT : T ≤ S ⊓ P.complement)
    (hi : ∀ a, D E Y.model P.π 1 a = 0 → ∀ x ∈ T, commutator G a x ∈ T)
    (hn : T ≠ ⊥) : T = S ⊓ P.complement := by
  obtain ⟨J,h₁,h₂,h₃,h₄⟩ := P.generate hη hG hk hs hc (hT.trans inf_le_right) hi
  have he : J = S := hS.minimal J (h₃ _ hS (hT.trans inf_le_left)) h₂
    (fun h => hn (bot_unique (h₁.trans_eq h)))
  exact le_antisymm hT (he ▸ h₄)

include hη hG hk hs hc in
theorem tangent_factors [ConnectedSpace G] :
    ∃ (ι : Type v) (_ : DecidableEq ι) (_ : Fintype ι) (L : P.TangentFactors ι),
      ∀ i, SimpleIdeal G (L.space i) := by
  obtain ⟨ι,hι,hF,S,h₁,h₂⟩ := simple_decomposition hG
  exact ⟨ι,hι,hF,⟨S,h₁,fun i => (h₂ i).invariant,fun i =>
    P.simple_tangent hη hG hk hs hc (h₂ i)⟩, h₂⟩

end HomogeneousOrbit
end NonlinearBKNMorphism.ChernLu.Normal
