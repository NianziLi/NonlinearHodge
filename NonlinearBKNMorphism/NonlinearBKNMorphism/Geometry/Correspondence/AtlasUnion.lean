import NonlinearBKNMorphism.Geometry.Correspondence.AdaptedCoordinates
import Mathlib.Topology.OpenPartialHomeomorph.Constructions

/-! # Smooth charts on disjoint open patches -/

noncomputable section
namespace NonlinearBKNMorphism.Graphs.Hamiltonian

open Set
open scoped Manifold ContDiff

universe u v

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : Type v} [TopologicalSpace X]

/-- A parametrization with smooth inverse on the indicated part of its source. -/
def RegularPatch (M : Type u) [NormedAddCommGroup M] [NormedSpace ℝ M] [ChartedSpace M X]
    (p : OpenPartialHomeomorph E X) (A : Set E) : Prop :=
  A ⊆ p.source ∧ ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,M) ∞ p A ∧
    ContMDiffOn 𝓘(ℝ,M) 𝓘(ℝ,E) ∞ p.symm (p '' A)

namespace RegularPatch

variable {M : Type u} [NormedAddCommGroup M] [NormedSpace ℝ M] [ChartedSpace M X]
  {p q : OpenPartialHomeomorph E X} {A T : Set E}

theorem mono (hp : RegularPatch M p A) (h : T ⊆ A) : RegularPatch M p T :=
  ⟨h.trans hp.1, hp.2.1.mono h, hp.2.2.mono (image_mono h)⟩

theorem inv (hp : RegularPatch M p p.source) :
    ContMDiffOn 𝓘(ℝ,M) 𝓘(ℝ,E) ∞ p.symm p.target := by
  simpa only [p.image_source_eq_target] using hp.2.2

/-- Restrict each chart to its open patch before taking the disjoint union.
The inverse is smooth on both open images. -/
theorem union (hp : RegularPatch M p A) (hq : RegularPatch M q T)
    (ha : IsOpen A) (ht : IsOpen T) (hd : Disjoint A T)
    (hd' : Disjoint (p '' A) (q '' T)) :
    ∃ r : OpenPartialHomeomorph E X, r.source = A ∪ T ∧ RegularPatch M r r.source ∧
      EqOn r p A ∧ EqOn r q T := by
  classical
  let f := p.restrOpen A ha
  let g := q.restrOpen T ht
  have hfa : f.source = A := inter_eq_self_of_subset_right hp.1
  have hgt : g.source = T := inter_eq_self_of_subset_right hq.1
  have hfi : f.target = p '' A := by rw [← f.image_source_eq_target, hfa]; rfl
  have hgi : g.target = q '' T := by rw [← g.image_source_eq_target, hgt]; rfl
  have hds : Disjoint f.source g.source := by rwa [hfa,hgt]
  have hdt : Disjoint f.target g.target := by rwa [hfi,hgi]
  let r := f.disjointUnion g hds hdt
  have hrs : r.source = A ∪ T := congrArg₂ (· ∪ ·) hfa hgt
  have hrt : r.target = p '' A ∪ q '' T := congrArg₂ (· ∪ ·) hfi hgi
  have hrp : EqOn r p A := by
    intro x hx
    change f.source.piecewise f g x = f x
    exact ite_eq_left (hfa.symm ▸ hx)
  have hrq : EqOn r q T := by
    intro x hx
    change f.source.piecewise f g x = g x
    exact ite_eq_right (fun h => disjoint_left.mp hds h (hgt.symm ▸ hx))
  have hip : EqOn r.symm p.symm (p '' A) := by
    rintro _ ⟨x,hx,rfl⟩
    rw [p.left_inv (hp.1 hx), ← hrp hx]
    exact r.left_inv (hrs.symm ▸ Or.inl hx)
  have hiq : EqOn r.symm q.symm (q '' T) := by
    rintro _ ⟨x,hx,rfl⟩
    rw [q.left_inv (hq.1 hx), ← hrq hx]
    exact r.left_inv (hrs.symm ▸ Or.inr hx)
  refine ⟨r,hrs,⟨subset_rfl,?_,?_⟩,hrp,hrq⟩
  · rw [hrs]
    exact (hp.2.1.congr (fun _ h => hrp h)).union_of_isOpen
      (hq.2.1.congr (fun _ h => hrq h)) ha ht
  · rw [r.image_source_eq_target,hrt]
    exact (hp.2.2.congr (fun _ h => hip h)).union_of_isOpen
      (hq.2.2.congr (fun _ h => hiq h))
      (p.isOpen_image_of_subset_source ha hp.1) (q.isOpen_image_of_subset_source ht hq.1)

end RegularPatch

end NonlinearBKNMorphism.Graphs.Hamiltonian
