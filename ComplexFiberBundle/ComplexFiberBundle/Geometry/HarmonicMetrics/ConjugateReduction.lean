import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.GroupTheory.GroupAction.Quotient

/-! # Transport of a harmonic reduction under conjugation of compact forms -/

noncomputable section
open Topology

namespace NonlinearHodge.PaperGeometry.HarmonicReduction

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (K K' : Subgroup G) (u : G)
  (conjugate : ∀ k : G, k ∈ K ↔ u * k * u⁻¹ ∈ K')

/-- Conjugate compact forms have equivariantly homeomorphic homogeneous
spaces. On representatives this is right multiplication by `u⁻¹`.
Conjugacy of the compact forms and the symmetric-space isometry are
separate geometric facts. -/
def conjugateCosets : (G ⧸ K) ≃ₜ (G ⧸ K') := by
  let f : G ⧸ K → G ⧸ K' := Quotient.map' (fun a : G => a * u⁻¹) (by
    intro a b eq
    have h := (conjugate (a⁻¹ * b)).mp (QuotientGroup.leftRel_apply.mp eq)
    exact QuotientGroup.leftRel_apply.mpr (by simpa [mul_inv_rev,mul_assoc] using h))
  let g : G ⧸ K' → G ⧸ K := Quotient.map' (fun a : G => a * u) (by
    intro a b eq
    apply QuotientGroup.leftRel_apply.mpr
    have h := (conjugate (u⁻¹ * (a⁻¹ * b) * u)).mpr (by
      simpa [mul_assoc] using (QuotientGroup.leftRel_apply.mp eq))
    simpa [mul_inv_rev,mul_assoc] using h)
  refine ⟨⟨f,g,?_,?_⟩,?_,?_⟩
  · intro a
    induction a using Quotient.inductionOn with
    | _ a =>
      change QuotientGroup.mk (a * u⁻¹ * u) = (QuotientGroup.mk a : G ⧸ K)
      simp [mul_assoc]
  · intro a
    induction a using Quotient.inductionOn with
    | _ a =>
      change QuotientGroup.mk (a * u * u⁻¹) = (QuotientGroup.mk a : G ⧸ K')
      simp [mul_assoc]
  · exact (QuotientGroup.isQuotientMap_mk K).continuous_iff.mpr
      (QuotientGroup.continuous_mk.comp (continuous_id.mul continuous_const))
  · exact (QuotientGroup.isQuotientMap_mk K').continuous_iff.mpr
      (QuotientGroup.continuous_mk.comp (continuous_id.mul continuous_const))

@[simp] theorem conjugateCosets_mk (a : G) :
    conjugateCosets K K' u conjugate (QuotientGroup.mk a) = QuotientGroup.mk (a * u⁻¹) := rfl

theorem conjugateCosets_equivariant (a : G) (x : G ⧸ K) :
    conjugateCosets K K' u conjugate (a • x) = a • conjugateCosets K K' u conjugate x := by
  induction x using Quotient.inductionOn with
  | _ x =>
    change QuotientGroup.mk (a * x * u⁻¹) = (QuotientGroup.mk (a * (x * u⁻¹)) : G ⧸ K')
    rw [mul_assoc]

variable {Γ E : Type*} [Group Γ] [MulAction Γ E]

/-- The conjugated reduction has the same monodromy equivariance. -/
theorem conjugateReduction_equivariant (ρ : Γ →* G) (h : E → G ⧸ K)
    (equiv : ∀ (γ : Γ) x, h (γ • x) = ρ γ • h x) (γ : Γ) (x : E) :
    conjugateCosets K K' u conjugate (h (γ • x)) =
      ρ γ • conjugateCosets K K' u conjugate (h x) := by
  rw [equiv,conjugateCosets_equivariant]

/-- A principal frame for the reduction becomes the corresponding frame
for the conjugated compact form by the same constant right translation. -/
theorem conjugateReduction_frame {h : E → G ⧸ K} {x : E} {a : G}
    (frame : QuotientGroup.mk a = h x) :
    QuotientGroup.mk (a * u⁻¹) = conjugateCosets K K' u conjugate (h x) := by
  rw [← frame,conjugateCosets_mk]

end NonlinearHodge.PaperGeometry.HarmonicReduction
