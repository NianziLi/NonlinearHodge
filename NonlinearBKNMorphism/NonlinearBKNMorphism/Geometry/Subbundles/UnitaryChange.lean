import NonlinearBKNMorphism.Geometry.Subbundles.UnitaryBlocks

/-!
# Change of adapted unitary gauge

A block-diagonal gauge contributes only diagonal blocks to the connection's
inhomogeneous term. No regularity of the choice of gauge at each point is
needed for comparing the two squared norms and the trace of the Higgs field.
-/

noncomputable section
namespace NonlinearBKNMorphism.Subbundles.Adapted

open Complex Matrix
open scoped Matrix

variable {U V : Type*} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]

def blocks (g : Matrix U U ℂ) (h : Matrix V V ℂ) : Mat U V := fromBlocks g 0 0 h

theorem hs_unitary (g : Matrix U U ℂ) (h : Matrix V V ℂ)
    (hg : g * gᴴ = 1) (hh : h * hᴴ = 1) (b : Matrix U V ℂ) :
    hs (gᴴ * b * h) = hs b := by
  rw [hs, hs, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
    Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc g, ← Matrix.mul_assoc g, hg,
    Matrix.one_mul, trace_mul_comm hᴴ, Matrix.mul_assoc, Matrix.mul_assoc, hh, Matrix.mul_one]

/-- Pointwise gauge laws for the connection and tensor in an adapted
unitary frame. The diagonal terms may be the two blocks of g⁻¹ ∂g. -/
def Change (a t a' t' : Mat U V) : Prop :=
  ∃ (g : Matrix U U ℂ) (h : Matrix V V ℂ) (r : Matrix U U ℂ) (s : Matrix V V ℂ),
    g * gᴴ = 1 ∧ h * hᴴ = 1 ∧
    a' = (blocks g h)ᴴ * a * blocks g h + blocks r s ∧
    t' = (blocks g h)ᴴ * t * blocks g h

theorem Change.invariants {a t a' t' : Mat U V} (c : Change a t a' t') :
    (pair a' t').firstDefect = (pair a t).firstDefect ∧
    (pair a' t').secondDefect = (pair a t).secondDefect ∧
    t'.toBlocks₁₁.trace = t.toBlocks₁₁.trace := by
  rcases c with ⟨g,h,r,s,hg,hh,rfl,rfl⟩
  have ha : (blocks g h)ᴴ * a * blocks g h + blocks r s =
      fromBlocks (gᴴ * a.toBlocks₁₁ * g + r) (gᴴ * a.toBlocks₁₂ * h)
        (hᴴ * a.toBlocks₂₁ * g) (hᴴ * a.toBlocks₂₂ * h + s) := by
    conv_lhs => rw [← fromBlocks_toBlocks a]
    simp [blocks, fromBlocks_conjTranspose, fromBlocks_multiply, fromBlocks_add]
  have ht : (blocks g h)ᴴ * t * blocks g h =
      fromBlocks (gᴴ * t.toBlocks₁₁ * g) (gᴴ * t.toBlocks₁₂ * h)
        (hᴴ * t.toBlocks₂₁ * g) (hᴴ * t.toBlocks₂₂ * h) := by
    conv_lhs => rw [← fromBlocks_toBlocks t]
    simp [blocks, fromBlocks_conjTranspose, fromBlocks_multiply]
  rw [ha,ht]
  simp only [pair, Slice.firstDefect, Slice.secondDefect, toBlocks_fromBlocks₁₂,
    toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₁₁, hs_unitary _ _ hg hh, hs_unitary _ _ hh hg]
  rw [Matrix.mul_assoc, trace_mul_comm gᴴ, Matrix.mul_assoc, hg, Matrix.mul_one]
  exact ⟨trivial,trivial,rfl⟩

theorem Change.higgs {a t a' t' : Mat U V} (c : Change a t a' t') :
    (pair a' t').Higgs ↔ (pair a t).Higgs := by
  rw [← Slice.second_zero_iff, ← Slice.second_zero_iff, c.invariants.2.1]

end NonlinearBKNMorphism.Subbundles.Adapted
