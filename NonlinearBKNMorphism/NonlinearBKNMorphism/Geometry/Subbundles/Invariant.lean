module
public import NonlinearBKNMorphism.Geometry.Subbundles.Blocks
public import Mathlib.Analysis.Calculus.FDeriv.Const

/-!
# The off-diagonal conditions and invariant subbundles

In an adapted smooth frame, sections of F have their last block zero.
We test the full covariant derivatives on sections locally valued in F.
-/

@[expose] public noncomputable section
namespace NonlinearBKNMorphism.Subbundles

open Matrix Complex Filter
open scoped Matrix Topology

variable {U V : Type*} [Fintype U] [Fintype V]

/-- Elements of the first summand in the chosen unitary frame. -/
def inFirst (v : (U ⊕ V) → ℂ) : Prop := ∀ j, v (.inr j) = 0

theorem preserves_iff (M : Matrix (U ⊕ V) (U ⊕ V) ℂ) :
    (∀ v, inFirst v → inFirst (M *ᵥ v)) ↔ M.toBlocks₂₁ = 0 := by
  classical
  constructor
  · intro h
    ext i j
    have e := h (Pi.single (.inl j) 1) (by intro k; simp) i
    rw [Matrix.mulVec_single_one] at e
    exact e
  · intro h v hv i
    change ∑ k, M (.inr i) k * v k = 0
    rw [Fintype.sum_sum_type]
    have z : ∀ j, M (.inr i) (.inl j) = 0 := fun j => congrFun (congrFun h i) j
    simp only [z, hv _, zero_mul, mul_zero, Finset.sum_const_zero, add_zero]

/-- The signs -i and i give the two Wirtinger derivatives of sections. -/
def covariant (s : ℂ) (M : Matrix (U ⊕ V) (U ⊕ V) ℂ)
    (v : ℂ → (U ⊕ V) → ℂ) (i : U ⊕ V) : ℂ :=
  let d := fderiv ℝ (fun z => v z i) 0
  (d 1 + s * d I) / 2 + (M *ᵥ v 0) i

def preservesSections (s : ℂ) (M : Matrix (U ⊕ V) (U ⊕ V) ℂ) : Prop :=
  ∀ v : ℂ → (U ⊕ V) → ℂ, DifferentiableAt ℝ v 0 →
    (∀ᶠ z in 𝓝 0, inFirst (v z)) → inFirst (covariant s M v)

theorem preservesSections_iff (s : ℂ) (M : Matrix (U ⊕ V) (U ⊕ V) ℂ) :
    preservesSections s M ↔ M.toBlocks₂₁ = 0 := by
  rw [← preserves_iff]
  constructor
  · intro h v hv i
    have a := h (fun _ => v) (differentiableAt_const _) (Eventually.of_forall fun _ => hv) i
    simpa [covariant] using a
  · intro h v _ hv i
    have e : (fun z => v z (.inr i)) =ᶠ[𝓝 0] fun _ => 0 := hv.mono fun _ hz => hz i
    have d := e.fderiv_eq (𝕜 := ℝ)
    simp only [covariant, d, fderiv_const_apply, zero_apply,
      h _ hv.self_of_nhds i, mul_zero, add_zero, zero_div]

theorem higgs_sections (c : Slice U V) :
    c.Higgs ↔ preservesSections I (-(c.A 0)ᴴ) ∧
      (∀ v, inFirst v → inFirst (c.θ 0 *ᵥ v)) := by
  rw [preservesSections_iff, preserves_iff]
  rfl

theorem flat_sections (c : Slice U V) :
    c.Flat ↔ preservesSections (-I) (c.A 0 + c.θ 0) ∧
      preservesSections I (-(c.A 0)ᴴ + (c.θ 0)ᴴ) := by
  rw [preservesSections_iff, preservesSections_iff]
  rfl

end NonlinearBKNMorphism.Subbundles
