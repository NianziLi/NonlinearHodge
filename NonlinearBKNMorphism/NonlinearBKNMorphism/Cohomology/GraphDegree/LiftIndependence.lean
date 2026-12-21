import NonlinearBKNMorphism.Cohomology.GraphDegree.TransgressedDegree
import Mathlib.Tactic.FinCases

/-!
# Independence of horizontal lifts in Definition 5.30

Changing a lift by any combination of the vertical frame leaves the
transgressed two-form unchanged. This proof does not require smoothness
or special choices of connection.
-/

noncomputable section

namespace NonlinearBKNMorphism.GraphDegree

open Function

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {k : ℕ}

section Algebra

variable (α : E [⋀^Fin 2 ⊕ Fin (2*k)]→ₗ[ℝ] ℝ) (v : Fin (2*k) → E)

private theorem replace_argument (h : Fin 2 → E) (i : Fin 2) (z : E)
    (hz : z - h i ∈ Submodule.span ℝ (Set.range v)) :
    α (Sum.elim (update h i z) v) = α (Sum.elim h v) := by
  let t := Sum.elim h v
  let l := α.toMultilinearMap.toLinearMap t (Sum.inl i)
  have hu : Sum.elim (update h i z) v = update t (Sum.inl i) z := by
    funext j
    cases j with
    | inl j =>
      by_cases hj : j = i
      · subst j; simp
      · simp [hj, t]
    | inr j => simp [t]
  have hk : Submodule.span ℝ (Set.range v) ≤ LinearMap.ker l := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact α.map_update_self t (i := Sum.inl i) (j := Sum.inr j) (by simp)
  have hv : l z = l (h i) := by
    rw [← sub_eq_zero, ← map_sub]
    exact hk hz
  change α (update t (Sum.inl i) z) = α (update t (Sum.inl i) (t (Sum.inl i))) at hv
  rw [hu, hv, update_eq_self]

theorem pair_congr (a b a' b' : E)
    (ha : a' - a ∈ Submodule.span ℝ (Set.range v))
    (hb : b' - b ∈ Submodule.span ℝ (Set.range v)) :
    α (Sum.elim ![a',b'] v) = α (Sum.elim ![a,b] v) := by
  have h₀ := replace_argument α v ![a,b] 0 a' ha
  have h₁ := replace_argument α v ![a',b] 1 b' hb
  rw [show update ![a,b] 0 a' = ![a',b] by funext i; fin_cases i <;> simp] at h₀
  rw [show update ![a',b] 1 b' = ![a',b'] by funext i; fin_cases i <;> simp] at h₁
  exact h₁.trans h₀

end Algebra

namespace FiberFrames

variable {S B : Type*} {Y : S → Type*} [∀ s, MeasurableSpace (Y s)]
  [AddCommGroup B] [Module ℝ B] (F : FiberFrames Y B E k)

/-- A second choice of horizontal lifts, with the same vertical frames. -/
def relift (H : (s : S) → Y s → B →ₗ[ℝ] E) : FiberFrames Y B E k :=
  { F with lift := H }

theorem corrected_relift (H : (s : S) → Y s → B →ₗ[ℝ] E)
    (h : ∀ s y a, H s y a - F.lift s y a ∈ Submodule.span ℝ (Set.range (F.frame s y)))
    (Ω : (s : S) → Y s → TwoForm E) (ζ : S → TwoForm B) :
    (F.relift H).corrected Ω ζ = F.corrected Ω ζ := by
  funext s a b
  have e (y : Y s) :
      wedgePow (Ω s y) (k+1) ((F.relift H).arguments s y a b) =
      wedgePow (Ω s y) (k+1) (F.arguments s y a b) :=
    pair_congr ((wedgePow (Ω s y) (k+1)).domDomCongr (join k).symm)
      (F.frame s y) (F.lift s y a) (F.lift s y b) (H s y a) (H s y b)
      (h s y a) (h s y b)
  simp only [corrected, raw, e]
  rfl

end FiberFrames
end NonlinearBKNMorphism.GraphDegree
