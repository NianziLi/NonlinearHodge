import NonlinearBKNMorphism.Analysis.ComplexAnalysis.BarAtlas
import NonlinearBKNMorphism.Analysis.ComplexAnalysis.BarChange
import NonlinearBKNMorphism.Analysis.ComplexAnalysis.ParametricBar

/-!
# Local matrix Koszul–Malgrange theorem

The linear equation in one direction follows from the parametric
disk construction. Applying it successively to a complex basis gives
normalized invertible frames on open neighborhoods. Conversely, such
frames force the pointwise integrability identities. Their changes of
coordinates are holomorphic and satisfy the cocycle equations.
-/

noncomputable section
namespace NonlinearBKNMorphism.Dolbeault

open Filter Set
open scoped Matrix.Norms.Elementwise ContDiff ComplexConjugate Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} {x : E}

variable [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
    {A : E → E → Square n} {S : Set E}

theorem parametric_solution (E B : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
    [IsScalarTower ℝ ℂ B] [CompleteSpace B] : OneVariableSolution E B := by
  intro x a v l hl T ht hs ha b V hV
  exact exists_parametric_bar v l hl T ht hs ha b hV

variable [FiniteDimensional ℂ E]

theorem matrix_solution (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℂ E] (n : ℕ) :
    OneVariableSolution E (Square n) := by
  let : FiniteDimensional ℝ E := Module.Finite.trans (R := ℝ) ℂ E
  intro y a v l hl T ht hs ha b V hV
  exact parametric_solution E (Square n) (x := y) (a := a) v l hl T ht hs ha b hV

/-- A normalized local frame exists exactly when the coefficient field
is smooth, antilinear and flat on a neighborhood. -/
theorem koszul_malgrange_iff :
    (∀ᶠ y in 𝓝 x, FlatAt A y) ↔
      ∃ (U : E → Square n) (V : Set E), U x = 1 ∧ x ∈ V ∧ FrameOn A U V :=
  OneVariableSolution.frame_iff (matrix_solution E n)

theorem koszul_malgrange (h : ∀ᶠ y in 𝓝 x, FlatAt A y) :
    ∃ (U : E → Square n) (V : Set E), U x = 1 ∧ IsOpen V ∧ x ∈ V ∧
      ContDiffOn ℝ ∞ U V ∧ (∀ y ∈ V, IsUnit (U y)) ∧
      ∀ y ∈ V, ∀ v : E, barD U y v = A y v * U y :=
  OneVariableSolution.open_solution (matrix_solution E n) h

/-- The open-set version with all coefficient hypotheses spelled out. -/
theorem koszul_malgrange_on (ho : IsOpen S) (hx : x ∈ S)
    (hs : ∀ v, ContDiffOn ℝ ∞ (fun y => A y v) S)
    (ha : ∀ y ∈ S, ∀ u v, A y (u + v) = A y u + A y v)
    (hm : ∀ y ∈ S, ∀ (c : ℂ) v, A y (c • v) = conj c • A y v)
    (hd : ∀ y ∈ S, ∀ u v,
      barD (fun z => A z v) y u - barD (fun z => A z u) y v =
        A y u * A y v - A y v * A y u) :
    ∃ (U : E → Square n) (V : Set E), U x = 1 ∧ IsOpen V ∧ x ∈ V ∧ V ⊆ S ∧
      ContDiffOn ℝ ∞ U V ∧ (∀ y ∈ V, IsUnit (U y)) ∧
      ∀ y ∈ V, ∀ v : E, barD U y v = A y v * U y := by
  have h (y : E) (hy : y ∈ S) : FlatAt A y :=
    ⟨fun v => (hs v).contDiffAt (ho.mem_nhds hy),ha y hy,hm y hy,hd y hy⟩
  obtain ⟨V,U,hV,hx',he,hu⟩ := OneVariableSolution.frame_near (matrix_solution E n) ho h hx
  exact ⟨U,V,he,hu.isOpen,hx',hV,hu.smooth,hu.unit,hu.equation⟩

theorem koszul_malgrange_atlas
    (ho : IsOpen S) (ha : ∀ y ∈ S, FlatAt A y) :
    ∃ (V : S → Set E) (U : S → E → Square n),
      (∀ p : S, V p ⊆ S ∧ p.val ∈ V p ∧ U p p.val = 1 ∧ FrameOn A (U p) (V p)) ∧
      (∀ p q : S, DifferentiableOn ℂ (frameChange (U p) (U q)) (V p ∩ V q)) ∧
      (∀ p q : S, ∀ y ∈ V p ∩ V q, IsUnit (frameChange (U p) (U q) y)) ∧
      (∀ p : S, ∀ y ∈ V p, frameChange (U p) (U p) y = 1) ∧
      (∀ p q r : S, ∀ y ∈ V p ∩ V q ∩ V r,
        frameChange (U p) (U q) y * frameChange (U q) (U r) y = frameChange (U p) (U r) y) :=
  OneVariableSolution.frame_atlas (matrix_solution E n) ho ha

end NonlinearBKNMorphism.Dolbeault
