import NonlinearBKNMorphism.Examples.Sections.TorusCharts
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Geometry.Manifold.Complex
import Mathlib.GroupTheory.OrderOfElement

/-!
# Translation monodromy (Examples 4.20 and 4.21)

For the affine fiber we work inside the algebraic subgroup of translations
of the affine line, with parameter b. The faithful homogeneous-coordinate
representation is (x,y) ↦ (x+by,y). For the elliptic fiber the obstruction
to linearity comes from compactness, not from the same representation.
-/
noncomputable section

namespace NonlinearBKNMorphism.Examples.Translations
open scoped Manifold ContDiff Polynomial
open Polynomial

variable {Y : Type*} [AddCommGroup Y]

/-- The representation in translation parameters. -/
def period (a : Y) : (ℤ × ℤ) →+ Y where
  toFun n := n.1 • a
  map_zero' := zero_zsmul _
  map_add' n m := add_zsmul a n.1 m.1

@[simp] theorem period_first (a : Y) : period a (1, 0) = a := one_zsmul _
@[simp] theorem period_second (a : Y) : period a (0, 1) = 0 := zero_zsmul _

theorem range_infinite {a : Y} (ha : ¬ IsOfFinAddOrder a) :
    (Set.range (period a)).Infinite := by
  have hi : Function.Injective (fun n : ℤ => n • a) :=
    injective_zsmul_iff_not_isOfFinAddOrder.mpr ha
  exact (Set.infinite_range_of_injective hi).mono (by
    rintro _ ⟨n, rfl⟩
    exact ⟨(n, 0), rfl⟩)

/-- This is the finiteness argument on an irreducible algebraic curve.
A closed subgroup containing the image cannot be a proper subgroup
when proper closed subgroups are finite. -/
theorem elliptic_closure {a : Y} (ha : ¬ IsOfFinAddOrder a)
    (Z : AddSubgroup Y) (hz : Set.range (period a) ⊆ Z)
    (hcurve : Z ≠ ⊤ → (Z : Set Y).Finite) : Z = ⊤ := by
  by_contra ne
  exact range_infinite ha ((hcurve ne).subset hz)

/-- No faithful holomorphic matrix representation of a connected
compact complex manifold with more than one point is possible. -/
theorem compact_obstruction {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℂ, ℂ) 1 M] [CompactSpace M] [PreconnectedSpace M] [Nontrivial M]
    {n : ℕ} (A : M → Matrix (Fin n) (Fin n) ℂ)
    (hA : ∀ i j, MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (fun z => A z i j)) :
    ¬ Function.Injective A := by
  obtain ⟨a, b, h⟩ := exists_pair_ne M
  exact fun hi => h (hi (Matrix.ext fun i j => (hA i j).apply_eq_of_compactSpace a b))

/-- Infinite translation monodromy and the obstruction to any faithful
holomorphic linear realization of the compact fiber group. -/
theorem elliptic_translation [TopologicalSpace Y] [ChartedSpace ℂ Y]
    [IsManifold 𝓘(ℂ, ℂ) 1 Y] [CompactSpace Y] [PreconnectedSpace Y]
    {a : Y} (ha : ¬ IsOfFinAddOrder a) :
    (Set.range (period a)).Infinite ∧
      ∀ n (A : Y → Matrix (Fin n) (Fin n) ℂ),
        (∀ i j, MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (fun z => A z i j)) →
        ¬ Function.Injective A := by
  have : Nontrivial Y := by
    refine ⟨a, 0, fun e => ha ?_⟩
    rw [e, isOfFinAddOrder_iff_nsmul_eq_zero]
    exact ⟨1, by decide, by simp⟩
  exact ⟨range_infinite ha, fun _ _ => compact_obstruction _⟩

/-- The derivative of every local lift of the translation is the identity. -/
theorem holomorphic_translation (b z : ℂ) : HasDerivAt (fun w => w + b) 1 z :=
  (hasDerivAt_id' _).add_const b

theorem translation_preserves_area (b z v w : ℂ) :
    let J := fderiv ℝ (fun x : ℂ => x + b) z
    Square.area (J v) (J w) = Square.area v w := by
  have h : HasFDerivAt (fun x : ℂ => x + b) (ContinuousLinearMap.id ℝ ℂ) z :=
    (hasFDerivAt_id (𝕜 := ℝ) z).add_const b
  simp only [h.fderiv]
  rfl

/-- Algebraic closure in the affine line of translation parameters. -/
def algebraicClosure (A : Set ℂ) : Set ℂ :=
  {z | ∀ P : ℂ[X], (∀ a ∈ A, P.eval a = 0) → P.eval z = 0}

theorem infinite_closure {A : Set ℂ} (h : A.Infinite) : algebraicClosure A = Set.univ := by
  refine Set.eq_univ_of_forall fun z P hp => ?_
  have hz : P = 0 := P.eq_zero_of_infinite_isRoot
    (h.mono fun a ha => Polynomial.IsRoot.def.mpr (hp a ha))
  simp [hz]

/-- Standard embedding of the translations in GL₂ via homogeneous
coordinates. Its inverse is the map with parameter -b. -/
def shear (b : ℂ) : Module.End ℂ (ℂ × ℂ) where
  toFun v := (v.1 + b * v.2, v.2)
  map_add' x y := by ext <;> simp; ring
  map_smul' a x := by ext <;> simp; ring

theorem shear_faithful : Function.Injective shear := by
  intro b c e
  have hi := congrArg (fun f : Module.End ℂ (ℂ × ℂ) => (f (0,1)).1) e
  simpa [shear] using hi

theorem shear_add (a b : ℂ) : shear (a+b) = shear a * shear b := by
  ext <;> simp [shear]; ring

theorem shear_zero : shear 0 = 1 := by ext <;> simp [shear]

theorem shear_unipotent (b : ℂ) : (shear b - 1)^2 = 0 := by
  rw [sq]
  ext <;> simp [shear]

/-- All proper closed subsets of the translation parameter line are
finite. Consequently the full algebraic group is connected. -/
theorem connected_translation_group (A B : Set ℂ)
    (hA : algebraicClosure A = A) (hB : algebraicClosure B = B)
    (cover : A ∪ B = Set.univ) : A = Set.univ ∨ B = Set.univ := by
  by_cases ha : A.Infinite
  · exact Or.inl (hA.symm.trans (infinite_closure ha))
  by_cases hb : B.Infinite
  · exact Or.inr (hB.symm.trans (infinite_closure hb))
  have h := (Set.not_infinite.mp ha).union (Set.not_infinite.mp hb)
  rw [cover] at h
  exact (Set.infinite_univ h).elim

/-- Example 4.21. The whole closure is already a nontrivial connected
normal unipotent subgroup of itself. -/
theorem affine_line_translation {b : ℂ} (hb : b ≠ 0) :
    algebraicClosure (Set.range (period b)) = Set.univ ∧
    shear b ≠ 1 ∧
    (∀ z ∈ algebraicClosure (Set.range (period b)), (shear z - 1)^2 = 0) ∧
    (∀ A B : Set ℂ, algebraicClosure A = A → algebraicClosure B = B →
      A ∪ B = algebraicClosure (Set.range (period b)) →
      A = Set.univ ∨ B = Set.univ) := by
  have hi : ¬ IsOfFinAddOrder b :=
    injective_zsmul_iff_not_isOfFinAddOrder.mp (smul_left_injective ℤ hb)
  have h := infinite_closure (range_infinite hi)
  refine ⟨h, fun e => hb (shear_faithful (e.trans shear_zero.symm)), fun z _ =>
    shear_unipotent z, ?_⟩
  rw [h]
  exact connected_translation_group

end NonlinearBKNMorphism.Examples.Translations
