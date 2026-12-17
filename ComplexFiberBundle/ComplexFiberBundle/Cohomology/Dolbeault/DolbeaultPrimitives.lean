import ComplexFiberBundle.Cohomology.Dolbeault.AnalyticResolution

/-! # From scalar to finite-rank local Dolbeault primitives

A finite holomorphic frame reduces the local primitive condition to scalar
Dolbeault exactness. The common neighborhood and the reconstruction of the
primitive are verified here.
-/

noncomputable section

open TopologicalSpace

namespace NonlinearHodge.PaperGeometry.DolbeaultPrimitives

open CoverDolbeault

universe u

variable {X : Type u} [TopologicalSpace X]
  {F₀ F₁ F₂ S₀ S₁ S₂ : X → Type u}
  [∀ x, AddCommGroup (F₀ x)] [∀ x, Module ℂ (F₀ x)]
  [∀ x, AddCommGroup (F₁ x)] [∀ x, Module ℂ (F₁ x)]
  [∀ x, AddCommGroup (F₂ x)] [∀ x, Module ℂ (F₂ x)]
  [∀ x, AddCommGroup (S₀ x)] [∀ x, Module ℂ (S₀ x)]
  [∀ x, AddCommGroup (S₁ x)] [∀ x, Module ℂ (S₁ x)]
  [∀ x, AddCommGroup (S₂ x)] [∀ x, Module ℂ (S₂ x)]
  {P : Forms F₀} {Q : Forms F₁} {T : Forms F₂}
  {A : Forms S₀} {B : Forms S₁} {C : Forms S₂}

def HasLocalPrimitives (D : DolbeaultData P Q T) : Prop :=
  ∀ (O : Opens X) (r : Section Q O), D.d1 O r = 0 → ∀ x : O,
    ∃ (J : Opens X) (_ : x.val ∈ J) (j : J ≤ O) (a : Section P J),
      D.d0 J a = restrict Q j r

variable (D : DolbeaultData P Q T) (scalar : DolbeaultData A B C)
variable {I : Type*} [Fintype I]

/-- Pieces of a finite local basis needed to transfer exactness. All
coordinates are linear on sections; extraction preserves closedness and
reconstruction commutes with the zero-degree differential. -/
structure FrameCalculus (I : Type*) [Fintype I] where
  coordinate : ∀ (_ : I) (O : Opens X), Section Q O →ₗ[ℂ] Section B O
  assemble0 : ∀ (O : Opens X) (_ : I), Section A O →ₗ[ℂ] Section P O
  assemble1 : ∀ (O : Opens X) (_ : I), Section B O →ₗ[ℂ] Section Q O
  closed_coordinate : ∀ j O (r : Section Q O), D.d1 O r = 0 →
    scalar.d1 O (coordinate j O r) = 0
  derivative : ∀ O j (r : Section A O),
    D.d0 O (assemble0 O j r) = assemble1 O j (scalar.d0 O r)
  restrict_coordinate : ∀ j {O J : Opens X} (l : J ≤ O) (r : Section Q O),
    restrict B l (coordinate j O r) = coordinate j J (restrict Q l r)
  reconstruct : ∀ O (r : Section Q O), ∑ j, assemble1 O j (coordinate j O r) = r

/-- Given scalar local primitives in a finite holomorphic frame, take a
finite intersection of their domains and glue the components together. -/
theorem localPrimitives_of_scalar (W : FrameCalculus D scalar I)
    (localScalar : HasLocalPrimitives scalar) : HasLocalPrimitives D := by
  classical
  intro O r hr x
  have loc (i : I) := localScalar O (W.coordinate i O r) (W.closed_coordinate i O r hr) x
  choose U memU leU a ha using loc
  let J := O ⊓ Finset.univ.inf U
  have hj : J ≤ O := inf_le_left
  have jU (i : I) : J ≤ U i := inf_le_right.trans (Finset.inf_le (Finset.mem_univ i))
  have hx : x.val ∈ J := by
    have hfin (s : Finset I) : x.val ∈ s.inf U := by
      induction s using Finset.induction_on with
      | empty => simp
      | insert i s _ ih =>
        rw [Finset.inf_insert]
        exact ⟨memU i, ih⟩
    exact ⟨x.property, hfin Finset.univ⟩
  refine ⟨J, hx, hj, ∑ i, W.assemble0 J i (restrict A (jU i) (a i)), ?_⟩
  rw [map_sum, ← W.reconstruct J (restrict Q hj r)]
  apply Finset.sum_congr rfl
  intro i _
  rw [W.derivative, ← scalar.restrict_d0, ha i]
  change W.assemble1 J i (restrict B hj (W.coordinate i O r)) = _
  rw [W.restrict_coordinate]

end NonlinearHodge.PaperGeometry.DolbeaultPrimitives
