import Mathlib.GroupTheory.OrderOfElement

/-!
# The surface word in the proof of Lemma 3.23

Write G̃ for the universal cover of a connected reductive group, D for the
deck subgroup, and p for the projection to the central factor. For the
application one must supply the presentation of c(P) as the surface word
(Ramanathan, Proposition 6.1) and finiteness of ker(p|D) ≅ π₁(G′).
The following argument uses arbitrary groups realizing those hypotheses.
-/

namespace NonlinearHodge.PaperGeometry.Weil

variable {G A : Type*} [Group G] [CommGroup A]

/-- Ordered product of the commutators of the lifted pairs of surface generators. -/
def liftedSurfaceWord : List (G × G) → G
  | [] => 1
  | (a, b) :: handles => (a * b * a⁻¹ * b⁻¹) * liftedSurfaceWord handles

theorem map_commutator (p : G →* A) (a b : G) : p (a * b * a⁻¹ * b⁻¹) = 1 := by
  simp only [map_mul, map_inv]
  calc
    p a * p b * (p a)⁻¹ * (p b)⁻¹ =
        p b * (p a * (p a)⁻¹) * (p b)⁻¹ := by ac_rfl
    _ = 1 := by simp

theorem map_liftedSurfaceWord (p : G →* A) (handles : List (G × G)) :
    p (liftedSurfaceWord handles) = 1 := by
  induction handles with
  | nil => exact map_one p
  | cons handle rest ih =>
    rcases handle with ⟨a, b⟩
    rw [liftedSurfaceWord, map_mul, map_commutator, ih, one_mul]

/-- Group-theoretic part of Lemma 3.23. It suffices for the part of the
deck group lying in the kernel of the central projection to be finite.
The conclusion is finite order inside the deck group itself. -/
theorem surface_characteristic_is_torsion (deck : Subgroup G) (p : G →* A)
    [Finite (p.comp deck.subtype).ker] (c : deck) (handles : List (G × G))
    (ramanathan : (c : G) = liftedSurfaceWord handles) : IsOfFinOrder c := by
  have hc : c ∈ (p.comp deck.subtype).ker := by
    change p (c : G) = 1
    rw [ramanathan, map_liftedSurfaceWord]
  let k : (p.comp deck.subtype).ker := ⟨c, hc⟩
  obtain ⟨n, hn, hkn⟩ := (isOfFinOrder_of_finite k).exists_pow_eq_one
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, ?_⟩
  exact congrArg (fun x : (p.comp deck.subtype).ker => (x : deck)) hkn

/-- Character degrees in Corollary 3.24. Here the source is π₁(G) in
additive notation and the target is the actual additive group of integers. -/
theorem integer_character_zero_of_torsion {P : Type*} [AddGroup P]
    (χ : P →+ ℤ) (x : P) (h : IsOfFinAddOrder x) : χ x = 0 := by
  obtain ⟨n, hn, hnx⟩ := h.exists_nsmul_eq_zero
  have killed : n • χ x = 0 := by
    rw [← map_nsmul, hnx, map_zero]
  have prod_zero : (n : ℤ) * χ x = 0 := by simpa [nsmul_eq_mul] using killed
  exact (mul_eq_zero.mp prod_zero).resolve_left (by omega)

end NonlinearHodge.PaperGeometry.Weil