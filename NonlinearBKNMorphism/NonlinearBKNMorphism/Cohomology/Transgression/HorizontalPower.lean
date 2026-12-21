import NonlinearBKNMorphism.Cohomology.Transgression.PowerProjection

/-!
# Horizontal component of an exterior power

After removing the pullback of the horizontal part, the remaining form
factors through the vertical subspace. Its next power vanishes there
by the dimension bound.
-/

noncomputable section
namespace NonlinearBKNMorphism.Bochner

open Coupling
open Graphs.Hamiltonian (bilinear)

variable {E B : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup B] [NormedSpace ℝ B] {k : ℕ}

private theorem horizontal_pull_apply (α : TwoForm E) (L : B →L[ℝ] E) (u w : B) :
    α.compContinuousLinearMap L ![u, w] = α ![L u, L w] := by
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply]
  congr 1
  funext i
  fin_cases i <;> rfl

variable [FiniteDimensional ℝ E]

/-- Evaluation on two arbitrary vectors and a full list of vertical vectors
only sees the horizontal lifts of the first two vectors. -/
theorem horizontal_power (α : TwoForm E) (D : E →L[ℝ] B) (L : B →L[ℝ] E)
    (hr : ∀ a, D (L a) = a) (horth : ∀ a v, D v = 0 → α ![L a, v] = 0)
    (hd : Module.finrank ℝ (LinearMap.ker D.toLinearMap) = 2*k)
    (v : Fin (2*k) → E) (hv : ∀ i, D (v i) = 0) (a b : E) :
    exteriorPower (k+1) α (Fin.cons a (Fin.cons b v)) =
      ((k : ℝ) + 1) * α ![L (D a), L (D b)] * exteriorPower k α v := by
  let R := ContinuousLinearMap.id ℝ E - L.comp D
  let ζ := α.compContinuousLinearMap L
  have hR (x : E) : D (R x) = 0 := by
    change D (x - L (D x)) = 0
    rw [map_sub, hr, sub_self]
  have hsplit (x : E) : R x + L (D x) = x := sub_add_cancel x _
  have hζ (u w : B) : ζ ![u, w] = α ![L u, L w] := horizontal_pull_apply α L u w
  have he (x y : E) : wedgeEval ![R x, R y] (degreeTwo α) =
      (α - ζ.compContinuousLinearMap D) ![x, y] := by
    rw [degreeTwo_apply]
    change α ![R x, R y] = α ![x, y] - ζ.compContinuousLinearMap D ![x, y]
    rw [horizontal_pull_apply, hζ]
    have hx : bilinear α (L (D x)) (R y) = 0 := horth _ _ (hR _)
    have hy : bilinear α (R x) (L (D y)) = 0 := by
      change α ![R x, L (D y)] = 0
      rw [swap_two, horth _ _ (hR _), neg_zero]
    change bilinear α (R x) (R y) = bilinear α x y - bilinear α (L (D x)) (L (D y))
    apply eq_sub_iff_add_eq.mpr
    calc
      _ = bilinear α (R x + L (D x)) (R y + L (D y)) := by
        simp only [map_add, LinearMap.add_apply, hx, hy, zero_add, add_zero]
      _ = _ := by rw [hsplit, hsplit]
  have hz (w : Fin (2*(k+1)) → E) :
      exteriorPower (k+1) (α - ζ.compContinuousLinearMap D) w = 0 := by
    rw [exteriorPower_eq _ R _ he (degreeTwo_pairs α),
      ContinuousAlternatingMap.compContinuousLinearMap_apply]
    let K := LinearMap.ker D.toLinearMap
    let u : Fin (2*(k+1)) → K := fun i => ⟨R (w i), hR _⟩
    let G := (exteriorPower (k+1) α).toAlternatingMap.compLinearMap K.subtype
    have hG : G = 0 := by
      apply (Module.finBasis ℝ K).ext_alternating
      intro f hf
      have hc := Fintype.card_le_of_injective f hf
      rw [Fintype.card_fin, Fintype.card_fin, show Module.finrank ℝ K = 2*k from hd] at hc
      omega
    exact DFunLike.congr_fun hG u
  have h := (lifted_power_sub α ζ D v hv a b).symm.trans (hz _)
  rw [hζ] at h
  exact sub_eq_zero.mp h

end NonlinearBKNMorphism.Bochner
