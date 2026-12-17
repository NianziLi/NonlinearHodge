import ComplexFiberBundle.Geometry.WeilCriterion.Representations.WeilTorusCharacters
import ComplexFiberBundle.Geometry.WeilCriterion.Weil

/-! # Character winding detects the free part of the principal characteristic class -/

noncomputable section

open Topology ContinuousMonoidHom

namespace NonlinearHodge.PaperGeometry.Weil

variable {T G K L : Type} [Group G] [Group K] [Group L]
  [TopologicalSpace G] [LocallyPathConnectedSpace G]
  [TopologicalSpace K] [TopologicalSpace L] [IsTopologicalGroup L]
  [SimplyConnectedSpace (Multiplicative (T → ℂ) × L)]

private def scaledCoordinate (n : ℕ) (i : T) : Multiplicative (T → ℂ) × L →ₜ* Multiplicative ℂ where
  toFun x := Multiplicative.ofAdd ((n : ℂ) * Multiplicative.toAdd x.1 i)
  map_one' := by
    change (n : ℂ) * 0 = 0
    exact mul_zero _
  map_mul' x y := by
    change (n : ℂ) * (Multiplicative.toAdd x.1 i + Multiplicative.toAdd y.1 i) =
      (n : ℂ) * Multiplicative.toAdd x.1 i + (n : ℂ) * Multiplicative.toAdd y.1 i
    exact mul_add _ _ _
  continuous_toFun := by
    change Continuous (fun x : (T → ℂ) × L => (n : ℂ) * x.1 i)
    exact continuous_const.mul ((continuous_apply i).comp continuous_fst)

/-- The coordinate characters of a finite torus quotient detect torsion in
the fundamental group, using the product universal cover. -/
theorem isOfFinOrder_iff_torusCharacterWinding_zero
    (q : ((T → ℂˣ) × K) →* G) (quotient : IsQuotientMap q) [Finite q.ker]
    (r : L →* K)
    (p : Multiplicative (T → ℂ) × L →* G)
    (cover : IsCoveringMap p) (onto : Function.Surjective p)
    (coverFormula : ∀ x, p x =
      q ((centralExponential (H := K) (Multiplicative.toAdd x.1)).1, r x.2))
    [Finite (p.comp (MonoidHom.inr (Multiplicative (T → ℂ)) L)).ker]
    (c : FundamentalGroup G (1 : G)) :
    IsOfFinOrder c ↔ ∀ i, characterWindingHom p cover onto
      (continuousTorusQuotientCharacter q quotient i) (Additive.ofMul c) = 0 := by
  constructor
  · intro hc i
    exact integer_character_zero_of_torsion _ _ hc
  · intro windings
    let ec := fundamentalGroupEquivCoverKernel p cover onto
    let x := ec c
    have coord (i : T) : Multiplicative.toAdd x.val.1 i = 0 := by
      let χ := continuousTorusQuotientCharacter q quotient i
      let ψ := scaledCoordinate (L := L) (Nat.card q.ker) i
      have lift (y : Multiplicative (T → ℂ) × L) : complexExponentialCover (ψ y) = χ (p y) := by
        rw [coverFormula]
        apply Units.ext
        change Complex.exp ((Nat.card q.ker : ℂ) * Multiplicative.toAdd y.1 i) =
          (torusQuotientCharacter q quotient.surjective i
            (q ((centralExponential (H := K) (Multiplicative.toAdd y.1)).1, r y.2)) : ℂ)
        rw [torusQuotientCharacter_apply]
        simp [centralExponential, Complex.exp_nat_mul]
      letI : SimplyConnectedSpace (Multiplicative ℂ) := (inferInstance : SimplyConnectedSpace ℂ)
      let actual := liftCoveringHom p cover complexExponentialCover complexExponentialCover_covering χ
      have equalLift : (actual.val : (Multiplicative (T → ℂ) × L) → Multiplicative ℂ) = ψ :=
        complexExponentialCover_covering.eq_of_comp_eq actual.val.continuous ψ.continuous
          (funext fun y => (actual.property y).trans (lift y).symm) 1 (by simp)
      have h := windings i
      change complexUnitsWindingEquiv (Additive.ofMul (characterOnFundamentalGroup p cover onto χ c)) = 0 at h
      have hχ : characterOnFundamentalGroup p cover onto χ c = 1 :=
        complexUnitsWindingEquiv.injective (h.trans complexUnitsWindingEquiv.map_zero.symm)
      let ex := fundamentalGroupEquivCoverKernel complexExponentialCover
        complexExponentialCover_covering complexExponentialCover_surjective
      have hek := congrArg (fun y => (ex y).val) hχ
      have hy : (ex (characterOnFundamentalGroup p cover onto χ c)).val = actual.val x.val := by
        change (ex (ex.symm (coveringKernelHom p complexExponentialCover χ
          actual.val actual.property x))).val = _
        rw [ex.apply_symm_apply]
        rfl
      change (ex (characterOnFundamentalGroup p cover onto χ c)).val = (ex 1).val at hek
      rw [hy] at hek
      change (actual.val : (Multiplicative (T → ℂ) × L) → Multiplicative ℂ) x.val = _ at hek
      rw [equalLift] at hek
      have zero : (Nat.card q.ker : ℂ) * Multiplicative.toAdd x.val.1 i = 0 := by
        rw [map_one ex] at hek
        exact congrArg Multiplicative.toAdd hek
      exact (mul_eq_zero.mp zero).resolve_left (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
    have first : x.val.1 = 1 := funext coord
    let y : (p.comp (MonoidHom.inr (Multiplicative (T → ℂ)) L)).ker :=
      ⟨x.val.2, by
        change p (1, x.val.2) = 1
        rw [← first]
        exact x.property⟩
    obtain ⟨n, hn, h⟩ := (isOfFinOrder_of_finite y).exists_pow_eq_one
    refine isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, ec.injective ?_⟩
    rw [map_pow, map_one]
    apply Subtype.ext
    apply Prod.ext
    · change x.val.1 ^ n = 1
      rw [first, one_pow]
    · exact congrArg Subtype.val h

end NonlinearHodge.PaperGeometry.Weil
