import ComplexFiberBundle.Algebra.LieGroups.ComplexUnitsWinding
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # Characters of a finite central quotient of a torus product -/

noncomputable section

open Topology ContinuousMonoidHom

namespace NonlinearHodge.PaperGeometry.Weil

variable {ι G H : Type*} [Group G] [Group H]

private def torusPower (n : ℕ) (i : ι) : ((ι → ℂˣ) × H) →* ℂˣ where
  toFun x := (x.1 i) ^ n
  map_one' := one_pow n
  map_mul' x y := mul_pow (x.1 i) (y.1 i) n

private theorem torusPower_trivial_on_kernel
    (q : ((ι → ℂˣ) × H) →* G) (i : ι) :
    q.ker ≤ (torusPower (H := H) (Nat.card q.ker) i).ker := by
  intro x hx
  let k : q.ker := ⟨x,hx⟩
  have relation : k ^ Nat.card q.ker = 1 := pow_card_eq_one'
  have coord := congrArg (fun h : q.ker => h.val.1 i) relation
  exact coord

/-- A coordinate character on the torus descends after raising it to
the order of the kernel. -/
def torusQuotientCharacter (q : ((ι → ℂˣ) × H) →* G)
    (onto : Function.Surjective q) (i : ι) : G →* ℂˣ :=
  (QuotientGroup.lift q.ker (torusPower (H := H) (Nat.card q.ker) i)
    (torusPower_trivial_on_kernel q i)).comp
      (QuotientGroup.quotientKerEquivOfSurjective q onto).symm.toMonoidHom

@[simp] theorem torusQuotientCharacter_apply (q : ((ι → ℂˣ) × H) →* G)
    (onto : Function.Surjective q) (i : ι) (x : (ι → ℂˣ) × H) :
    torusQuotientCharacter q onto i (q x) = (x.1 i) ^ Nat.card q.ker := by
  let e := QuotientGroup.quotientKerEquivOfSurjective q onto
  have h : e (QuotientGroup.mk x) = q x := rfl
  change (QuotientGroup.lift q.ker (torusPower (H := H) (Nat.card q.ker) i)
    (torusPower_trivial_on_kernel q i)) (e.symm (q x)) = _
  rw [← h, e.symm_apply_apply, QuotientGroup.lift_mk']
  rfl

/-- The descended character is continuous for a quotient group map. -/
theorem continuous_torusQuotientCharacter [TopologicalSpace H] [TopologicalSpace G]
    (q : ((ι → ℂˣ) × H) →* G) (quotient : IsQuotientMap q) (i : ι) :
    Continuous (torusQuotientCharacter q quotient.surjective i) := by
  apply quotient.continuous_iff.mpr
  simp only [Function.comp_def, torusQuotientCharacter_apply]
  exact ((continuous_apply i).comp continuous_fst).pow _

/-- The descended character as a continuous group homomorphism. -/
def continuousTorusQuotientCharacter [TopologicalSpace H] [TopologicalSpace G]
    (q : ((ι → ℂˣ) × H) →* G) (quotient : IsQuotientMap q) (i : ι) : G →ₜ* ℂˣ :=
  { torusQuotientCharacter q quotient.surjective i with
    continuous_toFun := continuous_torusQuotientCharacter q quotient i }

/-- The torus exponential in the first factor, with the identity in
the second factor. -/
def centralExponential (z : ι → ℂ) : (ι → ℂˣ) × H :=
  (fun i => complexExponentialCover (Multiplicative.ofAdd (z i)),1)

/-- The actual character on the quotient sends a central exponential
to the exponential of the corresponding scaled coordinate. -/
theorem torusQuotientCharacter_exp (q : ((ι → ℂˣ) × H) →* G)
    (onto : Function.Surjective q) (i : ι) (z : ι → ℂ) :
    (torusQuotientCharacter q onto i (q (centralExponential z)) : ℂ) =
      Complex.exp ((Nat.card q.ker : ℂ) * z i) := by
  simp [centralExponential, Complex.exp_nat_mul]

section Differential

variable [Fintype ι]

/-- The character differential in central exponential coordinates. -/
theorem hasFDerivAt_torusQuotientCharacter_exp (q : ((ι → ℂˣ) × H) →* G)
    (onto : Function.Surjective q) (i : ι) :
    HasFDerivAt (fun z => (torusQuotientCharacter q onto i (q (centralExponential z)) : ℂ))
      ((Nat.card q.ker : ℂ) • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι => ℂ) i) 0 := by
  simp_rw [torusQuotientCharacter_exp]
  let L := (Nat.card q.ker : ℂ) • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι => ℂ) i
  have expDerivative : HasFDerivAt Complex.exp (ContinuousLinearMap.id ℂ ℂ) (L 0) := by
    rw [map_zero]
    have eq : ContinuousLinearMap.toSpanSingleton ℂ (1 : ℂ) =
        ContinuousLinearMap.id ℂ ℂ := by
      ext
      simp
    simpa only [Complex.exp_zero, eq] using (Complex.hasDerivAt_exp 0).hasFDerivAt
  exact expDerivative.comp 0 L.hasFDerivAt

/-- For a finite kernel, the character differentials detect every
central direction. -/
theorem torusQuotientCharacter_differentials_separate (q : ((ι → ℂˣ) × H) →* G)
    (onto : Function.Surjective q) [Finite q.ker] (z : ι → ℂ)
    (zero : ∀ i, fderiv ℂ
      (fun w => (torusQuotientCharacter q onto i (q (centralExponential w)) : ℂ)) 0 z = 0) :
    z = 0 := by
  have positive : 0 < Nat.card q.ker := Nat.card_pos
  have n : (Nat.card q.ker : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr positive.ne'
  funext i
  have hz := zero i
  rw [(hasFDerivAt_torusQuotientCharacter_exp q onto i).fderiv] at hz
  change (Nat.card q.ker : ℂ) * z i = 0 at hz
  exact (mul_eq_zero.mp hz).resolve_left n

end Differential
end NonlinearHodge.PaperGeometry.Weil