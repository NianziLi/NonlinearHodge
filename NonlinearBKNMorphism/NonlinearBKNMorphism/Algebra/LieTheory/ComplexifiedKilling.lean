import NonlinearBKNMorphism.Algebra.LieTheory.OrthogonalCommutator
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Abel

namespace ComplexFiberBundle.Algebra.LieGroups

noncomputable section

open LieAlgebra
open scoped TensorProduct

/- Li–Sheng, Associated bundles, Definition 2.34, line 1051.
We write the scalar factor first in the tensor product. The canonical
flip sends 1 ⊗ x to the paper's x ⊗ 1. Real and imaginary coordinates
construct the extended bracket and compare the two adjoint traces. -/

section Scalars

variable {W : Type*} [AddCommGroup W] [Module ℝ W] [Module ℂ W]
  [IsScalarTower ℝ ℂ W]

private lemma castAction (r : ℝ) (v : W) : (r : ℂ) • v = r • v :=
  IsScalarTower.algebraMap_smul ℂ r v

private lemma commuteI (r : ℝ) (v : W) :
    r • (Complex.I • v) = Complex.I • (r • v) := by
  rw [← castAction r (Complex.I • v), ← castAction r v,
    ← mul_smul, ← mul_smul, mul_comm]

private lemma splitAction (c : ℂ) (v : W) :
    c • v = c.re • v + c.im • (Complex.I • v) := by
  calc
    c • v = ((c.re : ℂ) + (c.im : ℂ) * Complex.I) • v :=
      congrArg (fun a : ℂ => a • v) (Complex.re_add_im c).symm
    _ = _ := by rw [add_smul, mul_smul, castAction, castAction]

end Scalars

section Tensor

variable (V : Type*) [LieRing V] [LieAlgebra ℝ V]

def realTensor : V →ₗ[ℝ] (ℂ ⊗[ℝ] V) := TensorProduct.mk ℝ ℂ V 1

private def tensorRe : (ℂ ⊗[ℝ] V) →ₗ[ℝ] V :=
  TensorProduct.lift (Complex.reCLM.toLinearMap.smulRight (LinearMap.id : V →ₗ[ℝ] V))

private def tensorIm : (ℂ ⊗[ℝ] V) →ₗ[ℝ] V :=
  TensorProduct.lift (Complex.imCLM.toLinearMap.smulRight (LinearMap.id : V →ₗ[ℝ] V))

variable {V}

private lemma scalarRealTensor (c : ℂ) (x : V) :
    c • realTensor V x = c ⊗ₜ[ℝ] x := by
  change c • ((1 : ℂ) ⊗ₜ[ℝ] x) = _
  rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]

private def tensorPair (x y : V) : ℂ ⊗[ℝ] V :=
  realTensor V x + Complex.I • realTensor V y

private lemma pairRe (x y : V) : tensorRe V (tensorPair x y) = x := by
  unfold tensorPair
  rw [map_add, scalarRealTensor]
  change (1 : ℂ).re • x + Complex.I.re • y = x
  simp

private lemma pairIm (x y : V) : tensorIm V (tensorPair x y) = y := by
  unfold tensorPair
  rw [map_add, scalarRealTensor]
  change (1 : ℂ).im • x + Complex.I.im • y = y
  simp

private lemma pairAdd (a b c d : V) :
    tensorPair a b + tensorPair c d = tensorPair (a + c) (b + d) := by
  simp only [tensorPair, map_add, smul_add]
  abel

private lemma pairSmul (t : ℂ) (a b : V) :
    t • tensorPair a b =
      tensorPair (t.re • a - t.im • b) (t.re • b + t.im • a) := by
  have hi : Complex.I • tensorPair a b = tensorPair (-b) a := by
    unfold tensorPair
    rw [smul_add, ← mul_smul, Complex.I_mul_I, neg_one_smul, map_neg, add_comm]
  have hr (r : ℝ) (x y : V) : r • tensorPair x y = tensorPair (r • x) (r • y) := by
    unfold tensorPair
    rw [smul_add, map_smul, map_smul, commuteI]
  rw [splitAction, hi, hr, hr, pairAdd, smul_neg, sub_eq_add_neg]

private lemma recoverPair (w : ℂ ⊗[ℝ] V) :
    tensorPair (tensorRe V w) (tensorIm V w) = w := by
  induction w using TensorProduct.induction_on with
  | zero => simp only [map_zero, tensorPair, smul_zero, add_zero]
  | tmul c x =>
    change tensorPair (c.re • x) (c.im • x) = c ⊗ₜ[ℝ] x
    rw [← scalarRealTensor, splitAction]
    unfold tensorPair
    rw [map_smul, map_smul, commuteI]
  | add u v hu hv =>
    rw [map_add, map_add, ← pairAdd, hu, hv]

private lemma existsPair (w : ℂ ⊗[ℝ] V) : ∃ x y : V, tensorPair x y = w :=
  ⟨tensorRe V w, tensorIm V w, recoverPair w⟩

private def tensorBracket (u v : ℂ ⊗[ℝ] V) : ℂ ⊗[ℝ] V :=
  tensorPair (⁅tensorRe V u, tensorRe V v⁆ - ⁅tensorIm V u, tensorIm V v⁆)
    (⁅tensorRe V u, tensorIm V v⁆ + ⁅tensorIm V u, tensorRe V v⁆)

private lemma bracketPair (a b c d : V) :
    tensorBracket (tensorPair a b) (tensorPair c d) =
      tensorPair (⁅a, c⁆ - ⁅b, d⁆) (⁅a, d⁆ + ⁅b, c⁆) := by
  simp only [tensorBracket, pairRe, pairIm]

private lemma tensorLeibniz (u v w : ℂ ⊗[ℝ] V) :
    tensorBracket u (tensorBracket v w) =
      tensorBracket (tensorBracket u v) w + tensorBracket v (tensorBracket u w) := by
  obtain ⟨a, b, rfl⟩ := existsPair u
  obtain ⟨c, d, rfl⟩ := existsPair v
  obtain ⟨e, f, rfl⟩ := existsPair w
  simp only [bracketPair, pairAdd, lie_sub, sub_lie, lie_add, add_lie]
  simp only [leibniz_lie a c e, leibniz_lie a c f, leibniz_lie a d e,
    leibniz_lie a d f, leibniz_lie b c e, leibniz_lie b c f,
    leibniz_lie b d e, leibniz_lie b d f]
  congr 1 <;> abel

private lemma tensorScalarBracket (r : ℂ) (u v : ℂ ⊗[ℝ] V) :
    tensorBracket u (r • v) = r • tensorBracket u v := by
  obtain ⟨a, b, rfl⟩ := existsPair u
  obtain ⟨c, d, rfl⟩ := existsPair v
  simp only [pairSmul, bracketPair, lie_sub, lie_add, lie_smul, smul_add, smul_sub]
  congr 1 <;> abel

variable (V)

/-- Extension of the real bracket by complex bilinearity. -/
abbrev complexTensorLieRing : LieRing (ℂ ⊗[ℝ] V) where
  toAddCommGroup := inferInstance
  bracket := tensorBracket
  add_lie := by
    intro u v w
    change tensorBracket (u + v) w = tensorBracket u w + tensorBracket v w
    obtain ⟨a, b, rfl⟩ := existsPair u
    obtain ⟨c, d, rfl⟩ := existsPair v
    obtain ⟨e, f, rfl⟩ := existsPair w
    simp only [pairAdd, bracketPair, add_lie]
    congr 1 <;> abel
  lie_add := by
    intro u v w
    change tensorBracket u (v + w) = tensorBracket u v + tensorBracket u w
    obtain ⟨a, b, rfl⟩ := existsPair u
    obtain ⟨c, d, rfl⟩ := existsPair v
    obtain ⟨e, f, rfl⟩ := existsPair w
    simp only [pairAdd, bracketPair, lie_add]
    congr 1 <;> abel
  lie_self := by
    intro u
    change tensorBracket u u = 0
    obtain ⟨a, b, rfl⟩ := existsPair u
    have h := lie_self (a + b)
    rw [add_lie, lie_add, lie_add, lie_self, lie_self, zero_add, add_zero] at h
    rw [bracketPair, lie_self, lie_self, sub_self, h]
    simp only [tensorPair, map_zero, smul_zero, add_zero]
  leibniz_lie := tensorLeibniz

abbrev complexTensorLieAlgebra :
    letI := complexTensorLieRing V
    LieAlgebra ℂ (ℂ ⊗[ℝ] V) := by
  let modTensor : Module ℂ (ℂ ⊗[ℝ] V) := inferInstance
  letI := complexTensorLieRing V
  exact { toModule := modTensor, lie_smul := tensorScalarBracket }

/-- The real summand is the image of the canonical tensor inclusion.
Bijectivity expresses the direct sum with its imaginary multiple. The
last two conditions identify the restricted Killing form and its sign. -/
def CompactTensorRealForm : Prop :=
  letI := complexTensorLieRing V
  letI := complexTensorLieAlgebra V
  letI : Bracket (ℂ ⊗[ℝ] V) (ℂ ⊗[ℝ] V) := ⟨tensorBracket⟩
  let j := realTensor V
  IsSemisimple ℂ (ℂ ⊗[ℝ] V) ∧
  (∀ x : V, TensorProduct.comm ℝ ℂ V (j x) = x ⊗ₜ[ℝ] (1 : ℂ)) ∧
  (∀ x y : V, ⁅j x, j y⁆ = j ⁅x, y⁆) ∧
  Function.Bijective (fun p : V × V => j p.1 + Complex.I • j p.2) ∧
  (∀ x y : V, killingForm ℂ (ℂ ⊗[ℝ] V) (j x) (j y) =
    (killingForm ℝ V x y : ℂ)) ∧
  (∀ x : V, x ≠ 0 → (killingForm ℂ (ℂ ⊗[ℝ] V) (j x) (j x)).re < 0)

end Tensor

private lemma realFormKilling {V : Type*} [LieRing V] [LieAlgebra ℝ V]
    [FiniteDimensional ℝ V] {S : Type*} [LieRing S] [LieAlgebra ℂ S]
    [Module ℝ S] [IsScalarTower ℝ ℂ S] (j : V →ₗ[ℝ] S)
    (hs : Function.Bijective (fun p : V × V => j p.1 + Complex.I • j p.2))
    (hj : ∀ x y : V, ⁅j x, j y⁆ = j ⁅x, y⁆)
    (hn : ∀ x : V, x ≠ 0 → killingForm ℝ V x x < 0) :
    IsSemisimple ℂ S ∧
    ∀ x y : V, killingForm ℂ S (j x) (j y) = (killingForm ℝ V x y : ℂ) := by
  classical
  let ι := Fin (Module.finrank ℝ V)
  let b := Module.finBasis ℝ V
  let C : (ι → ℂ) →ₗ[ℂ] S :=
    { toFun := fun z => ∑ i, z i • j (b i)
      map_add' := by
        intro z w
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := by
        intro r z
        simp only [Pi.smul_apply, RingHom.id_apply, Finset.smul_sum,
          smul_smul, smul_eq_mul] }
  let R : V → ι → ℂ := fun x i => (b.equivFun x i : ℂ)
  have hR (x : V) : C (R x) = j x := by
    change (∑ i : ι, (b.repr x i : ℂ) • j (b i)) = j x
    have h := congrArg j (b.sum_repr x)
    rw [map_sum] at h
    simp only [map_smul] at h
    simp only [castAction]
    exact h
  let Q : V × V → ι → ℂ := fun p => R p.1 + Complex.I • R p.2
  have hQ (p : V × V) : C (Q p) = j p.1 + Complex.I • j p.2 := by
    simp only [Q, map_add, map_smul, hR]
  have hsur : Function.Surjective Q := by
    intro z
    refine ⟨(b.equivFun.symm (fun i => (z i).re),
      b.equivFun.symm (fun i => (z i).im)), ?_⟩
    funext i
    simp only [Q, R, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      LinearEquiv.apply_symm_apply]
    rw [mul_comm, Complex.re_add_im]
  have hC : Function.Bijective C := by
    constructor
    · intro z w h
      obtain ⟨p, rfl⟩ := hsur z
      obtain ⟨q, rfl⟩ := hsur w
      rw [hQ, hQ] at h
      exact congrArg Q (hs.1 h)
    · intro z
      obtain ⟨p, hp⟩ := hs.2 z
      exact ⟨Q p, (hQ p).trans hp⟩
  letI : FiniteDimensional ℂ S := Module.Finite.of_surjective C hC.2
  let e := LinearEquiv.ofBijective C hC
  let c : Module.Basis ι ℂ S := (Pi.basisFun ℂ ι).map e
  have hc (x : V) (i : ι) : c.repr (j x) i = (b.repr x i : ℂ) := by
    rw [← hR x]
    change (Pi.basisFun ℂ ι).repr (e.symm (e (R x))) i = R x i
    rw [LinearEquiv.symm_apply_apply] <;> simp
  have he (i : ι) : c i = j (b i) := by
    apply c.repr.injective
    apply Finsupp.ext
    intro k
    rw [hc, c.repr_self, b.repr_self, Finsupp.single_apply, Finsupp.single_apply]
    split <;> simp
  have hk (x y : V) : killingForm ℂ S (j x) (j y) = (killingForm ℝ V x y : ℂ) := by
    change LinearMap.trace ℂ S
      (LieModule.toEnd ℂ S S (j x) * LieModule.toEnd ℂ S S (j y)) =
      (algebraMap ℝ ℂ) (LinearMap.trace ℝ V
        (LieModule.toEnd ℝ V V x * LieModule.toEnd ℝ V V y))
    rw [traceBasisSum c, traceBasisSum b, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    change c.repr ⁅j x, ⁅j y, c i⁆⁆ i = (b.repr ⁅x, ⁅y, b i⁆⁆ i : ℂ)
    rw [he, hj, hj, hc]
  have hker : LinearMap.ker (killingForm ℂ S) = ⊥ := by
    apply bot_unique
    intro w hw
    change killingForm ℂ S w = 0 at hw
    change w = 0
    obtain ⟨⟨x, y⟩, heq⟩ := hs.2 w
    change j x + Complex.I • j y = w at heq
    subst w
    have hzero (t : V) : (killingForm ℝ V x t : ℂ) +
        Complex.I * (killingForm ℝ V y t : ℂ) = 0 := by
      have ht := congrArg (fun L : S →ₗ[ℂ] ℂ => L (j t)) hw
      simpa only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
        LinearMap.zero_apply, smul_eq_mul, hk] using ht
    have hx : x = 0 := by
      by_contra h
      have hz : killingForm ℝ V x x = 0 := by
        simpa [Complex.mul_re] using congrArg Complex.re (hzero x)
      exact (hn _ h).ne hz
    have hy : y = 0 := by
      by_contra h
      have hz : killingForm ℝ V y y = 0 := by
        simpa [Complex.mul_im] using congrArg Complex.im (hzero y)
      exact (hn _ h).ne hz
    rw [hx, hy, map_zero, smul_zero, add_zero]
  letI : IsKilling ℂ S := by
    constructor
    apply bot_unique
    intro z hz
    have hm : z ∈ LinearMap.ker (killingForm ℂ S) := by
      rw [← LieIdeal.coe_killingCompl_top]
      exact hz
    rw [hker] at hm
    exact hm
  exact ⟨inferInstance, hk⟩

/-- Negative definiteness on a real Lie algebra makes its complex
scalar extension semisimple and identifies the compact real form. -/
theorem compactTensorRealForm_of_negative (V : Type*) [LieRing V] [LieAlgebra ℝ V]
    [FiniteDimensional ℝ V] (hn : ∀ x : V, x ≠ 0 → killingForm ℝ V x x < 0) :
    CompactTensorRealForm V := by
  letI := complexTensorLieRing V
  letI := complexTensorLieAlgebra V
  letI : Bracket (ℂ ⊗[ℝ] V) (ℂ ⊗[ℝ] V) := ⟨tensorBracket⟩
  have h0 (x : V) : tensorPair x 0 = realTensor V x := by
    simp only [tensorPair, map_zero, smul_zero, add_zero]
  have hj (x y : V) : ⁅realTensor V x, realTensor V y⁆ = realTensor V ⁅x, y⁆ := by
    change tensorBracket (realTensor V x) (realTensor V y) = _
    simpa only [lie_zero, zero_lie, sub_zero, add_zero, h0] using
      bracketPair x (0 : V) y (0 : V)
  have hs : Function.Bijective (fun p : V × V => tensorPair p.1 p.2) := by
    constructor
    · intro p q h
      apply Prod.ext
      · simpa only [pairRe] using congrArg (tensorRe V) h
      · simpa only [pairIm] using congrArg (tensorIm V) h
    · intro z
      exact ⟨(tensorRe V z, tensorIm V z), recoverPair z⟩
  obtain ⟨hsem, hk⟩ := realFormKilling (realTensor V) hs hj hn
  refine ⟨hsem, ?_, hj, hs, hk, ?_⟩
  · intro x
    change TensorProduct.comm ℝ ℂ V ((1 : ℂ) ⊗ₜ[ℝ] x) = x ⊗ₜ[ℝ] (1 : ℂ)
    simp
  · intro x hx
    rw [hk]
    exact hn x hx

end

end ComplexFiberBundle.Algebra.LieGroups
