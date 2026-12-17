import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.Abel
import ComplexFiberBundle.Geometry.DolbeaultOperators.MixedBracketTensor

noncomputable section

open scoped BigOperators ContDiff Topology
open NonlinearHodge NonlinearHodge.PaperGeometry
open NonlinearHodge.PaperGeometry.ComplexConnections
open NzLean.ComplexGeometry.AdaptedLifts
open NzLean.ComplexGeometry.MixedBracketTensor

namespace NzLean.RelativelyKahlerFibrations.FiniteMixedBracketExpansion

/- Li–Sheng, Relatively Kähler fibrations, arXiv:2602.13838v3,
   Example 4.16, line 1650. The calculation is pointwise in an arbitrary
   holomorphic chart. Tang is the split complexification there. The two
   index embeddings select the first m and last n fields. Only the germs
   on the open chart domain U enter the differentiations. -/

variable {d e : ℕ} {p : TVec d e}

/-- The complex-linear extension of the real differential of a coefficient. -/
def coefficientDerivative (f : TVec d e → ℂ) (p : TVec d e) : Tang d e →ₗ[ℂ] ℂ :=
  extendReal (fderiv ℝ f p).toLinearMap.toAddMonoidHom (by
    intro r w
    change fderiv ℝ f p (r • w) = (r : ℂ) • fderiv ℝ f p w
    rw [map_smul]
    simp [Complex.real_smul, smul_eq_mul])

private lemma coefficientDerivative_apply (f : TVec d e → ℂ) (p : TVec d e)
    (u : Tang d e) :
    coefficientDerivative f p u =
      fderiv ℝ f p (realC u) + Complex.I • fderiv ℝ f p (imagC u) := rfl

private def realDerivative (Z : TVec d e → Tang d e) (p : TVec d e) :
    TVec d e →+ Tang d e where
  toFun w := dRealField Z p w
  map_zero' := by
    simp only [dRealField, map_zero]
    rfl
  map_add' w v := by
    simp only [dRealField, map_add]
    rfl

private def fieldDerivative (Z : TVec d e → Tang d e) (p : TVec d e) :
    Tang d e →ₗ[ℂ] Tang d e :=
  extendReal (realDerivative Z p) (by
    intro r w
    change
      (fderiv ℝ (fun q => (Z q).1) p (r • w),
        toConj (fderiv ℝ (fun q => ofConj (Z q).2) p (r • w))) =
      ((r : ℂ) • fderiv ℝ (fun q => (Z q).1) p w,
        (r : ℂ) • toConj (fderiv ℝ (fun q => ofConj (Z q).2) p w))
    simp only [map_smul, conj_real, real_weight])

private lemma fieldDerivative_apply (Z : TVec d e → Tang d e) (p : TVec d e)
    (u : Tang d e) : fieldDerivative Z p u = dField Z p u := rfl

private def FieldDifferentiable (Z : TVec d e → Tang d e) (p : TVec d e) : Prop :=
  DifferentiableAt ℝ (fun q => (Z q).1) p ∧
    DifferentiableAt ℝ (fun q => ofConj (Z q).2) p

private def conjugation : ℂ →L[ℝ] ℂ := Complex.conjCLE.toContinuousLinearMap

private lemma hasFDerivAt_conjugate {f : TVec d e → ℂ}
    (hf : DifferentiableAt ℝ f p) :
    HasFDerivAt (fun q => starRingEnd ℂ (f q))
      (conjugation.comp (fderiv ℝ f p)) p :=
  conjugation.hasFDerivAt.comp p hf.hasFDerivAt

private lemma fderiv_conjugate_apply {f : TVec d e → ℂ}
    (hf : DifferentiableAt ℝ f p) (w : TVec d e) :
    fderiv ℝ (fun q => starRingEnd ℂ (f q)) p w =
      starRingEnd ℂ (fderiv ℝ f p w) := by
  rw [(hasFDerivAt_conjugate hf).fderiv]
  rfl

private lemma conjugate_smul_field (f : TVec d e → ℂ) (Z : TVec d e → Tang d e) :
    (fun q => ofConj ((f q • Z q).2)) =
      (fun q => starRingEnd ℂ (f q) • ofConj (Z q).2) := by
  funext q
  change ofConj (f q • (Z q).2) = _
  rw [ofConj_smul]

private lemma differentiable_smul_field {f : TVec d e → ℂ} {Z : TVec d e → Tang d e}
    (hf : DifferentiableAt ℝ f p) (hZ : FieldDifferentiable Z p) :
    FieldDifferentiable (fun q => f q • Z q) p := by
  refine ⟨hf.smul hZ.1, ?_⟩
  rw [conjugate_smul_field f Z]
  exact (hasFDerivAt_conjugate hf).differentiableAt.smul hZ.2

private lemma fderiv_smul_apply_local {f : TVec d e → ℂ} {g : TVec d e → TVec d e}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) (w : TVec d e) :
    fderiv ℝ (fun q => f q • g q) p w =
      f p • fderiv ℝ g p w + fderiv ℝ f p w • g p := by
  exact congrArg (fun L : TVec d e →L[ℝ] TVec d e => L w)
    (hf.hasFDerivAt.smul hg.hasFDerivAt).fderiv

private lemma dRealField_smul_local {f : TVec d e → ℂ} {Z : TVec d e → Tang d e}
    (hf : DifferentiableAt ℝ f p) (hZ : FieldDifferentiable Z p) (w : TVec d e) :
    dRealField (fun q => f q • Z q) p w =
      f p • dRealField Z p w + fderiv ℝ f p w • Z p := by
  apply Prod.ext
  · exact fderiv_smul_apply_local hf hZ.1 w
  · have h : fderiv ℝ (fun q => ofConj ((f q • Z q).2)) p w =
        ofConj ((f p • dRealField Z p w).2) +
          ofConj ((fderiv ℝ f p w • Z p).2) := by
      rw [conjugate_smul_field f Z]
      change _ =
        ofConj (f p • toConj (fderiv ℝ (fun q => ofConj (Z q).2) p w)) +
          ofConj (fderiv ℝ f p w • (Z p).2)
      have ofConj_toConj_local (v : TVec d e) : ofConj (toConj v) = v := rfl
      rw [ofConj_smul, ofConj_smul,
        fderiv_smul_apply_local (hasFDerivAt_conjugate hf).differentiableAt hZ.2,
        fderiv_conjugate_apply hf]
      exact congrArg
        (fun v : TVec d e => starRingEnd ℂ (f p) • v +
          starRingEnd ℂ (fderiv ℝ f p w) • ofConj (Z p).2)
        (ofConj_toConj_local _).symm
    exact congrArg (fun v : TVec d e => toConj v) h

private lemma dField_smul_local {f : TVec d e → ℂ} {Z : TVec d e → Tang d e}
    (hf : DifferentiableAt ℝ f p) (hZ : FieldDifferentiable Z p) (u : Tang d e) :
    dField (fun q => f q • Z q) p u =
      f p • dField Z p u + coefficientDerivative f p u • Z p := by
  simp only [dField, dRealField_smul_local hf hZ, coefficientDerivative_apply,
    smul_add, add_smul, smul_smul, smul_eq_mul]
  rw [mul_comm Complex.I (f p)]
  abel

private lemma lieC_smul_smul {f g : TVec d e → ℂ} {X Y : TVec d e → Tang d e}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p)
    (hX : FieldDifferentiable X p) (hY : FieldDifferentiable Y p) :
    lieC (fun q => f q • X q) (fun q => g q • Y q) p =
      coefficientDerivative g p (f p • X p) • Y p -
        coefficientDerivative f p (g p • Y p) • X p + (f p * g p) • lieC X Y p := by
  unfold lieC
  rw [dField_smul_local hg hY, dField_smul_local hf hX]
  simp only [← fieldDerivative_apply, map_smul, smul_smul, smul_sub]
  rw [mul_comm (g p) (f p)]
  abel

private lemma dRealField_add_local {X Y : TVec d e → Tang d e}
    (hX : FieldDifferentiable X p) (hY : FieldDifferentiable Y p) (w : TVec d e) :
    dRealField (fun q => X q + Y q) p w = dRealField X p w + dRealField Y p w := by
  apply Prod.ext
  · exact congrArg (fun L : TVec d e →L[ℝ] TVec d e => L w)
      (hX.1.hasFDerivAt.add hY.1.hasFDerivAt).fderiv
  · exact congrArg (fun L : TVec d e →L[ℝ] TVec d e => toConj (L w))
      (hX.2.hasFDerivAt.add hY.2.hasFDerivAt).fderiv

private lemma differentiable_sum_fields {ι : Type*} (s : Finset ι)
    {Z : ι → TVec d e → Tang d e} (h : ∀ i ∈ s, FieldDifferentiable (Z i) p) :
    FieldDifferentiable (fun q => ∑ i ∈ s, Z i q) p := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨differentiableAt_const (0 : TVec d e), differentiableAt_const (0 : TVec d e)⟩
  | @insert i s hi ih =>
    have h₁ := h i (Finset.mem_insert_self i s)
    have h₂ := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
    simp only [Finset.sum_insert hi]
    exact ⟨h₁.1.add h₂.1, h₁.2.add h₂.2⟩

private lemma dRealField_zero_local (p w : TVec d e) :
    dRealField (fun _ => (0 : Tang d e)) p w = 0 := by
  change (fderiv ℝ (fun _ : TVec d e => (0 : TVec d e)) p w,
    toConj (fderiv ℝ (fun _ : TVec d e => (0 : TVec d e)) p w)) = (0 : Tang d e)
  simp only [fderiv_const_apply]
  rfl

private lemma dRealField_sum_local {ι : Type*} (s : Finset ι)
    {Z : ι → TVec d e → Tang d e} (h : ∀ i ∈ s, FieldDifferentiable (Z i) p)
    (w : TVec d e) :
    dRealField (fun q => ∑ i ∈ s, Z i q) p w = ∑ i ∈ s, dRealField (Z i) p w := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using dRealField_zero_local p w
  | @insert i s hi ih =>
    have h₁ := h i (Finset.mem_insert_self i s)
    have h₂ : ∀ j ∈ s, FieldDifferentiable (Z j) p :=
      fun j hj => h j (Finset.mem_insert_of_mem hj)
    simp only [Finset.sum_insert hi]
    rw [dRealField_add_local h₁ (differentiable_sum_fields s h₂), ih h₂]

private lemma dField_sum_local {ι : Type*} (s : Finset ι)
    {Z : ι → TVec d e → Tang d e} (h : ∀ i ∈ s, FieldDifferentiable (Z i) p)
    (u : Tang d e) :
    dField (fun q => ∑ i ∈ s, Z i q) p u = ∑ i ∈ s, dField (Z i) p u := by
  simp only [dField, dRealField_sum_local s h, Finset.smul_sum, Finset.sum_add_distrib]

private lemma lieC_sum_sum {ι κ : Type*} (s : Finset ι) (t : Finset κ)
    {X : ι → TVec d e → Tang d e} {Y : κ → TVec d e → Tang d e}
    (hX : ∀ i ∈ s, FieldDifferentiable (X i) p)
    (hY : ∀ j ∈ t, FieldDifferentiable (Y j) p) :
    lieC (fun q => ∑ i ∈ s, X i q) (fun q => ∑ j ∈ t, Y j q) p =
      ∑ i ∈ s, ∑ j ∈ t, lieC (X i) (Y j) p := by
  simp only [lieC, dField_sum_local t hY, dField_sum_local s hX,
    ← fieldDerivative_apply, map_sum, Finset.sum_sub_distrib]
  congr 1
  exact Finset.sum_comm

/-- The finite mixed-bracket Leibniz formula. The fields X are conjugates
of the first block and the fields Y belong to the second block. Applying
coefficientDerivative to A or W gives its action on the coefficient. -/
lemma finiteMixedBracketExpansion (m n : ℕ) {U : Set (TVec d e)} (hU : IsOpen U)
    (V : Fin (m + n) → TVec d e → TVec d e)
    (a : Fin m → TVec d e → ℂ) (b : Fin n → TVec d e → ℂ)
    (hV : ∀ i, ContDiffOn ℝ ∞ (V i) U)
    (ha : ∀ j, ContDiffOn ℝ ∞ (a j) U) (hb : ∀ k, ContDiffOn ℝ ∞ (b k) U)
    (p : TVec d e) (hp : p ∈ U) :
    let X : Fin m → TVec d e → Tang d e := fun j q => (0, toConj (V (j.castAdd n) q))
    let Y : Fin n → TVec d e → Tang d e := fun k q => (V (k.natAdd m) q, 0)
    let A : TVec d e → Tang d e := fun q => ∑ j, a j q • X j q
    let W : TVec d e → Tang d e := fun q => ∑ k, b k q • Y k q
    lieC A W p =
      (∑ k, coefficientDerivative (b k) p (A p) • Y k p) -
        (∑ j, coefficientDerivative (a j) p (W p) • X j p) +
        ∑ j, ∑ k, (a j p * b k p) • lieC (X j) (Y k) p := by
  classical
  intro X Y A W
  have hV' (i : Fin (m + n)) : DifferentiableAt ℝ (V i) p :=
    ((hV i).contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)
  have ha' (j : Fin m) : DifferentiableAt ℝ (a j) p :=
    ((ha j).contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)
  have hb' (k : Fin n) : DifferentiableAt ℝ (b k) p :=
    ((hb k).contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)
  have hX (j : Fin m) : FieldDifferentiable (X j) p :=
    ⟨differentiableAt_const (0 : TVec d e), hV' (j.castAdd n)⟩
  have hY (k : Fin n) : FieldDifferentiable (Y k) p :=
    ⟨hV' (k.natAdd m), differentiableAt_const (0 : TVec d e)⟩
  have hpair (j : Fin m) (k : Fin n) :
      lieC (fun q => a j q • X j q) (fun q => b k q • Y k q) p =
        coefficientDerivative (b k) p (a j p • X j p) • Y k p -
          coefficientDerivative (a j) p (b k p • Y k p) • X j p +
          (a j p * b k p) • lieC (X j) (Y k) p :=
    lieC_smul_smul (ha' j) (hb' k) (hX j) (hY k)
  have hfirst :
      (∑ j : Fin m, ∑ k : Fin n,
        coefficientDerivative (b k) p (a j p • X j p) • Y k p) =
        ∑ k : Fin n, coefficientDerivative (b k) p (A p) • Y k p := by
    calc
      _ = ∑ k : Fin n, ∑ j : Fin m,
          coefficientDerivative (b k) p (a j p • X j p) • Y k p := Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro k _
        rw [show A p = ∑ j : Fin m, a j p • X j p from rfl, map_sum, Finset.sum_smul]
  have hsecond :
      (∑ j : Fin m, ∑ k : Fin n,
        coefficientDerivative (a j) p (b k p • Y k p) • X j p) =
        ∑ j : Fin m, coefficientDerivative (a j) p (W p) • X j p := by
    apply Finset.sum_congr rfl
    intro j _
    rw [show W p = ∑ k : Fin n, b k p • Y k p from rfl, map_sum, Finset.sum_smul]
  calc
    lieC A W p = ∑ j : Fin m, ∑ k : Fin n,
        lieC (fun q => a j q • X j q) (fun q => b k q • Y k q) p :=
      lieC_sum_sum Finset.univ Finset.univ
        (fun j _ => differentiable_smul_field (ha' j) (hX j))
        (fun k _ => differentiable_smul_field (hb' k) (hY k))
    _ = _ := by
      simp only [hpair, Finset.sum_add_distrib, Finset.sum_sub_distrib, hfirst, hsecond]

end NzLean.RelativelyKahlerFibrations.FiniteMixedBracketExpansion

end
