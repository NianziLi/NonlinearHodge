import ComplexFiberBundle.Geometry.Mabuchi.RoofGram

noncomputable section
open Set Filter
open scoped ContDiff Topology
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open ComplexFiberBundle.Geometry.Mabuchi.IntegralTransport
namespace ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ} {A B : Bilinear n}

open KahlerVolumeOrientation
open private pairedRow pairedMatrix pairedNonnegative rowDet expandProduct rotateAxis from
  ComplexFiberBundle.Geometry.Mabuchi.KahlerVolumeOrientation

namespace RoofSemi

private theorem paired_expansion (h : RoofSemi A) :
    ∃ W : AxisIndex n → AxisIndex n → ℝ, ∀ p q,
      A (axis p) (axis q) = ∑ k, W k p * pairedRow (W k) q := by
  obtain ⟨W,hw⟩ := h.gram
  refine ⟨W,?_⟩
  rintro p ⟨i,b⟩
  cases b
  · change _ = ∑ k, W k p * (-W k (i,true))
    simp only [mul_neg,Finset.sum_neg_distrib]
    rw [← hw p (i,true),← rotateAxis i,smul_smul,Complex.I_mul_I,
      neg_one_smul,map_neg,neg_neg]
  · change _ = ∑ k, W k p * W k (i,false)
    rw [← hw p (i,false),rotateAxis i]

private theorem total {ι : Type*} [Fintype ι] (W : ι → AxisIndex n → ℝ)
    (h : ∀ p q, A (axis p) (axis q) = ∑ k, W k p * pairedRow (W k) q) :
    volumeCoefficient A = (∑ g : Fin n → ι, (pairedMatrix (W ∘ g)).det) /
      ((2 : ℝ)^n * (n.factorial : ℝ)) := by
  classical
  have hd (g : Fin n → ι) :
      (pairedMatrix (W ∘ g)).det =
        ∑ σ : Equiv.Perm (AxisIndex n), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
          ∏ i : Fin n, W (g i) (σ (i,false)) * pairedRow (W (g i)) (σ (i,true)) := by
    rw [rowDet]
    refine Finset.sum_congr rfl ?_
    intro σ _
    refine congrArg (fun a : ℝ => ((Equiv.Perm.sign σ : ℤ) : ℝ) * a) ?_
    rw [Fintype.prod_prod_type]
    refine Finset.prod_congr rfl ?_
    intro i _
    simp [pairedMatrix,mul_comm]
  unfold volumeCoefficient
  simp_rw [h,expandProduct,Finset.mul_sum,hd]
  rw [Finset.sum_comm]

theorem volume_nonneg (h : RoofSemi A) : 0 ≤ volumeCoefficient A := by
  obtain ⟨W,hw⟩ := h.paired_expansion
  rw [total W hw]
  exact div_nonneg (Finset.sum_nonneg fun g _ => pairedNonnegative (W ∘ g)) (by positivity)

/-- The extra Gram rows for the difference contribute nonnegative real
determinants to the normalized exterior power. This also handles singular
forms and dimension zero. -/
theorem mono (ha : RoofSemi A) (hb : RoofSemi B)
    (hle : ∀ x, A x (Complex.I • x) ≤ B x (Complex.I • x)) :
    volumeCoefficient A ≤ volumeCoefficient B := by
  classical
  have hc : RoofSemi (B - A) := by
    refine ⟨fun x => ?_,fun x y => ?_,fun x => ?_⟩
    · simp [ha.alt,hb.alt]
    · simp [ha.inv,hb.inv]
    · exact sub_nonneg.mpr (hle x)
  obtain ⟨V,hv⟩ := ha.paired_expansion
  obtain ⟨T,ht⟩ := hc.paired_expansion
  let ι := AxisIndex n ⊕ AxisIndex n
  let W : ι → AxisIndex n → ℝ := Sum.elim V T
  have hw (p q : AxisIndex n) :
      B (axis p) (axis q) = ∑ k, W k p * pairedRow (W k) q := by
    rw [Fintype.sum_sum_type]
    change _ = (∑ k, V k p * pairedRow (V k) q) + ∑ k, T k p * pairedRow (T k) q
    rw [← hv p q,← ht p q]
    change _ = A _ _ + (B _ _ - A _ _)
    abel
  rw [total V hv,total W hw]
  apply div_le_div_of_nonneg_right _ (by positivity)
  let e : (Fin n → AxisIndex n) → (Fin n → ι) := fun f i => Sum.inl (f i)
  have he : Function.Injective e := by
    intro f g h
    exact funext fun i => Sum.inl.inj (congrFun h i)
  let b := fun g : Fin n → ι => (pairedMatrix (W ∘ g)).det
  have hs : (∑ g ∈ Finset.univ.image e, b g) =
      (∑ f : Fin n → AxisIndex n, (pairedMatrix (V ∘ f)).det) := by
    rw [Finset.sum_image he.injOn]
    rfl
  rw [← hs]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    (fun g _ _ => pairedNonnegative (W ∘ g))

theorem of_pos (ha : ∀ x, A x x = 0)
    (hJ : ∀ x y, A (Complex.I • x) (Complex.I • y) = A x y)
    (hp : ∀ x, x ≠ 0 → 0 < A x (Complex.I • x)) : RoofSemi A :=
  ⟨ha,hJ,fun x => by
    by_cases hx : x = 0
    · simp [hx]
    · exact (hp x hx).le⟩

end RoofSemi

theorem volumeCoefficient_le (A B : Bilinear n)
    (ha : ∀ x, A x x = 0) (hJ : ∀ x y, A (Complex.I • x) (Complex.I • y) = A x y)
    (hp : ∀ x, x ≠ 0 → 0 < A x (Complex.I • x))
    (hb : ∀ x, B x x = 0) (hK : ∀ x y, B (Complex.I • x) (Complex.I • y) = B x y)
    (hq : ∀ x, x ≠ 0 → 0 < B x (Complex.I • x))
    (hle : ∀ x, A x (Complex.I • x) ≤ B x (Complex.I • x)) :
    volumeCoefficient A ≤ volumeCoefficient B :=
  (RoofSemi.of_pos ha hJ hp).mono (RoofSemi.of_pos hb hK hq) hle

end ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic
