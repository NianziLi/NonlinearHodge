import ComplexFiberBundle.Geometry.HodgeVariation.LocalPeriodTwist
import ComplexFiberBundle.Geometry.HodgeVariation.GraphFrame

noncomputable section
open Set Filter Topology
open scoped ComplexConjugate
namespace NonlinearHodge.PaperGeometry.PeriodCoordinates.Polarized

variable {k : ℕ}
local notation "R" => (Fin k → ℝ)
local notation "H" => (R × R)
local notation "L" => FamilyEnd k
local notation "Form" => (H →L[ℝ] H →L[ℝ] ℝ)

set_option maxHeartbeats 2400000

/-- An anisotropic quadratic form over the real numbers has constant
sign off zero.  This includes the zero-dimensional case. -/
theorem definite_sign (Q : Form) (hn : ∀ x, Q x x = 0 → x = 0) :
    (∀ x, x ≠ 0 → 0 < Q x x) ∨ (∀ x, x ≠ 0 → Q x x < 0) := by
  by_cases hp : ∀ x, x ≠ 0 → 0 < Q x x
  · exact Or.inl hp
  push Not at hp
  obtain ⟨x,hx,h₁⟩ := hp
  right
  intro y hy
  by_contra! h₂
  have hpos := lt_of_le_of_ne h₂ (fun e => hy (hn y e.symm))
  let z : ℝ → H := fun t => (1 - t) • x + t • y
  have hz : Continuous z := by unfold z; fun_prop
  have hc : Continuous (fun t => Q (z t) (z t)) :=
    (Q.continuous.comp hz).clm_apply hz
  obtain ⟨t,_,ht⟩ := intermediate_value_Icc (show (0:ℝ) ≤ 1 by norm_num) hc.continuousOn
    (show (0:ℝ) ∈ Icc (Q (z 0) (z 0)) (Q (z 1) (z 1)) by simpa [z] using And.intro h₁ h₂)
  have he : (1 - t) • x + t • y = 0 := hn _ ht
  have ht₀ : t ≠ 0 := by
    rintro rfl
    exact hx (by simpa using he)
  have eq := congrArg (fun w => Q w w) (eq_neg_of_add_eq_zero_left he)
  simp only [map_smul,smul_apply,smul_eq_mul,map_neg,neg_apply] at eq
  have hle := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (1-t)) h₁
  have hlt := mul_pos (sq_pos_of_ne_zero ht₀) hpos
  nlinarith only [hle,hlt,eq]

private theorem J_cont :
    Continuous (fun q : (L × Lˣ) × H => J q.1.1 q.1.2 q.2) := by
  have hx : Continuous (fun q : (L × Lˣ) × H => q.1.1) := continuous_fst.fst
  have hy : Continuous (fun q : (L × Lˣ) × H => q.1.2.val) :=
    Units.continuous_val.comp continuous_fst.snd
  have hi : Continuous (fun q : (L × Lˣ) × H => (q.1.2⁻¹).val) :=
    Units.continuous_val.comp continuous_fst.snd.inv
  have hp : Continuous (fun q : (L × Lˣ) × H => q.2.1) := continuous_snd.fst
  have hq : Continuous (fun q : (L × Lˣ) × H => q.2.2) := continuous_snd.snd
  have h := hi.clm_apply (hq.add (hx.clm_apply hp))
  exact h.prodMk ((hy.clm_apply hp).add (hx.clm_apply h)).neg

/-- Positive definiteness at a single point persists for nearby period
matrices. Compactness is used only on the real unit sphere. -/
theorem positive_near (S : Form) {T : Type*} [TopologicalSpace T] {s : T}
    (X : T → L) (Y : T → Lˣ)
    (hx : ContinuousAt X s) (hy : ContinuousAt Y s)
    (hp : ∀ x, x ≠ 0 → 0 < S (J (X s) (Y s) x) x) :
    ∀ᶠ t in 𝓝 s, ∀ x, x ≠ 0 → 0 < S (J (X t) (Y t) x) x := by
  let V := {q : (L × Lˣ) × H | 0 < S (J q.1.1 q.1.2 q.2) q.2}
  have ho : IsOpen V := by
    exact isOpen_lt continuous_const ((S.continuous.comp J_cont).clm_apply continuous_snd)
  have hsub : {(X s,Y s)} ×ˢ Metric.sphere (0:H) 1 ⊆ V := by
    rintro ⟨p,v⟩ ⟨h,hv⟩
    change p = _ at h
    subst p
    apply hp v
    intro h
    rw [h,Metric.mem_sphere,dist_self] at hv
    exact zero_ne_one hv
  obtain ⟨U,W,hu,_,hu₀,hw,hw'⟩ := generalized_tube_lemma isCompact_singleton
    (isCompact_sphere _ _) ho hsub
  filter_upwards [(hx.prodMk hy).eventually (hu.eventually_mem (hu₀ (mem_singleton _)))] with t ht
  intro x hx'
  have hnx : 0 < ‖x‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr hx')
  have hm : ‖x‖⁻¹ • x ∈ Metric.sphere (0:H) 1 := by
    rw [Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_of_nonneg hnx.le,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx')]
  have h : 0 < S (J (X t) (Y t) (‖x‖⁻¹ • x)) (‖x‖⁻¹ • x) :=
    @hw' ((X t,Y t),‖x‖⁻¹ • x) ⟨ht,hw hm⟩
  simpa only [map_smul,smul_apply,smul_eq_mul,mul_pos_iff_of_pos_left hnx] using h

section Pairing

variable {g : ℕ} {Γ : Type*} (e : Fin g × Bool → Γ) (u : ((Fin k → ℝ) × (Fin k → ℝ)) →ₗ[ℝ] (Γ → ℝ))

/-- Evaluation of the skew pairing on a fixed list of pairs of cycles. -/
def symplecticSum (p q : Γ → ℂ) : ℂ :=
  ∑ i : Fin g, (p (e (i,false)) * q (e (i,true)) - p (e (i,true)) * q (e (i,false)))

/-- The same pairing pulled back along the real period frame. -/
def realPair (u : H →ₗ[ℝ] (Γ → ℝ)) : Form :=
  let p (a : Γ) : H →L[ℝ] ℝ :=
    ((LinearMap.proj a).comp u).toContinuousLinearMap
  ∑ i : Fin g, ((p (e (i,false))).smulRight (p (e (i,true))) -
    (p (e (i,true))).smulRight (p (e (i,false))))

theorem realPair_apply (x y : H) :
    realPair e u x y = ∑ i : Fin g, (u x (e (i,false)) * u y (e (i,true)) -
      u x (e (i,true)) * u y (e (i,false))) := by
  simp [realPair]

theorem realPair_skew (x y : H) : realPair e u x y = -realPair e u y x := by
  rw [realPair_apply,realPair_apply,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

variable (X : FamilyEnd k) (Y : (FamilyEnd k)ˣ)

/-- For the quotient convention π(Jx) = i π(x), the kernel vector is x+iJx. -/
def kernelPeriod (u : H →ₗ[ℝ] (Γ → ℝ)) (X : L) (Y : Lˣ) (x : H) (a : Γ) : ℂ :=
  (u x a : ℂ) + Complex.I * (u (J X Y x) a : ℂ)

theorem skew_kernel_im (x y : H) :
    (symplecticSum e (kernelPeriod u X Y x) (kernelPeriod u X Y y)).im =
      realPair e u (J X Y x) y - realPair e u (J X Y y) x := by
  rw [symplecticSum,Complex.im_sum,realPair_apply,realPair_apply,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp [kernelPeriod]
  ring

theorem skew_conj_kernel (x : H) :
    symplecticSum e (fun a => conj (kernelPeriod u X Y x a)) (kernelPeriod u X Y x) =
      (-2 * realPair e u (J X Y x) x : ℂ) * Complex.I := by
  rw [symplecticSum,realPair_apply,Complex.ofReal_sum,Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  simp [kernelPeriod]
  ring

/-- The Riemann bilinear relations at the reference point determine
an orientation of the real form. Nearby, isotropy and continuity suffice
to keep this single signed pairing compatible. -/
theorem local_polarization {T : Type*} [TopologicalSpace T] {s : T}
    (X : T → L) (Y : T → Lˣ)
    (hx : ContinuousAt X s) (hy : ContinuousAt Y s)
    (hiso : ∀ᶠ t in 𝓝 s, ∀ x y, symplecticSum e (kernelPeriod u (X t) (Y t) x)
      (kernelPeriod u (X t) (Y t) y) = 0)
    (han : ∀ x, symplecticSum e (fun a => conj (kernelPeriod u (X s) (Y s) x a))
      (kernelPeriod u (X s) (Y s) x) = 0 → x = 0) :
    ∃ S : Form, (S = realPair e u ∨ S = -realPair e u) ∧
      (∀ x y, S x y = -S y x) ∧ ∀ᶠ t in 𝓝 s, Compatible S (X t) (Y t) := by
  have hne : ∀ x, realPair e u (J (X s) (Y s) x) x = 0 → x = 0 := by
    intro x h
    apply han
    rw [skew_conj_kernel,h]
    simp
  have hpos : ∃ S : Form, (S = realPair e u ∨ S = -realPair e u) ∧
      ∀ x, x ≠ 0 → 0 < S (J (X s) (Y s) x) x := by
    rcases definite_sign ((realPair e u).comp (J (X s) (Y s))) hne with hp | hn
    · exact ⟨_,Or.inl rfl,hp⟩
    · exact ⟨_,Or.inr rfl,fun x h => neg_pos.mpr (hn x h)⟩
  obtain ⟨S,hs,hp⟩ := hpos
  refine ⟨S,hs,?_,?_⟩
  · intro x y
    rcases hs with rfl | rfl
    · exact realPair_skew e u x y
    · exact congrArg Neg.neg (realPair_skew e u x y)
  filter_upwards [hiso,positive_near S X Y hx hy hp] with t ht ht'
  refine ⟨fun x y => ?_,ht'⟩
  have h := skew_kernel_im e u (X t) (Y t) x y
  rw [ht,Complex.zero_im] at h
  rcases hs with rfl | rfl
  · exact sub_eq_zero.mp h.symm
  · exact congrArg Neg.neg (sub_eq_zero.mp h.symm)

end Pairing

open ComplexFiberBundle.Geometry.PeriodMaps.DirectImage.RealPeriod.Cohomology.Curve
open ComplexFiberBundle.Geometry.PeriodMaps.CurveRank

variable {Γ : Type*} (e : Perm k) (u : Fin (k+k) → Γ → ℝ)

/-- Complex coordinates on the real graph frame. -/
def ofReal (x : H) : Two k :=
  (fun i => (x.1 i : ℂ), fun i => (x.2 i : ℂ))

/-- Real periods in the original column order. -/
def realSum : H →ₗ[ℝ] (Γ → ℝ) where
  toFun x := ∑ i, mergePair e x i • u i
  map_add' x y := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    have h : mergePair e (x+y) i = mergePair e x i + mergePair e y i := by
      unfold mergePair
      cases e i <;> rfl
    rw [h,add_smul]
  map_smul' a x := by
    rw [RingHom.id_apply,Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    have h : mergePair e (a • x) i = a * mergePair e x i := by
      unfold mergePair
      cases e i <;> rfl
    rw [h,mul_smul]

theorem merge_complex (x y : H) (i : Fin (k+k)) :
    mergePair e (ofReal x + Complex.I • ofReal y) i =
      (mergePair (A := ℝ) e x i : ℂ) + Complex.I * (mergePair (A := ℝ) e y i : ℂ) := by
  unfold mergePair
  cases e i <;> rfl

theorem realSum_kernel (X : L) (Y : Lˣ) (x : H) :
    ∑ i, mergePair e (ofReal x + Complex.I • ofReal (J X Y x)) i • (fun a => (u i a : ℂ)) =
      kernelPeriod (realSum e u) X Y x := by
  funext a
  simp only [kernelPeriod,realSum,LinearMap.coe_mk,AddHom.coe_mk,Finset.sum_apply,
    Pi.smul_apply,smul_eq_mul,Complex.ofReal_sum,Complex.ofReal_mul,Finset.mul_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [merge_complex]
  ring

/-- In a fixed frame it suffices to check the bilinear relations
on the complex linear combinations of its real period columns. -/
theorem polarize_columns {g : ℕ} (a : Fin g × Bool → Γ)
    {T : Type*} [TopologicalSpace T] {s : T} (X : T → L) (Y : T → Lˣ)
    (hx : ContinuousAt X s) (hy : ContinuousAt Y s) :
    let z := fun t (x : H) =>
      ∑ i, mergePair e (ofReal x + Complex.I • ofReal (J (X t) (Y t) x)) i •
        (fun b => (u i b : ℂ))
    (∀ᶠ t in 𝓝 s, ∀ x y, symplecticSum a (z t x) (z t y) = 0) →
    (∀ x, symplecticSum a (fun b => conj (z s x b)) (z s x) = 0 → x = 0) →
    ∃ S : Form, (S = realPair a (realSum e u) ∨ S = -realPair a (realSum e u)) ∧
      (∀ x y, S x y = -S y x) ∧ ∀ᶠ t in 𝓝 s, Compatible S (X t) (Y t) := by
  intro z hi hn
  apply local_polarization a (realSum e u) X Y hx hy
  · simpa only [z,realSum_kernel] using hi
  · simpa only [z,realSum_kernel] using hn

end NonlinearHodge.PaperGeometry.PeriodCoordinates.Polarized
end
