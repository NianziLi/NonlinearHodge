import ComplexFiberBundle.Geometry.HodgeVariation.LocalPeriodTwist

noncomputable section
open Filter
open scoped Topology

namespace NonlinearHodge.PaperGeometry.PeriodCoordinates.Polarized

variable {k : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
local notation "R" => (Fin k → ℝ)
local notation "H" => (R × R)
local notation "C" => Coordinates R
local notation "L" => FamilyEnd k

def re : C →L[ℝ] H :=
  let p := ContinuousLinearMap.fst ℝ R R
  (p.comp (ContinuousLinearMap.fst ℝ H H)).prod (p.comp (ContinuousLinearMap.snd ℝ H H))

def im : C →L[ℝ] H :=
  let p := ContinuousLinearMap.snd ℝ R R
  (p.comp (ContinuousLinearMap.fst ℝ H H)).prod (p.comp (ContinuousLinearMap.snd ℝ H H))

def join (r s : H) : C := ((r.1,s.1),(r.2,s.2))

@[simp] theorem re_join (r s : H) : re (join r s) = r := rfl
@[simp] theorem im_join (r s : H) : im (join r s) = s := rfl
@[simp] theorem join_parts (u : C) : join (re u) (im u) = u := rfl
@[simp] theorem re_B (v : C) : re (B v) = -im v := rfl
@[simp] theorem im_B (v : C) : im (B v) = re v := rfl

variable (X : FamilyEnd k) (Y : (FamilyEnd k)ˣ)


theorem inv_val (v : R) : (Y⁻¹).val (Y.val v) = v := by
  change ((Y⁻¹ * Y).val v) = v
  rw [inv_mul_cancel]
  rfl

theorem val_inv (v : R) : Y.val ((Y⁻¹).val v) = v := by
  change ((Y * Y⁻¹).val v) = v
  rw [mul_inv_cancel]
  rfl

/-- The real period quotient map v ↦ π v₁ + v₂, unpacked. -/
def project (v : H) : H := (v.2 + X v.1,Y.val v.1)

theorem project_injective : Function.Injective (project X Y) := by
  rintro ⟨a,b⟩ ⟨c,d⟩ h
  obtain ⟨h1,h2⟩ : b + X a = d + X c ∧ Y.val a = Y.val c := Prod.mk.inj h
  have e : a = c := (ContinuousLinearEquiv.ofUnit Y).injective h2
  subst c
  exact Prod.ext rfl (add_right_cancel h1)

theorem project_J (v : H) :
    project X Y (J X Y v) = (-(project X Y v).2,(project X Y v).1) := by
  simp [project,J_apply,val_inv,neg_add_rev]
  abel

theorem J_sq (v : H) : J X Y (J X Y v) = -v := by
  apply project_injective X Y
  rw [project_J,project_J]
  simp [project]
  abel

def logCoord : C ≃ₗ[ℝ] C :=
  periodLinearEquiv (ContinuousLinearEquiv.ofUnit Y).toLinearEquiv X.toLinearMap

theorem log_A (v : C) : logCoord X Y (A Y v) = B (logCoord X Y v) :=
  period_complex _ _ _

theorem log_re_B (v : C) : re (logCoord X Y (B v)) = J X Y (re (logCoord X Y v)) := by
  apply project_injective X Y
  have he (w : C) : project X Y (re (logCoord X Y w)) = w.1 := by
    change (w.1.1 - X ((Y⁻¹).val w.1.2) + X ((Y⁻¹).val w.1.2),
      Y.val ((Y⁻¹).val w.1.2)) = _
    rw [sub_add_cancel,val_inv]
  rw [project_J,he,he]
  rfl

theorem log_im_B (v : C) : im (logCoord X Y (B v)) = -J X Y (im (logCoord X Y v)) := by
  have he (w : C) : im (logCoord X Y w) =
      (-w.2.1,X w.2.1 - Y.val w.2.2) := rfl
  rw [he,he,J_apply]
  change (- -v.2.2,X (-v.2.2) - Y.val v.2.1) = _
  simp only [map_neg,Prod.neg_mk,neg_neg]
  rw [show X v.2.1 - Y.val v.2.2 + -X v.2.1 = -Y.val v.2.2 by abel,map_neg,inv_val]
  simp only [map_neg,neg_neg]
  congr 1
  abel

variable (S : ((Fin k → ℝ) × (Fin k → ℝ)) →L[ℝ] ((Fin k → ℝ) × (Fin k → ℝ)) →L[ℝ] ℝ)

def hodge : H →L[ℝ] H →L[ℝ] ℝ := S.comp (J X Y)

def logMetric (v w : C) :=
  hodge X Y S (re v) (re w) + hodge X Y S (im v) (im w)

def metric (v w : C) :=
  logMetric X Y S (logCoord X Y v) (logCoord X Y w)

theorem hodge_J (hs : ∀ x y, S x y = -S y x) (hc : Compatible S X Y) (v w : H) :
    hodge X Y S (J X Y v) (J X Y w) = hodge X Y S v w := by
  change S (J X Y (J X Y v)) (J X Y w) = S (J X Y v) w
  rw [J_sq,map_neg,neg_apply,hs v,neg_neg,hc.symm]

theorem logMetric_nonneg (hc : Compatible S X Y) (v : H) : 0 ≤ hodge X Y S v v := by
  by_cases h : v = 0
  · simp [h]
  exact (hc.pos v h).le

theorem metric_pos (hc : Compatible S X Y) {v : C} (hv : v ≠ 0) :
    0 < metric X Y S v v := by
  let u := logCoord X Y v
  by_cases hr : re u = 0
  · have hi : im u ≠ 0 := by
      intro he
      apply hv
      apply (logCoord X Y).injective
      rw [map_zero]
      exact (join_parts u).symm.trans (by rw [hr,he]; rfl)
    exact add_pos_of_nonneg_of_pos (logMetric_nonneg X Y S hc _) (hc.pos _ hi)
  exact add_pos_of_pos_of_nonneg (hc.pos _ hr) (logMetric_nonneg X Y S hc _)

theorem metric_A (v w : C) : metric X Y S (A Y v) (A Y w) = metric X Y S v w := by
  simp only [metric,log_A,logMetric,re_B,im_B,map_neg,neg_apply,neg_neg]
  exact add_comm _ _

theorem metric_B (hs : ∀ x y, S x y = -S y x) (hc : Compatible S X Y) (v w : C) :
    metric X Y S (B v) (B w) = metric X Y S v w := by
  simp only [metric,logMetric,log_re_B,log_im_B,map_neg,neg_apply,neg_neg,
    hodge_J X Y S hs hc]

theorem metric_beta (hs : ∀ x y, S x y = -S y x) (hc : Compatible S X Y) (v w : C) :
    metric X Y S (beta Y v) (beta Y w) = metric X Y S v w := by
  let K := (A Y).comp B
  have hk (a b : C) : metric X Y S (K a) (K b) = metric X Y S a b :=
    (metric_A X Y S (B a) (B b)).trans (metric_B X Y S hs hc a b)
  have skew : metric X Y S (K v) w = -metric X Y S v (K w) := by
    rw [← hk (K v) w,show K (K v) = -v from
      HitchinTwist.product_square (A Y) B (structureA_sq _) structureB_sq (anti Y) v]
    simp only [metric,logMetric,map_neg,neg_apply]
    abel
  have sm (c : ℝ) (a b : C) :
      metric X Y S (c • a) (c • b) = c * c * metric X Y S a b := by
    simp only [metric,logMetric,map_smul,smul_apply,smul_eq_mul]
    ring
  have ad (a b d e : C) :
      metric X Y S (a+b) (d+e) = metric X Y S a d + metric X Y S a e +
        metric X Y S b d + metric X Y S b e := by
    simp only [metric,logMetric,map_add,add_apply]
    abel
  change metric X Y S ((Real.sqrt 2)⁻¹ • (v + K v)) ((Real.sqrt 2)⁻¹ • (w + K w)) = _
  rw [sm, ad, skew, hk, ← mul_inv, Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  ring

end NonlinearHodge.PaperGeometry.PeriodCoordinates.Polarized
