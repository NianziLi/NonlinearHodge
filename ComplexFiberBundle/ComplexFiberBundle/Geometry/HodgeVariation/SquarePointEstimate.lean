import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Linarith
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff
namespace ComplexFiberBundle.Geometry.HodgeVariation.SobolevPoint
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

abbrev seg := Icc (0:ℝ) 1
abbrev box := seg ×ˢ seg

private lemma unit_const (a : ℝ) : (∫ _ in seg, a) = a := by
  rw [setIntegral_const,Real.volume_real_Icc]
  simp

private lemma sq_average (g : ℝ → ℝ) (hg : ContinuousOn g seg) :
    (∫ t in seg, g t) ^ 2 ≤ ∫ t in seg, (g t)^2 := by
  let a := ∫ t in seg, g t
  have hi : IntegrableOn g seg := hg.integrableOn_compact isCompact_Icc
  have hq : IntegrableOn (fun t => g t ^ 2) seg :=
    (hg.pow 2).integrableOn_compact isCompact_Icc
  have hc : IntegrableOn (fun _ => a ^ 2) seg :=
    continuousOn_const.integrableOn_compact isCompact_Icc
  have h : (∫ t in seg, (2*a)*g t) ≤ ∫ t in seg, g t ^ 2 + a ^ 2 :=
    integral_mono (hi.const_mul _) (hq.add hc) (fun t => by
      change 2 * a * g t ≤ g t ^ 2 + a ^ 2
      nlinarith [sq_nonneg (a - g t)])
  rw [integral_const_mul,integral_add hq hc,unit_const] at h
  change 2 * a * a ≤ _ + a ^ 2 at h
  change a^2 ≤ _
  nlinarith

lemma segment_estimate (f g : ℝ → V) (df : ∀ t ∈ seg, HasDerivAt f (g t) t)
    (hg : ContinuousOn g seg) (s : ℝ) (hs : s ∈ seg) :
    ‖f s‖ ^ 2 ≤ 2 * ∫ t in seg, ‖f t‖ ^ 2 + ‖g t‖ ^ 2 := by
  have hf : ContinuousOn f seg := fun t ht => (df t ht).continuousAt.continuousWithinAt
  have hif : IntegrableOn (fun t => ‖f t‖) seg := hf.norm.integrableOn_compact isCompact_Icc
  have hig : IntegrableOn (fun t => ‖g t‖) seg := hg.norm.integrableOn_compact isCompact_Icc
  let c := ∫ t in seg, ‖g t‖
  have hb (t : ℝ) (ht : t ∈ seg) : ‖f s‖ ≤ c + ‖f t‖ := by
    have hs' : uIcc t s ⊆ seg := uIcc_subset_Icc ht hs
    have he : (∫ x in t..s, g x) = f s - f t :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x hx => df x (hs' hx)) (hg.mono hs').intervalIntegrable
    refine (norm_le_norm_sub_add _ _).trans (add_le_add_left ?_ _)
    rw [← he]
    exact intervalIntegral.norm_integral_le_integral_norm_uIoc.trans
      (setIntegral_mono_set hig (ae_of_all _ (fun x => norm_nonneg _))
        (ae_of_all _ (fun _ hx => hs' (uIoc_subset_uIcc hx))))
  have hic : IntegrableOn (fun _ => c) seg :=
    continuousOn_const.integrableOn_compact isCompact_Icc
  have hi : (∫ _ in seg, ‖f s‖) ≤ ∫ t in seg, c + ‖f t‖ :=
    setIntegral_mono_on (continuousOn_const.integrableOn_compact isCompact_Icc)
      (hic.add hif) measurableSet_Icc hb
  rw [unit_const,integral_add hic hif,unit_const] at hi
  have hk := pow_le_pow_left₀ (norm_nonneg _) hi 2
  have h2f : IntegrableOn (fun t => ‖f t‖ ^ 2) seg :=
    (hf.norm.pow 2).integrableOn_compact isCompact_Icc
  have h2g : IntegrableOn (fun t => ‖g t‖ ^ 2) seg :=
    (hg.norm.pow 2).integrableOn_compact isCompact_Icc
  rw [integral_add h2f h2g]
  have hf' := sq_average _ hf.norm
  have hg' : c^2 ≤ ∫ t in seg, ‖g t‖ ^ 2 := sq_average _ hg.norm
  nlinarith [sq_nonneg (c - ∫ t in seg, ‖f t‖)]


omit [CompleteSpace V] [NormedSpace ℝ V] in
private lemma along_vertical {f : ℝ × ℝ → V} (h : ContinuousOn f box)
    (x : ℝ) (hx : x ∈ seg) : ContinuousOn (fun t => f (x,t)) seg :=
  h.comp (continuousOn_const.prodMk continuousOn_id) (fun _ ht => ⟨hx,ht⟩)

omit [CompleteSpace V] [NormedSpace ℝ V] in
private lemma along_horizontal {f : ℝ × ℝ → V} (h : ContinuousOn f box)
    (y : ℝ) (hy : y ∈ seg) : ContinuousOn (fun t => f (t,y)) seg :=
  h.comp (continuousOn_id.prodMk continuousOn_const) (fun _ ht => ⟨ht,hy⟩)

def fourSquares (f g h k : ℝ × ℝ → V) (p : ℝ × ℝ) : ℝ :=
  (‖f p‖ ^ 2 + ‖h p‖ ^ 2) + (‖g p‖ ^ 2 + ‖k p‖ ^ 2)

theorem square_estimate (f g h k : ℝ × ℝ → V)
    (cf : ContinuousOn f box) (cg : ContinuousOn g box)
    (ch : ContinuousOn h box) (ck : ContinuousOn k box)
    (dx : ∀ x ∈ seg, ∀ y ∈ seg, HasDerivAt (fun t => f (t,y)) (g (x,y)) x)
    (dy : ∀ x ∈ seg, ∀ y ∈ seg, HasDerivAt (fun t => f (x,t)) (h (x,y)) y)
    (dxy : ∀ x ∈ seg, ∀ y ∈ seg, HasDerivAt (fun t => g (x,t)) (k (x,y)) y)
    (p : ℝ × ℝ) (hp : p ∈ box) :
    ‖f p‖ ^ 2 ≤ 4 * ∫ t in box, fourSquares f g h k t := by
  let F := fourSquares f g h k
  have cF : ContinuousOn F box := ((cf.norm.pow 2).add (ch.norm.pow 2)).add
    ((cg.norm.pow 2).add (ck.norm.pow 2))
  have hF : IntegrableOn F box (volume.prod volume) :=
    cF.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hi : Integrable (fun x => ∫ y in seg, F (x,y)) (volume.restrict seg) := by
    have hm : Integrable F ((volume.restrict seg).prod (volume.restrict seg)) := by
      rw [Measure.prod_restrict]
      exact hF
    exact hm.integral_prod_left
  have hvert (x : ℝ) (hx : x ∈ seg) :
      ‖f (x,p.2)‖ ^ 2 + ‖g (x,p.2)‖ ^ 2 ≤ 2 * ∫ y in seg, F (x,y) := by
    have h₁ := segment_estimate _ _ (dy x hx) (along_vertical ch x hx) p.2 hp.2
    have h₂ := segment_estimate _ _ (dxy x hx) (along_vertical ck x hx) p.2 hp.2
    have hi₁ : IntegrableOn (fun y => ‖f (x,y)‖^2 + ‖h (x,y)‖^2) seg :=
      (((along_vertical cf x hx).norm.pow 2).add
        ((along_vertical ch x hx).norm.pow 2)).integrableOn_compact isCompact_Icc
    have hi₂ : IntegrableOn (fun y => ‖g (x,y)‖^2 + ‖k (x,y)‖^2) seg :=
      (((along_vertical cg x hx).norm.pow 2).add
        ((along_vertical ck x hx).norm.pow 2)).integrableOn_compact isCompact_Icc
    unfold F fourSquares
    rw [integral_add hi₁ hi₂,mul_add]
    exact add_le_add h₁ h₂
  have hz : IntegrableOn (fun x => ‖f (x,p.2)‖ ^ 2 + ‖g (x,p.2)‖ ^ 2) seg :=
    (((along_horizontal cf p.2 hp.2).norm.pow 2).add
      ((along_horizontal cg p.2 hp.2).norm.pow 2)).integrableOn_compact isCompact_Icc
  have h := setIntegral_mono_on hz (hi.const_mul 2) measurableSet_Icc hvert
  rw [integral_const_mul] at h
  have h₀ := segment_estimate _ _ (fun x hx => dx x hx p.2 hp.2)
    (along_horizontal cg p.2 hp.2) p.1 hp.1
  rw [Measure.volume_eq_prod,setIntegral_prod F hF]
  change ‖f (p.1,p.2)‖ ^ 2 ≤ _
  linarith


abbrev Plane := ℝ × ℝ
abbrev ex : Plane := (1,0)
abbrev ey : Plane := (0,1)
def partialAt (u : Plane) (f : Plane → V) (p : Plane) := fderiv ℝ f p u

omit [CompleteSpace V] in
lemma partial_smooth {f : Plane → V} {p : Plane} {n : ℕ∞ω}
    (h : ContDiffAt ℝ (n+1) f p) (u : Plane) :
    ContDiffAt ℝ n (partialAt u f) p :=
  (h.fderiv_right le_rfl).clm_apply contDiffAt_const

omit [CompleteSpace V] in
lemma horizontal_derivative {f : Plane → V} {x y : ℝ}
    (hf : DifferentiableAt ℝ f (x,y)) :
    HasDerivAt (fun t => f (t,y)) (partialAt ex f (x,y)) x :=
  hf.hasFDerivAt.comp_hasDerivAt x ((hasDerivAt_id' x).prodMk (hasDerivAt_const _ y))

omit [CompleteSpace V] in
lemma vertical_derivative {f : Plane → V} {x y : ℝ}
    (hf : DifferentiableAt ℝ f (x,y)) :
    HasDerivAt (fun t => f (x,t)) (partialAt ey f (x,y)) y :=
  hf.hasFDerivAt.comp_hasDerivAt y ((hasDerivAt_const y x).prodMk (hasDerivAt_id' y))

theorem smooth_square_estimate (f : Plane → V)
    (h : ∀ p ∈ box, ContDiffAt ℝ 2 f p) (p : Plane) (hp : p ∈ box) :
    ‖f p‖ ^ 2 ≤ 4 * ∫ t in box,
      fourSquares f (partialAt ex f) (partialAt ey f) (partialAt ey (partialAt ex f)) t := by
  have h1 (u : Plane) (x : Plane) (hx : x ∈ box) : ContDiffAt ℝ 1 (partialAt u f) x :=
    partial_smooth (n:=1) (h x hx) u
  have h2 (x : Plane) (hx : x ∈ box) :
      ContDiffAt ℝ 0 (partialAt ey (partialAt ex f)) x :=
    partial_smooth (n:=0) (h1 ex x hx) ey
  apply square_estimate
  · exact fun x hx => (h x hx).continuousAt.continuousWithinAt
  · exact fun x hx => (h1 ex x hx).continuousAt.continuousWithinAt
  · exact fun x hx => (h1 ey x hx).continuousAt.continuousWithinAt
  · exact fun x hx => (h2 x hx).continuousAt.continuousWithinAt
  · exact fun x hx y hy => horizontal_derivative ((h (x,y) ⟨hx,hy⟩).differentiableAt (by norm_num))
  · exact fun x hx y hy => vertical_derivative ((h (x,y) ⟨hx,hy⟩).differentiableAt (by norm_num))
  · exact fun x hx y hy => vertical_derivative ((h1 ex (x,y) ⟨hx,hy⟩).differentiableAt (by norm_num))
  · exact hp

end ComplexFiberBundle.Geometry.HodgeVariation.SobolevPoint
end
