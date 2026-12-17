import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

noncomputable section
open Filter Set Topology MeasureTheory Metric
open scoped ContDiff NNReal Asymptotics
namespace ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic

set_option maxHeartbeats 2400000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {U : E → ℝ} {x : E} {D : Set E}

section Measure
variable [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

/-- Rademacher's theorem applied to the derivative on a countable subcover. -/
theorem alex_local_ae (hl : ∀ z ∈ D, ∃ V, ∃ L : ℝ≥0, IsOpen V ∧ z ∈ V ∧ V ⊆ D ∧
    DifferentiableOn ℝ U V ∧ LipschitzOnWith L (fderiv ℝ U) V) :
    ∀ᵐ x ∂μ, x ∈ D → DifferentiableAt ℝ (fderiv ℝ U) x := by
  choose! V L ho hv _ _ hL using hl
  obtain ⟨S,hs,hc,hcov⟩ := TopologicalSpace.countable_cover_nhdsWithin
    (s := D) (f := V) (fun z hz => mem_nhdsWithin_of_mem_nhds ((ho z hz).mem_nhds (hv z hz)))
  have ha : ∀ᵐ x ∂μ, ∀ z ∈ S, x ∈ V z → DifferentiableWithinAt ℝ (fderiv ℝ U) (V z) x :=
    (ae_ball_iff hc).mpr fun z hz => (hL z (hs hz)).ae_differentiableWithinAt_of_mem
  filter_upwards [ha] with x hx hxd
  obtain ⟨z,hz,hv⟩ := mem_iUnion₂.mp (hcov hxd)
  exact (hx z hz hv).differentiableAt ((ho z (hs hz)).mem_nhds hv)

/-- The Hessian exists almost everywhere in the open domain of a locally C¹,¹ function. -/
theorem alex_ae (hD : IsOpen D) (hd : DifferentiableOn ℝ U D)
    (hl : LocallyLipschitzOn D (fderiv ℝ U)) :
    ∀ᵐ x ∂μ, x ∈ D → DifferentiableAt ℝ (fderiv ℝ U) x := by
  apply alex_local_ae μ
  intro z hz
  obtain ⟨L,V,hV,hL⟩ := hl hz
  rw [hD.nhdsWithin_eq hz] at hV
  exact ⟨interior V ∩ D,L,isOpen_interior.inter hD,⟨mem_interior_iff_mem_nhds.mpr hV,hz⟩,
    inter_subset_right,hd.mono inter_subset_right,hL.mono (inter_subset_left.trans interior_subset)⟩

end Measure

/-- Pull back the Euclidean form without changing the given norm on E. -/
def alexForm (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] :
    E →L[ℝ] E →L[ℝ] ℝ :=
  let T := (toEuclidean (E := E)).toContinuousLinearMap
  (innerSL ℝ).bilinearComp T T

theorem alexForm_self (v : E) : alexForm E v v = ‖toEuclidean v‖ ^ 2 :=
  real_inner_self_eq_norm_sq (toEuclidean v)

theorem alexForm_symm (v w : E) : alexForm E v w = alexForm E w v :=
  real_inner_comm (toEuclidean w) (toEuclidean v)

theorem alexForm_pos {v : E} (hv : v ≠ 0) : 0 < alexForm E v v := by
  rw [alexForm_self]
  exact pow_pos (norm_pos_iff.mpr ((map_ne_zero_iff _ toEuclidean.injective).mpr hv)) _

theorem alexForm_bound (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] :
    ∃ c : ℝ, 0 < c ∧ ∀ v : E, ‖v‖^2 ≤ c * alexForm E v v := by
  let T := (toEuclidean (E := E)).symm.toContinuousLinearMap
  refine ⟨‖T‖ ^ 2 + 1,by positivity,fun v => ?_⟩
  have hv : ‖v‖ ≤ ‖T‖ * ‖toEuclidean v‖ := by
    simpa only [T,ContinuousLinearEquiv.coe_coe,ContinuousLinearEquiv.symm_apply_apply] using
      T.le_opNorm (toEuclidean v)
  rw [alexForm_self]
  calc
    ‖v‖^2 ≤ (‖T‖ * ‖toEuclidean v‖)^2 := pow_le_pow_left₀ (norm_nonneg _) hv _
    _ ≤ (‖T‖ ^ 2 + 1) * ‖toEuclidean v‖ ^ 2 := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (sq_nonneg _)

private def polyForm (U : E → ℝ) (x : E) (ε : ℝ) : E →L[ℝ] E →L[ℝ] ℝ :=
  fderiv ℝ (fderiv ℝ U) x + ε • alexForm E

/-- Taylor polynomial with a signed Euclidean quadratic perturbation. -/
def contactPoly (U : E → ℝ) (x : E) (ε : ℝ) (y : E) : ℝ :=
  U x + fderiv ℝ U x (y-x) + (1/2 : ℝ) * polyForm U x ε (y-x) (y-x)

theorem contactPoly_self (U : E → ℝ) (x : E) (ε : ℝ) :
    contactPoly U x ε x = U x := by simp [contactPoly]

theorem contactPoly_smooth (U : E → ℝ) (x : E) (ε : ℝ) :
    ContDiff ℝ ∞ (contactPoly U x ε) := by
  have h : ContDiff ℝ ∞ (fun y : E => y-x) := contDiff_id.sub contDiff_const
  exact (contDiff_const.add ((fderiv ℝ U x).contDiff.comp h)).add
    (contDiff_const.mul (((polyForm U x ε).contDiff.comp h).clm_apply h))

private def symmPart (A : E →L[ℝ] E →L[ℝ] ℝ) : E →L[ℝ] E →L[ℝ] ℝ :=
  (1/2 : ℝ) • (A + A.flip)

private theorem contactPoly_deriv (U : E → ℝ) (x : E) (ε : ℝ) (z : E) :
    HasFDerivAt (contactPoly U x ε)
      (fderiv ℝ U x + symmPart (polyForm U x ε) (z-x)) z := by
  let Q := polyForm U x ε
  let L := fderiv ℝ U x
  have hz : HasFDerivAt (fun y : E => y-x) (ContinuousLinearMap.id ℝ E) z :=
    (hasFDerivAt_id z).sub_const x
  have hL : HasFDerivAt (fun y => L (y-x)) L z := by
    simpa only [Function.comp_def,ContinuousLinearMap.comp_id] using L.hasFDerivAt.comp z hz
  have hQ : HasFDerivAt (fun y => Q (y-x)) Q z := by
    simpa only [Function.comp_def,ContinuousLinearMap.comp_id] using Q.hasFDerivAt.comp z hz
  have h : HasFDerivAt (fun y => Q (y-x) (y-x)) (Q (z-x) + Q.flip (z-x)) z := by
    simpa using hQ.clm_apply hz
  exact (hL.const_add (U x)).add (h.const_mul (1/2 : ℝ))

private theorem contactPoly_second (U : E → ℝ) (x : E) (ε : ℝ) (z : E) :
    fderiv ℝ (fderiv ℝ (contactPoly U x ε)) z = symmPart (polyForm U x ε) := by
  let A := symmPart (polyForm U x ε)
  have hz : HasFDerivAt (fun y : E => y-x) (ContinuousLinearMap.id ℝ E) z :=
    (hasFDerivAt_id z).sub_const x
  have hA : HasFDerivAt (fun y => A (y-x)) A z := by
    simpa only [Function.comp_def,ContinuousLinearMap.comp_id] using A.hasFDerivAt.comp z hz
  rw [show fderiv ℝ (contactPoly U x ε) = fun y => fderiv ℝ U x + A (y-x)
    from funext (fun y => (contactPoly_deriv U x ε y).fderiv)]
  exact (hA.const_add (fderiv ℝ U x)).fderiv

theorem contactPoly_hessian (U : E → ℝ) (x : E) (ε : ℝ) (z v : E) :
    fderiv ℝ (fderiv ℝ (contactPoly U x ε)) z v v =
      fderiv ℝ (fderiv ℝ U) x v v + ε * alexForm E v v := by
  rw [contactPoly_second]
  simp only [symmPart,polyForm,add_apply,smul_apply,
    ContinuousLinearMap.flip_apply,smul_eq_mul]
  ring

omit [FiniteDimensional ℝ E] in
private theorem alex_deriv_nhds (hD : D ∈ 𝓝 x) (hd : DifferentiableOn ℝ U D) :
    ∀ᶠ y in 𝓝 x, HasFDerivAt U (fderiv ℝ U y) y := by
  filter_upwards [isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.mpr hD)] with y hy
  exact ((hd y (interior_subset hy)).differentiableAt
    (mem_interior_iff_mem_nhds.mp hy)).hasFDerivAt

omit [FiniteDimensional ℝ E] in
theorem alex_symm (hD : D ∈ 𝓝 x) (hd : DifferentiableOn ℝ U D)
    (hx : DifferentiableAt ℝ (fderiv ℝ U) x) (v w : E) :
    fderiv ℝ (fderiv ℝ U) x v w = fderiv ℝ (fderiv ℝ U) x w v :=
  second_derivative_symmetric_of_eventually (alex_deriv_nhds hD hd) hx.hasFDerivAt v w

private theorem symmPart_polyForm (hD : D ∈ 𝓝 x) (hd : DifferentiableOn ℝ U D)
    (hx : DifferentiableAt ℝ (fderiv ℝ U) x) (ε : ℝ) :
    symmPart (polyForm U x ε) = polyForm U x ε := by
  ext v w
  simp only [symmPart,polyForm,add_apply,smul_apply,
    ContinuousLinearMap.flip_apply,smul_eq_mul]
  rw [alex_symm hD hd hx v w, alexForm_symm v w]
  ring

theorem contactPoly_hessian_pair (hD : D ∈ 𝓝 x) (hd : DifferentiableOn ℝ U D)
    (hx : DifferentiableAt ℝ (fderiv ℝ U) x) (ε : ℝ) (z v w : E) :
    fderiv ℝ (fderiv ℝ (contactPoly U x ε)) z v w =
      fderiv ℝ (fderiv ℝ U) x v w + ε * alexForm E v w := by
  rw [contactPoly_second,symmPart_polyForm hD hd hx]
  rfl

/-- Peano expansion by the mean-value inequality on balls shrinking with the increment. -/
theorem alex_taylor (hD : D ∈ 𝓝 x) (hd : DifferentiableOn ℝ U D)
    (hx : DifferentiableAt ℝ (fderiv ℝ U) x) :
    (fun y => U y - contactPoly U x 0 y) =o[𝓝 x] (fun y => ‖y-x‖^2) := by
  apply Asymptotics.IsLittleO.of_bound
  intro δ hδ
  obtain ⟨r,hr,h⟩ := Metric.eventually_nhds_iff.mp
    ((alex_deriv_nhds hD hd).and (hx.hasFDerivAt.isLittleO.def hδ))
  filter_upwards [ball_mem_nhds x hr] with y hy
  let s := closedBall x ‖y-x‖
  let F := U - contactPoly U x 0
  let A := fun z => fderiv ℝ U z - fderiv ℝ U x - fderiv ℝ (fderiv ℝ U) x (z-x)
  have hs : ∀ z ∈ s, dist z x < r := by
    intro z hz
    apply lt_of_le_of_lt (mem_closedBall.mp hz)
    simpa only [← dist_eq_norm] using mem_ball.mp hy
  have hdF (z : E) (hz : z ∈ s) : HasFDerivWithinAt F (A z) s z := by
    have hdP := contactPoly_deriv U x 0 z
    rw [symmPart_polyForm hD hd hx] at hdP
    have h0 : polyForm U x 0 = fderiv ℝ (fderiv ℝ U) x := by
      ext a b
      simp [polyForm]
    rw [h0] at hdP
    have h' := (h (hs z hz)).1.sub hdP
    rw [← sub_sub] at h'
    exact h'.hasFDerivWithinAt
  have hb (z : E) (hz : z ∈ s) : ‖A z‖ ≤ δ * ‖y-x‖ := by
    apply le_trans (h (hs z hz)).2
    exact mul_le_mul_of_nonneg_left (by simpa only [dist_eq_norm] using mem_closedBall.mp hz) hδ.le
  have hx' : x ∈ s := mem_closedBall_self (norm_nonneg _)
  have hy' : y ∈ s := by simp [s,mem_closedBall,dist_eq_norm]
  have hu := (convex_closedBall x ‖y-x‖).norm_image_sub_le_of_norm_hasFDerivWithin_le
    hdF hb hx' hy'
  rw [Real.norm_of_nonneg (sq_nonneg ‖y-x‖)]
  simpa only [F,Pi.sub_apply,contactPoly_self,sub_self,sub_zero,sq,mul_assoc] using hu

theorem contactPoly_eq (U : E → ℝ) (x : E) (ε : ℝ) (y : E) :
    contactPoly U x ε y = contactPoly U x 0 y + ε / 2 * alexForm E (y-x) (y-x) := by
  simp only [contactPoly,polyForm,add_apply,smul_apply,smul_eq_mul]
  ring

/-- Strict upper and lower smooth tests, valid on a common punctured neighbourhood. -/
theorem quadratic_support (hD : D ∈ 𝓝 x) (hd : DifferentiableOn ℝ U D)
    (hx : DifferentiableAt ℝ (fderiv ℝ U) x) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ y in 𝓝[≠] x, contactPoly U x (-ε) y < U y ∧ U y < contactPoly U x ε y := by
  obtain ⟨c,hc,hb⟩ := alexForm_bound E
  let δ := ε / (4*c)
  have hδ : 0 < δ := by unfold δ; positivity
  have hδc : δ*c = ε/4 := by unfold δ; field_simp
  filter_upwards [((alex_taylor hD hd hx).def hδ).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with y hy hyx
  have hp : 0 < alexForm E (y-x) (y-x) :=
    alexForm_pos (sub_ne_zero.mpr (show y ≠ x from hyx))
  have hh : |U y - contactPoly U x 0 y| ≤ ε / 4 * alexForm E (y-x) (y-x) := by
    calc
      _ ≤ δ * ‖y-x‖^2 := by simpa only [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg ‖y-x‖)] using hy
      _ ≤ δ * (c * alexForm E (y-x) (y-x)) := mul_le_mul_of_nonneg_left (hb _) hδ.le
      _ = _ := by rw [← mul_assoc,hδc]
  rw [contactPoly_eq U x (-ε),contactPoly_eq U x ε]
  obtain ⟨hl,hu⟩ := abs_le.mp hh
  constructor <;> linarith [mul_pos he hp]

/-- Along complex lines the two real second derivatives acquire the signed trace of
the same fixed positive form. -/
theorem contactPoly_complex_trace {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [FiniteDimensional ℝ F] (U : F → ℝ) (x : F) (ε : ℝ) (z v : F) :
    fderiv ℝ (fderiv ℝ (contactPoly U x ε)) z v v +
      fderiv ℝ (fderiv ℝ (contactPoly U x ε)) z (Complex.I • v) (Complex.I • v) =
    fderiv ℝ (fderiv ℝ U) x v v + fderiv ℝ (fderiv ℝ U) x (Complex.I • v) (Complex.I • v) +
      ε * (alexForm F v v + alexForm F (Complex.I • v) (Complex.I • v)) := by
  rw [contactPoly_hessian,contactPoly_hessian]
  ring

/-- A local maximum gives a negative semidefinite second derivative at every
point of second differentiability, without assuming C² regularity nearby. -/
theorem alex_max (hD : D ∈ 𝓝 x) (hd : DifferentiableOn ℝ U D)
    (hx : DifferentiableAt ℝ (fderiv ℝ U) x) (hm : IsLocalMax U x) (v : E) :
    fderiv ℝ (fderiv ℝ U) x v v ≤ 0 := by
  by_contra! hp
  have hv : v ≠ 0 := by
    rintro rfl
    simp at hp
  have hq := alexForm_pos hv
  let ε := fderiv ℝ (fderiv ℝ U) x v v / (2 * alexForm E v v)
  have he : 0 < ε := by unfold ε; positivity
  have hε : ε * alexForm E v v = fderiv ℝ (fderiv ℝ U) x v v / 2 := by
    unfold ε
    field_simp
  have ht : Tendsto (fun t : ℝ => x + t • v) (𝓝 0) (𝓝 x) := by
    have hc : Continuous (fun t : ℝ => x + t • v) :=
      continuous_const.add (continuous_id.smul continuous_const)
    simpa only [zero_smul,add_zero] using hc.tendsto (0 : ℝ)
  have hm' : ∀ᶠ y in 𝓝 x, U y ≤ U x := hm
  have ht' := ht.eventually ((eventually_nhdsWithin_iff.mp
    (quadratic_support hD hd hx he)).and hm')
  obtain ⟨t,⟨hh,hU⟩,ht0⟩ := ((ht'.filter_mono
    (nhdsWithin_le_nhds : 𝓝[≠] (0:ℝ) ≤ 𝓝 0)).and self_mem_nhdsWithin).exists
  have ht0' : t ≠ 0 := ht0
  have hy : x + t • v ≠ x := by
    simpa only [ne_eq,add_eq_left,smul_eq_zero,not_or] using And.intro ht0' hv
  have hu := (hh hy).1.trans_le hU
  have hform : 0 < polyForm U x (-ε) v v := by
    simp only [polyForm,add_apply,smul_apply,smul_eq_mul,neg_mul,hε]
    linarith
  have hg : contactPoly U x (-ε) (x + t • v) =
      U x + (1/2 : ℝ) * t^2 * polyForm U x (-ε) v v := by
    simp only [contactPoly,hm.fderiv_eq_zero,zero_apply,
      add_sub_cancel_left,map_smul,smul_apply,smul_eq_mul]
    ring
  rw [hg] at hu
  exact (not_lt_of_ge (le_add_of_nonneg_right
    (mul_pos (mul_pos (by norm_num) (sq_pos_of_ne_zero ht0')) hform).le)) hu

theorem alex_min (hD : D ∈ 𝓝 x) (hd : DifferentiableOn ℝ U D)
    (hx : DifferentiableAt ℝ (fderiv ℝ U) x) (hm : IsLocalMin U x) (v : E) :
    0 ≤ fderiv ℝ (fderiv ℝ U) x v v := by
  have h : fderiv ℝ (-U) = -fderiv ℝ U := funext fun _ => fderiv_neg
  have hx' : DifferentiableAt ℝ (fderiv ℝ (-U)) x := by
    rw [h]
    exact hx.neg
  have ha := alex_max (U := -U) hD hd.neg hx' hm.neg v
  rw [h,fderiv_neg] at ha
  simpa using ha

/-- Almost every point admits the Taylor expansion and strict tests for all positive
perturbations at once. -/
theorem alex_expansion_ae [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
    [μ.IsAddHaarMeasure] (hD : IsOpen D) (hd : DifferentiableOn ℝ U D)
    (hl : LocallyLipschitzOn D (fderiv ℝ U)) :
    ∀ᵐ x ∂μ, x ∈ D → DifferentiableAt ℝ (fderiv ℝ U) x ∧
      ((fun y => U y - contactPoly U x 0 y) =o[𝓝 x] (fun y => ‖y-x‖^2)) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ y in 𝓝[≠] x,
        contactPoly U x (-ε) y < U y ∧ U y < contactPoly U x ε y := by
  filter_upwards [alex_ae μ hD hd hl] with x hx hxd
  exact ⟨hx hxd,alex_taylor (hD.mem_nhds hxd) hd (hx hxd),
    fun _ he => quadratic_support (hD.mem_nhds hxd) hd (hx hxd) he⟩

end ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic
end
