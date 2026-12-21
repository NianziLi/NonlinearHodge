import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatFrozenOperator
import Mathlib.Analysis.Calculus.ContDiff.Comp

noncomputable section
open Filter Topology
set_option maxHeartbeats 2400000
open scoped ContDiff
namespace ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parametrix

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]

/-- The moving frame has continuous inverse without a separate
regularity assumption on the inverse coefficients. -/
theorem inverseFrame_continuous (A : E → E ≃L[ℝ] E)
    (ha : Continuous (fun x => (A x).toContinuousLinearMap)) :
    Continuous (fun x => (A x).symm.toContinuousLinearMap) := by
  have he : (fun x => (A x).symm.toContinuousLinearMap) =
      ContinuousLinearMap.inverse ∘ (fun x => (A x).toContinuousLinearMap) := by
    funext x
    exact (ContinuousLinearMap.inverse_equiv (A x)).symm
  rw [he,continuous_iff_continuousAt]
  intro z
  have hi : (A z).toContinuousLinearMap.IsInvertible := ⟨A z,rfl⟩
  have h : ContDiffAt ℝ ∞ ContinuousLinearMap.inverse (A z).toContinuousLinearMap :=
    hi.contDiffAt_map_inverse
  exact h.continuousAt.comp (f := fun x => (A x).toContinuousLinearMap) ha.continuousAt

theorem weight_continuous (A : E → E ≃L[ℝ] E)
    (ha : Continuous (fun x => (A x).toContinuousLinearMap)) :
    Continuous (weight A) :=
  (ContinuousLinearMap.continuous_det.comp (inverseFrame_continuous A ha)).abs

/-- A uniform operator bound controls all frozen Jacobians. -/
theorem weight_bound (A : E → E ≃L[ℝ] E) {L : ℝ}
    (h : ∀ y, ‖(A y).symm.toContinuousLinearMap‖ ≤ L) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y, weight A y ≤ C := by
  let J := fun B : E →L[ℝ] E => |B.det|
  have hj : Continuous J := ContinuousLinearMap.continuous_det.abs
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0 : E →L[ℝ] E) L).bddAbove_image hj.continuousOn
  refine ⟨max 0 C,le_max_left _ _,fun y => le_trans (hC ?_) (le_max_right _ _)⟩
  exact ⟨(A y).symm.toContinuousLinearMap, by simpa [Metric.mem_closedBall] using h y, rfl⟩

omit [FiniteDimensional ℝ E] in
/-- Partial spatial derivatives vary smoothly with both arguments. -/
private lemma partial_space {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {t : ℝ} {x : E} {f : ℝ → E → F}
    (h : ContDiffAt ℝ ∞ (fun p : E × ℝ => f p.2 p.1) (x,t)) :
    ContDiffAt ℝ ∞ (fun p : E × ℝ => fderiv ℝ (f p.2) p.1) (x,t) := by
  have hh : ContDiffAt ℝ ∞ (Function.uncurry (fun p : E × ℝ => f p.2)) ((x,t),x) := by
    have hp : ContDiffAt ℝ ∞ (fun q : (E × ℝ) × E => (q.2,q.1.2)) ((x,t),x) :=
      contDiffAt_snd.prodMk contDiffAt_fst.snd
    have hq := h.comp ((x,t),x) hp
    exact hq
  exact hh.fderiv contDiffAt_fst (by simp)

theorem frozen_continuous (A : E → E ≃L[ℝ] E)
    (ha : Continuous (fun x => (A x).toContinuousLinearMap))
    {t : ℝ} (ht : 0 < t) (x y : E) :
    ContinuousAt (fun p : ℝ × E × E => frozen A p.1 p.2.1 p.2.2) (t,x,y) := by
  have hr : Continuous (fun p : ℝ × E × E => (A p.2.2).symm (p.2.1 - p.2.2)) :=
    ((inverseFrame_continuous A ha).comp continuous_snd.snd).clm_apply
      (continuous_snd.fst.sub continuous_snd.snd)
  have hk := (kernel_smooth ht ((A y).symm (x-y))).continuousAt.comp
    (f := fun p : ℝ × E × E => ((A p.2.2).symm (p.2.1 - p.2.2),p.1))
    ((hr.prodMk continuous_fst).continuousAt (x := (t,x,y)))
  exact ((weight_continuous A ha).comp continuous_snd.snd).continuousAt.mul hk

variable {ι : Type*} [Fintype ι]

/-- Joint continuity of the actual differential residual away from time zero. -/
theorem defect_continuous (e : OrthonormalBasis ι ℝ E) (A : E → E ≃L[ℝ] E)
    (b : E → E) (ha : Continuous (fun x => (A x).toContinuousLinearMap))
    (hb : Continuous b) {t : ℝ} (ht : 0 < t) (x y : E) :
    ContinuousAt (fun p : ℝ × E × E => defect e A b p.1 p.2.1 p.2.2) (t,x,y) := by
  let r := fun p : ℝ × E × E => (A p.2.2).symm (p.2.1-p.2.2)
  let v := fun (i : ι) (p : ℝ × E × E) => (A p.2.2).symm (A p.2.1 (e i))
  let u := fun p : ℝ × E × E => (A p.2.2).symm (b p.2.1)
  let D := fun p : ℝ × E × E => fderiv ℝ (kernel p.1) (r p)
  let H := fun p : ℝ × E × E => fderiv ℝ (fderiv ℝ (kernel p.1)) (r p)
  have hi : Continuous (fun p : ℝ × E × E => (A p.2.2).symm.toContinuousLinearMap) :=
    (inverseFrame_continuous A ha).comp continuous_snd.snd
  have hr : Continuous r := hi.clm_apply (continuous_snd.fst.sub continuous_snd.snd)
  have hv (i : ι) : Continuous (v i) :=
    hi.clm_apply ((ha.comp continuous_snd.fst).clm_apply continuous_const)
  have hu : Continuous u := hi.clm_apply (hb.comp continuous_snd.fst)
  have hd := partial_space (f := kernel) (kernel_smooth ht (r (t,x,y)))
  have hh := partial_space (f := fun s => fderiv ℝ (kernel s)) hd
  have hd' : ContinuousAt D (t,x,y) :=
    hd.continuousAt.comp (f := fun p => (r p,p.1)) ((hr.prodMk continuous_fst).continuousAt (x := (t,x,y)))
  have hh' : ContinuousAt H (t,x,y) :=
    hh.continuousAt.comp (f := fun p => (r p,p.1)) ((hr.prodMk continuous_fst).continuousAt (x := (t,x,y)))
  have hs : ContinuousAt (fun p : ℝ × E × E =>
      ∑ i, (H p (e i) (e i) - H p (v i p) (v i p))) (t,x,y) := by
    apply tendsto_finsetSum
    intro i _
    exact ((hh'.clm_apply continuousAt_const).clm_apply continuousAt_const).sub
      ((hh'.clm_apply (hv i).continuousAt).clm_apply (hv i).continuousAt)
  have hw : Continuous (fun p : ℝ × E × E => weight A p.2.2) :=
    (weight_continuous A ha).comp continuous_snd.snd
  apply (hw.continuousAt.mul (hs.sub (hd'.clm_apply hu.continuousAt))).congr
  have h : ∀ᶠ p : ℝ × E × E in 𝓝 (t,x,y), 0 < p.1 :=
    continuous_fst.continuousAt.eventually (lt_mem_nhds ht)
  filter_upwards [h] with p hp
  exact (defect_formula e A b hp p.2.1 p.2.2).symm

end ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parametrix
end
