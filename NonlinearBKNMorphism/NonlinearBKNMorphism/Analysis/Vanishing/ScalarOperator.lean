import NonlinearBKNMorphism.Analysis.Bochner.MetricVolume
import NonlinearBKNMorphism.Geometry.Coupling.GlobalPlots
import Mathlib.Topology.Order.Compact

/-!
# The scalar differential in the intrinsic operator norm

In a real tangent trivialization the metric unit ball varies with the point.
Instead, take the supremum on the fixed closed unit ball of the model. The
denominator below agrees with the usual quadratic quotient on the sphere
and keeps the quotient continuous at zero, also in dimension zero.
-/

noncomputable section
namespace NonlinearBKNMorphism.Vanishing.Scalar

open Bochner Coupling.Global Bundle Filter Set
open scoped Manifold Topology ContDiff

variable {B S : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [TopologicalSpace S] [ChartedSpace B S] [IsManifold 𝓘(ℝ,B) ∞ S]
    (g : MetricTensor B S) (f : S → ℂ)

/-- Squared operator norm of the real differential against the given metric. -/
def operatorSq (s : S) : ℝ :=
  sSup ((fun v : B => ‖D B ℂ f s v‖ ^ 2) '' {v | g.form s v v ≤ 1})

theorem operatorSq_nonneg (s : S) : 0 ≤ operatorSq g f s := by
  apply Real.sSup_nonneg
  rintro _ ⟨v,_,rfl⟩
  exact sq_nonneg _

theorem operatorSq_le (s : S) {C : ℝ}
    (h : ∀ v, g.form s v v ≤ 1 → ‖D B ℂ f s v‖ ^ 2 ≤ C) (_hC : 0 ≤ C) :
    operatorSq g f s ≤ C := by
  refine csSup_le ⟨_, 0, ?_, rfl⟩ ?_
  · change g.form s 0 0 ≤ 1
    simp
  · rintro _ ⟨v,hv,rfl⟩
    exact h v hv

section Model

private def ratio (A : LinearMap.BilinForm ℝ B) (L : B →ₗ[ℝ] ℂ) (v : B) :=
  ‖L v‖ ^ 2 / max (A v v) (1 - ‖v‖)

private theorem denominator_pos (A : LinearMap.BilinForm ℝ B)
    (ha : ∀ v, v ≠ 0 → 0 < A v v) (v : B) : 0 < max (A v v) (1 - ‖v‖) := by
  by_cases hv : v = 0
  · simp [hv]
  · exact lt_of_lt_of_le (ha v hv) (le_max_left _ _)

private theorem ratio_mem (A : LinearMap.BilinForm ℝ B) (L : B →ₗ[ℝ] ℂ)
    (ha : ∀ v, v ≠ 0 → 0 < A v v) (v : B) :
    ratio A L v ∈ (fun w : B => ‖L w‖ ^ 2) '' {w | A w w ≤ 1} := by
  let d := max (A v v) (1 - ‖v‖)
  have hd : 0 < d := denominator_pos A ha v
  let c := (Real.sqrt d)⁻¹
  have he : c ^ 2 = d⁻¹ := by rw [show c = (Real.sqrt d)⁻¹ from rfl, inv_pow, Real.sq_sqrt hd.le]
  refine ⟨c • v,?_,?_⟩
  · change A (c • v) (c • v) ≤ 1
    rw [map_smul A c v, LinearMap.smul_apply, map_smul (A v) c v, smul_eq_mul, smul_eq_mul,
      ← mul_assoc, ← sq, he, inv_mul_le_iff₀ hd, mul_one]
    exact le_max_left _ _
  · change ‖L (c • v)‖ ^ 2 = ‖L v‖ ^ 2 / d
    rw [map_smul, norm_smul, Real.norm_of_nonneg (by dsimp [c]; positivity : 0 ≤ c),
      mul_pow, he, div_eq_mul_inv, mul_comm]

private theorem ratio_ge (A : LinearMap.BilinForm ℝ B) (L : B →ₗ[ℝ] ℂ)
    (ha : ∀ v, v ≠ 0 → 0 < A v v) (v : B) (h : A v v ≤ 1) :
    ∃ w ∈ Metric.closedBall (0 : B) 1, ‖L v‖ ^ 2 ≤ ratio A L w := by
  by_cases hv : v = 0
  · exact ⟨0, Metric.mem_closedBall_self zero_le_one, by simp [hv,ratio]⟩
  let c : ℝ := ‖v‖⁻¹
  have hc : 0 < c := inv_pos.mpr (norm_pos_iff.mpr hv)
  have he : ‖c • v‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg hc.le]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)
  refine ⟨c • v, ?_, ?_⟩
  · rw [Metric.mem_closedBall, dist_zero_right, he]
  · have hp := ha v hv
    rw [ratio, he, sub_self, map_smul A c v, LinearMap.smul_apply, map_smul (A v) c v, smul_eq_mul,
      smul_eq_mul, ← mul_assoc, ← sq, max_eq_left (by positivity), map_smul, norm_smul,
      Real.norm_of_nonneg hc.le, mul_pow, mul_div_mul_left _ _ (by positivity : c ^ 2 ≠ 0)]
    exact (le_div_iff₀ hp).mpr (mul_le_of_le_one_right (sq_nonneg _) h)

variable [FiniteDimensional ℝ B]

private theorem ratio_max (A : LinearMap.BilinForm ℝ B) (L : B →ₗ[ℝ] ℂ)
    (ha : ∀ v, v ≠ 0 → 0 < A v v) (hc : Continuous (ratio A L)) :
    IsGreatest ((fun w : B => ‖L w‖ ^ 2) '' {w | A w w ≤ 1})
      (sSup (ratio A L '' Metric.closedBall (0 : B) 1)) := by
  let _ := FiniteDimensional.proper ℝ B
  have hK := (isCompact_closedBall (0 : B) 1).image hc
  have hm := hK.isGreatest_sSup ⟨_,0,Metric.mem_closedBall_self zero_le_one,rfl⟩
  constructor
  · obtain ⟨v,_,hv⟩ := hm.1
    rw [← hv]
    exact ratio_mem A L ha v
  · rintro _ ⟨v,hv,rfl⟩
    obtain ⟨w,hw,h⟩ := ratio_ge A L ha v hv
    exact le_trans h (hm.2 ⟨w,hw,rfl⟩)

private theorem continuous_linear_eval {T R : Type*} [TopologicalSpace T]
    [NormedAddCommGroup R] [NormedSpace ℝ R] (L : T → B →ₗ[ℝ] R)
    (hL : ∀ v : B, Continuous fun t => L t v) (p : T → B) (hp : Continuous p) :
    Continuous fun t => L t (p t) := by
  let b := Module.finBasis ℝ B
  have hc : Continuous fun t => ∑ i, b.coord i (p t) • L t (b i) :=
    continuous_finsetSum _ fun i _ =>
      ((b.coord i).continuous_of_finiteDimensional.comp hp).smul (hL _)
  apply hc.congr
  intro t
  simpa only [Module.Basis.coord_apply, map_sum, map_smul] using
    congrArg (L t) (b.sum_repr (p t))

private theorem continuous_ratio {T : Type*} [TopologicalSpace T]
    (A : T → LinearMap.BilinForm ℝ B) (L : T → B →ₗ[ℝ] ℂ)
    (ha : ∀ t v, v ≠ 0 → 0 < A t v v)
    (hA : ∀ v w, Continuous fun t => A t v w)
    (hL : ∀ v, Continuous fun t => L t v) :
    Continuous fun p : T × B => ratio (A p.1) (L p.1) p.2 := by
  have hl : Continuous fun p : T × B => L p.1 p.2 :=
    continuous_linear_eval (fun p : T × B => L p.1)
      (fun v => (hL v).comp continuous_fst) Prod.snd continuous_snd
  have hd : Continuous fun p : T × B => A p.1 p.2 p.2 := by
    apply continuous_linear_eval (fun p : T × B => A p.1 p.2) _ Prod.snd continuous_snd
    intro w
    exact continuous_linear_eval (fun p : T × B => (A p.1).flip w)
      (fun v => (hA v w).comp continuous_fst) Prod.snd continuous_snd
  exact (hl.norm.pow 2).div (hd.max (continuous_const.sub continuous_snd.norm))
    fun p => (denominator_pos (A p.1) (ha p.1) p.2).ne'

private theorem operatorSq_frame (s : S) (P : B →ₗ[ℝ] B) (hP : Function.Bijective P)
    (hc : Continuous (ratio ((g.form s).comp P P) ((D B ℂ f s).toLinearMap.comp P))) :
    IsGreatest ((fun w : B => ‖D B ℂ f s w‖ ^ 2) '' {w | g.form s w w ≤ 1})
      (sSup (ratio ((g.form s).comp P P) ((D B ℂ f s).toLinearMap.comp P) ''
        Metric.closedBall (0 : B) 1)) := by
  have hp : ∀ v, v ≠ 0 → 0 < (g.form s).comp P P v v := by
    intro v hv
    exact g.pos s (P v) (fun h => hv (hP.1 (h.trans (map_zero P).symm)))
  have h := ratio_max _ _ hp hc
  constructor
  · obtain ⟨v,hv,h⟩ := h.1
    exact ⟨P v, hv, h⟩
  · rintro _ ⟨v,hv,rfl⟩
    obtain ⟨w,rfl⟩ := hP.2 v
    exact h.2 ⟨w,hv,rfl⟩

private theorem operatorSq_continuousOn (U : Set S) (P : S → B →ₗ[ℝ] B)
    (hP : ∀ y : U, Function.Bijective (P y.val))
    (hA : ∀ v w, Continuous (fun y : U => g.form y.val (P y.val v) (P y.val w)))
    (hL : ∀ v, Continuous (fun y : U => D B ℂ f y.val (P y.val v))) :
    ContinuousOn (operatorSq g f) U := by
  let A := fun y : U => (g.form y.val).comp (P y.val) (P y.val)
  let L := fun y : U => (D B ℂ f y.val).toLinearMap.comp (P y.val)
  have ha (y : U) (v : B) (hv : v ≠ 0) : 0 < A y v v :=
    g.pos y.val (P y.val v) (fun h => hv ((hP y).1 (h.trans (map_zero _).symm)))
  have hc := continuous_ratio A L ha hA hL
  let _ := FiniteDimensional.proper ℝ B
  rw [continuousOn_iff_continuous_domRestrict]
  apply ((isCompact_closedBall (0 : B) 1).continuous_sSup
    (f := fun y : U => ratio (A y) (L y)) hc).congr
  intro y
  have h : Continuous (ratio (A y) (L y)) :=
    hc.comp (f := fun v : B => (y,v)) (continuous_const.prodMk continuous_id)
  exact (operatorSq_frame g f y.val (P y.val) (hP y) h).csSup_eq.symm

end Model

variable [FiniteDimensional ℝ B]

local notation "IS" => 𝓘(ℝ,B)
local notation "TS" => TangentBundle 𝓘(ℝ,B) S

/-- Smooth scalar functions have a continuous squared intrinsic operator norm. -/
theorem operatorSq_continuous (hf : ContMDiff IS 𝓘(ℝ,ℂ) ∞ f) :
    Continuous (operatorSq g f) := by
  rw [continuous_iff_continuousAt]
  intro x
  let T := trivializationAt B (TangentSpace IS : S → Type _) x
  let P : S → B →ₗ[ℝ] B := fun y => (T.symmL ℝ y).toLinearMap
  let U := T.baseSet
  let A := fun y : U => (g.form y.val).comp (P y.val) (P y.val)
  let L := fun y : U => (D B ℂ f y.val).toLinearMap.comp (P y.val)
  have hP (y : U) : Function.Bijective (P y.val) :=
    ⟨Function.LeftInverse.injective (T.continuousLinearMapAt_symmL (R := ℝ) y.property),
     fun v => ⟨T.continuousLinearMapAt ℝ y.val v, T.symmL_continuousLinearMapAt y.property v⟩⟩
  have hp (v : B) (y : U) : ContinuousAt (fun z => (⟨z,P z v⟩ : TS)) y.val := by
    apply (T.continuousAt_symm_prodMk_left (v := v) y.property).congr_of_eventuallyEq
    filter_upwards [T.open_baseSet.mem_nhds y.property] with z hz
    change (⟨z,T.symmL ℝ z v⟩ : TS) = _
    rw [T.symmL_apply (R := ℝ) hz, T.mk_symm hz]
  have hA (v w : B) : Continuous (fun y => A y v w) := by
    apply continuous_iff_continuousAt.mpr
    intro y
    exact (g.regular y.val (fun z => P z v) (fun z => P z w) (hp v y) (hp w y)).comp
      continuousAt_subtype_val
  have hL (v : B) : Continuous (fun y => L y v) := by
    apply continuous_iff_continuousAt.mpr
    intro y
    have ht := (hf.continuous_tangentMap (by simp)).continuousAt.comp (hp v y)
    have hk := (FiberBundle.continuousAt_totalSpace ℂ _).mp ht
    have h : ContinuousAt (fun z => D B ℂ f z (P z v)) y.val := by
      simpa only [trivializationAt_model_space_apply] using! hk.2
    exact h.comp continuousAt_subtype_val
  have hs := operatorSq_continuousOn g f U P hP hA hL
  exact hs.continuousAt (T.open_baseSet.mem_nhds (mem_baseSet_trivializationAt _ _ x))

end NonlinearBKNMorphism.Vanishing.Scalar
