import NonlinearBKNMorphism.Cohomology.Transgression.FiberChartIntegral
import NonlinearBKNMorphism.Analysis.Integration.Stokes
import NonlinearBKNMorphism.Cohomology.Transgression.FiberSlots

/-!
# Exterior differentiation under a fiber integral in one chart

Horizontal arguments precede the fixed vertical vectors. The terms
differentiating in the fiber directions integrate to zero, leaving the
exterior derivative in the base variables.
-/

noncomputable section
namespace NonlinearBKNMorphism.Bochner.SubmersionAtlas

open MeasureTheory Set Filter
open scoped ContDiff Topology

variable {E : Type*} {d r : ℕ}

private theorem omit_zero (v : Fin d → E) (a : Fin (r+1) → E) :
    slots v a ∘ (0 : Fin (d+r+1)).succAbove =
      slots v (a ∘ (0 : Fin (r+1)).succAbove) := by
  funext i
  simp only [Function.comp_apply, Fin.succAbove_zero, slots_succ]

private theorem omit_succ (v : Fin d → E) (a : Fin (r+2) → E) (i : Fin (d+r+1)) :
    slots v a ∘ i.succ.succAbove =
      Fin.cons (a 0) (slots v (a ∘ Fin.succ) ∘ i.succAbove) := by
  funext j
  cases j using Fin.cases with
  | zero => simp only [Function.comp_apply, Fin.succ_succAbove_zero, slots_zero, Fin.cons_zero]
  | succ j =>
    simp only [Function.comp_apply, Fin.succ_succAbove_succ, slots_succ, Fin.cons_succ]

private theorem omit_succ_base (v : Fin d → E) (a : Fin (r+2) → E) (i : Fin (r+1)) :
    slots v (a ∘ i.succ.succAbove) =
      Fin.cons (a 0) (slots v ((a ∘ Fin.succ) ∘ i.succAbove)) := by
  have he : (a ∘ i.succ.succAbove) ∘ Fin.succ = (a ∘ Fin.succ) ∘ i.succAbove := by
    funext j
    simp only [Function.comp_apply, Fin.succ_succAbove_succ]
  rw [slots, he, Function.comp_apply, Fin.succ_succAbove_zero]

private theorem signed_head {m : ℕ} (f : Fin (m+1) → ℝ) :
    (∑ i : Fin (m+1), (-1 : ℝ) ^ (i : ℕ) * f i) =
      f 0 - ∑ i : Fin m, (-1 : ℝ) ^ (i : ℕ) * f i.succ := by
  rw [Fin.sum_univ_succ]
  simp [pow_succ, sub_eq_add_neg]

private theorem sum_slots (v : Fin d → E) (a : Fin (r+1) → E)
    (T : E → (Fin (d+r) → E) → ℝ) (hT : ∀ j w, T (v j) w = 0) :
    (∑ i : Fin (d+r+1), (-1 : ℝ) ^ (i : ℕ) *
        T (slots v a i) (slots v a ∘ i.succAbove)) =
      ∑ i : Fin (r+1), (-1 : ℝ) ^ (i : ℕ) * T (a i) (slots v (a ∘ i.succAbove)) := by
  induction r with
  | zero =>
    rw [signed_head, Fin.sum_univ_one, slots_zero, omit_zero]
    simp only [Fin.cons_succ, slots, hT, mul_zero, Finset.sum_const_zero, sub_zero,
      Fin.val_zero, pow_zero, one_mul]
  | succ r ih =>
    rw [signed_head, signed_head (fun i : Fin (r+2) => T (a i) (slots v (a ∘ i.succAbove))),
      slots_zero, omit_zero]
    simp only [slots_succ, omit_succ, omit_succ_base]
    exact congrArg (_ - ·) (ih (a ∘ Fin.succ) (fun u w => T u (Fin.cons (a 0) w))
      (fun j w => hT j _))

variable {B V : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace V] [BorelSpace V]
    (ν : Measure V) [ν.IsAddHaarMeasure] {U : Set B}

theorem fderiv_slice {h : B × V → ℝ} (hc : HasCompactSupport h)
    (ho : IsOpen U) (hr : ∀ t : B × V, t.1 ∈ U → ContDiffAt ℝ ∞ h t)
    (y : B) (hy : y ∈ U) (u : B) :
    fderiv ℝ (slice ν h) y u = ∫ z, fderiv ℝ h (y, z) (u, 0) ∂ν := by
  let K := Prod.snd '' tsupport h
  have hk : IsCompact K := hc.image continuous_snd
  have he : slice ν h = fun b => ∫ z in K, h (b, z) ∂ν := by
    funext b
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz => by
      by_contra hn
      exact hz ⟨(b, z), subset_tsupport _ hn, rfl⟩)).symm
  let H := fun (b : B) (z : V) => h (b, z)
  have hs : ContDiffOn ℝ 1 (Function.uncurry H) (U ×ˢ K) :=
    fun t ht => ((hr t ht.1).of_le (by simp)).contDiffWithinAt
  let L := fun z => fderiv ℝ (fun b => H b z) y
  have hd : HasFDerivAt (fun b => ∫ z in K, h (b, z) ∂ν) (∫ z in K, L z ∂ν) y :=
    hasFDerivAt_integral_of_contDiffOn (ho.mem_nhds hy) hk hk.measure_lt_top.ne
      (Set.Subset.refl _) hs
  have hL : ContinuousOn L K :=
    (hs.fderiv_left ho (n := 0)).continuousOn.comp
      (f := fun z : V => (y, z)) (continuous_const.prodMk continuous_id).continuousOn
      (fun z hz => ⟨hy, hz⟩)
  rw [he, hd.fderiv, ContinuousLinearMap.integral_apply (hL.integrableOn_compact hk)]
  have hv (z : V) : L z u = fderiv ℝ h (y, z) (u, 0) := by
    have hd' := ((hr (y, z) hy).differentiableAt (by simp)).hasFDerivAt.comp y
      ((hasFDerivAt_id (𝕜 := ℝ) y).prodMk (hasFDerivAt_const z y))
    exact DFunLike.congr_fun hd'.fderiv u
  simp_rw [hv]
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro z hz
  by_contra hn
  exact hz ⟨(y, z), (tsupport_fderiv_apply_subset ℝ (u, 0)) (subset_tsupport _ hn), rfl⟩

private theorem slice_integrable {h : B × V → ℝ} (hc : HasCompactSupport h)
    (hr : ∀ t : B × V, t.1 ∈ U → ContDiffAt ℝ ∞ h t)
    (y : B) (hy : y ∈ U) (a : B × V) :
    Integrable (fun z => fderiv ℝ h (y, z) a) ν := by
  have hs : Continuous (fun z => fderiv ℝ h (y, z) a) := by
    refine continuous_iff_continuousAt.mpr fun z => ?_
    exact (((hr (y, z) hy).continuousAt_fderiv (by simp)).comp
      (continuousAt_const.prodMk_nhds continuousAt_id)).clm_apply continuousAt_const
  exact hs.integrable_of_hasCompactSupport (slice_compact_of_compact (hc.fderiv_apply ℝ a) y)

variable [FiniteDimensional ℝ V]

private theorem vertical_zero {h : B × V → ℝ} (hc : HasCompactSupport h)
    (hr : ∀ t : B × V, t.1 ∈ U → ContDiffAt ℝ ∞ h t)
    (y : B) (hy : y ∈ U) (a : V) :
    (∫ z, fderiv ℝ h (y, z) (0, a) ∂ν) = 0 := by
  let g := fun z => h (y, z)
  have hg : ContDiff ℝ 1 g := by
    refine contDiff_iff_contDiffAt.mpr fun z => ?_
    exact ((hr (y, z) hy).of_le (by simp)).comp z (contDiffAt_const.prodMk contDiffAt_id)
  have he (z : V) : fderiv ℝ h (y, z) (0, a) = fderiv ℝ g z a := by
    have hd := ((hr (y, z) hy).differentiableAt (by simp)).hasFDerivAt.comp z
      ((hasFDerivAt_const y z).prodMk (hasFDerivAt_id (𝕜 := ℝ) z))
    exact (DFunLike.congr_fun hd.fderiv a).symm
  simp_rw [he]
  exact chart_stokes ν g a hg (slice_compact_of_compact hc y)

variable {α : B × V → (B × V) [⋀^Fin (d+r)]→L[ℝ] ℝ}

/-- The exterior derivative commutes with integration along a single
fiber chart. Only smoothness over the open base domain is used.
The vertical tuple need not be a basis. -/
theorem slice_extDeriv (e : Fin d → V) (hc : HasCompactSupport α) (ho : IsOpen U)
    (hr : ∀ t : B × V, t.1 ∈ U → ContDiffAt ℝ ∞ α t)
    (y : B) (hy : y ∈ U) (u : Fin (r+1) → B) :
    slice ν (fun t => extDeriv α t (slots (fun j => (0, e j)) (fun i => (u i, 0)))) y =
      ∑ i : Fin (r+1), (-1 : ℝ) ^ (i : ℕ) *
        fderiv ℝ (slice ν (fun t => α t (slots (fun j => (0, e j))
          (fun l => (u (i.succAbove l), 0))))) y (u i) := by
  let v (j : Fin d) : B × V := (0, e j)
  let a (i : Fin (r+1)) : B × V := (u i, 0)
  let s := slots v a
  let H (w : Fin (d+r) → B × V) (t : B × V) := α t w
  have hH (w : Fin (d+r) → B × V) : HasCompactSupport (H w) := by
    apply hc.of_isClosed_subset (isClosed_tsupport _)
    apply closure_minimal _ (isClosed_tsupport _)
    intro t ht
    refine subset_tsupport _ fun hn => ht ?_
    change α t w = 0
    rw [hn]
    rfl
  have hs (w : Fin (d+r) → B × V) (t : B × V) (ht : t.1 ∈ U) :
      ContDiffAt ℝ ∞ (H w) t :=
    (ContinuousAlternatingMap.apply ℝ _ ℝ w).contDiff.contDiffAt.comp t (hr t ht)
  let T (c : B × V) (w : Fin (d+r) → B × V) := ∫ z, fderiv ℝ (H w) (y, z) c ∂ν
  have ht (j : Fin d) (w : Fin (d+r) → B × V) : T (v j) w = 0 :=
    vertical_zero ν (hH w) (hs w) y hy (e j)
  have hd (z : V) : extDeriv α (y, z) s =
      ∑ i : Fin (d+r+1), (-1 : ℝ) ^ (i : ℕ) *
        fderiv ℝ (H (s ∘ i.succAbove)) (y, z) (s i) := by
    rw [extDeriv_apply ((hr (y, z) hy).differentiableAt (by simp))]
    simp only [zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
    rfl
  change (∫ z, extDeriv α (y, z) s ∂ν) = _
  simp_rw [hd]
  rw [integral_finsetSum]
  · simp only [integral_const_mul]
    refine (sum_slots v a T ht).trans ?_
    refine Finset.sum_congr rfl fun i _ => congrArg (_ * ·) ?_
    exact (fderiv_slice ν (hH _) ho (hs _) y hy (u i)).symm
  · intro i _
    exact (slice_integrable ν (hH _) (hs _) y hy (s i)).const_mul _

end NonlinearBKNMorphism.Bochner.SubmersionAtlas

