import ComplexFiberBundle.Geometry.HodgeVariation.SquarePointEstimate
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.InnerProductSpace.PiL2

noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff ENNReal
namespace ComplexFiberBundle.Geometry.HodgeVariation.SobolevPoint

abbrev μ : Measure Plane := volume.restrict box
abbrev Data := PiLp 2 (fun _ : Fin 6 => Lp ℂ 2 μ)

/-- Complex coefficients of class C² at every point of the closed
square. Values away from the square disappear under the L² map. -/
def coefficients : Submodule ℂ (Plane → ℂ) where
  carrier := {f | ∀ p ∈ box, ContDiffAt ℝ 2 f p}
  zero_mem' := fun _ _ => contDiffAt_const
  add_mem' hf hg := fun p hp => (hf p hp).add (hg p hp)
  smul_mem' c _ hf := fun p hp => (hf p hp).const_smul c

def row (f : Plane → ℂ) (k : Fin 6) : Plane → ℂ :=
  ![f, partialAt ey f, partialAt ex f, partialAt ey (partialAt ex f),
    partialAt ex (partialAt ex f), partialAt ey (partialAt ey f)] k

lemma row_cont (f : coefficients) (k : Fin 6) : ContinuousOn (row f.val k) box := by
  intro p hp
  have hd (u : Plane) := partial_smooth (n:=1) (f.property p hp) u
  have hd₂ (u v : Plane) := partial_smooth (n:=0) (hd u) v
  fin_cases k
  · exact (f.property p hp).continuousAt.continuousWithinAt
  · exact (hd ey).continuousAt.continuousWithinAt
  · exact (hd ex).continuousAt.continuousWithinAt
  · exact (hd₂ ex ey).continuousAt.continuousWithinAt
  · exact (hd₂ ex ex).continuousAt.continuousWithinAt
  · exact (hd₂ ey ey).continuousAt.continuousWithinAt

lemma row_add (f g : coefficients) (p : Plane) (hp : p ∈ box) (k : Fin 6) :
    row (f.val+g.val) k p = row f.val k p + row g.val k p := by
  have hd (u : Plane) : partialAt u (f.val+g.val) =ᶠ[𝓝 p]
      partialAt u f.val + partialAt u g.val := by
    filter_upwards [(f.property p hp).eventually (by simp),
      (g.property p hp).eventually (by simp)] with x hf hg
    unfold partialAt
    rw [fderiv_add (hf.differentiableAt (by norm_num)) (hg.differentiableAt (by norm_num))]
    rfl
  have hd₂ (u v : Plane) : partialAt v (partialAt u (f.val+g.val)) p =
      partialAt v (partialAt u f.val) p + partialAt v (partialAt u g.val) p := by
    rw [partialAt,(hd u).fderiv_eq,fderiv_add
      ((partial_smooth (n:=1) (f.property p hp) u).differentiableAt (by norm_num))
      ((partial_smooth (n:=1) (g.property p hp) u).differentiableAt (by norm_num))]
    rfl
  fin_cases k
  · rfl
  · exact (hd ey).eq_of_nhds
  · exact (hd ex).eq_of_nhds
  · exact hd₂ ex ey
  · exact hd₂ ex ex
  · exact hd₂ ey ey

lemma row_smul (c : ℂ) (f : coefficients) (p : Plane) (hp : p ∈ box) (k : Fin 6) :
    row (c • f.val) k p = c • row f.val k p := by
  have hd (u : Plane) : partialAt u (c • f.val) =ᶠ[𝓝 p] c • partialAt u f.val := by
    filter_upwards [(f.property p hp).eventually (by simp)] with x hf
    unfold partialAt
    rw [fderiv_const_smul (hf.differentiableAt (by norm_num))]
    rfl
  have hd₂ (u v : Plane) : partialAt v (partialAt u (c • f.val)) p =
      c • partialAt v (partialAt u f.val) p := by
    rw [partialAt,(hd u).fderiv_eq,fderiv_const_smul
      ((partial_smooth (n:=1) (f.property p hp) u).differentiableAt (by norm_num))]
    rfl
  fin_cases k
  · rfl
  · exact (hd ey).eq_of_nhds
  · exact (hd ex).eq_of_nhds
  · exact hd₂ ex ey
  · exact hd₂ ex ex
  · exact hd₂ ey ey

lemma compact_box : IsCompact box := isCompact_Icc.prod isCompact_Icc

lemma row_integrable (f : coefficients) (k : Fin 6) :
    Integrable (fun p => ‖row f.val k p‖ ^ 2) μ :=
  ((row_cont f k).norm.pow 2).integrableOn_compact compact_box

lemma row_lp (f : coefficients) (k : Fin 6) : MemLp (row f.val k) 2 μ :=
  (memLp_two_iff_integrable_sq_norm
    ((row_cont f k).aestronglyMeasurable compact_box.measurableSet)).mpr (row_integrable f k)

def jet : coefficients →ₗ[ℂ] Data where
  toFun f := WithLp.toLp 2 (fun k => (row_lp f k).toLp _)
  map_add' f g := by
    apply PiLp.ext
    intro k
    change (row_lp (f+g) k).toLp _ = (row_lp f k).toLp _ + (row_lp g k).toLp _
    rw [← MemLp.toLp_add]
    apply MemLp.toLp_congr
    filter_upwards [ae_restrict_mem (μ := volume) compact_box.measurableSet] with p hp
    exact row_add f g p hp k
  map_smul' c f := by
    apply PiLp.ext
    intro k
    change (row_lp (c • f) k).toLp _ = c • (row_lp f k).toLp _
    rw [← MemLp.toLp_const_smul]
    apply MemLp.toLp_congr
    filter_upwards [ae_restrict_mem (μ := volume) compact_box.measurableSet] with p hp
    exact row_smul c f p hp k


lemma component_norm_sq (f : coefficients) (k : Fin 6) :
    ‖(jet f) k‖ ^ 2 = ∫ t in box, ‖row f.val k t‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(row_lp f k).coeFn_toLp] with t ht
  change inner ℝ (((row_lp f k).toLp _) t) (((row_lp f k).toLp _) t) = _
  rw [ht,real_inner_self_eq_norm_sq]

theorem evaluation_bound (f : coefficients) (p : Plane) (hp : p ∈ box) :
    ‖f.val p‖ ≤ 2 * ‖jet f‖ := by
  have h := smooth_square_estimate f.val f.property p hp
  have hsum : (∫ t in box,
      fourSquares f.val (partialAt ex f.val) (partialAt ey f.val)
        (partialAt ey (partialAt ex f.val)) t) =
      ‖(jet f) 0‖^2 + ‖(jet f) 1‖^2 + (‖(jet f) 2‖^2 + ‖(jet f) 3‖^2) := by
    simp only [component_norm_sq]
    rw [← integral_add (row_integrable f 0) (row_integrable f 1),
      ← integral_add (row_integrable f 2) (row_integrable f 3)]
    exact integral_add ((row_integrable f 0).add (row_integrable f 1))
      ((row_integrable f 2).add (row_integrable f 3))
  rw [hsum] at h
  have hq : ‖f.val p‖ ^ 2 ≤ (2 * ‖jet f‖)^2 := by
    rw [mul_pow,PiLp.norm_sq_eq_of_L2,Fin.sum_univ_six]
    linarith [sq_nonneg ‖(jet f) 4‖,sq_nonneg ‖(jet f) 5‖]
  exact le_of_sq_le_sq hq (mul_nonneg (by norm_num) (norm_nonneg _))

end ComplexFiberBundle.Geometry.HodgeVariation.SobolevPoint
end
