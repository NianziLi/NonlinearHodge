import Mathlib
import ComplexFiberBundle.Geometry.Mabuchi.EnvelopeTest
import ComplexFiberBundle.Analysis.ComplexAnalysis.MultiComplexRegularity

noncomputable section
open Filter Set Metric
open scoped Topology ContDiff Manifold

namespace ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Uniform two-sided first-order estimates with a common Taylor remainder
on a compact subset of a real smoothness domain. -/
theorem compact_strip_taylor {K U : Set E} (hk : IsCompact K) (ho : IsOpen U)
    (hs : K ⊆ U) {f : E → F} (hf : ContDiffOn ℝ ∞ f U) :
    ∃ C ε : ℝ, 0 < C ∧ 0 < ε ∧ ∀ z ∈ K, ∀ h : E, ‖h‖ ≤ ε →
      z + h ∈ U ∧ z - h ∈ U ∧
      ‖f (z + h) - f z‖ ≤ C * ‖h‖ ∧ ‖f (z - h) - f z‖ ≤ C * ‖h‖ ∧
      ‖(f (z + h) - f z) + (f (z - h) - f z)‖ ≤ C * ‖h‖^2 := by
  obtain ⟨ε,hε,hU⟩ := hk.exists_cthickening_subset_open ho hs
  have hK : IsCompact (cthickening ε K) := hk.cthickening
  have hd : ContDiffOn ℝ ∞ (fderiv ℝ f) U := hf.fderiv_of_isOpen ho (by simp)
  have hdd : ContDiffOn ℝ ∞ (fderiv ℝ (fderiv ℝ f)) U := hd.fderiv_of_isOpen ho (by simp)
  obtain ⟨A,hA⟩ := hK.exists_bound_of_continuousOn (hd.continuousOn.mono hU)
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn (f := fderiv ℝ (fderiv ℝ f))
    (by exact hdd.continuousOn.mono hU)
  let M := max 1 (max A B)
  have hm : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have ha : A ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
  have hb : B ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
  refine ⟨2 * M,ε,by positivity,hε,?_⟩
  intro z hz h hh
  let S := closedBall z ‖h‖
  have sub : S ⊆ cthickening ε K :=
    (closedBall_subset_closedBall hh).trans (closedBall_subset_cthickening hz ε)
  have su : S ⊆ U := sub.trans hU
  have hcv : Convex ℝ S := convex_closedBall z _
  have hz' : z ∈ S := mem_closedBall_self (norm_nonneg _)
  have h₁ : z + h ∈ S := by simp [S,mem_closedBall,dist_eq_norm]
  have h₂ : z - h ∈ S := by simp [S,mem_closedBall,dist_eq_norm,sub_eq_add_neg]
  have df : ∀ x ∈ S, DifferentiableAt ℝ f x := fun x hx =>
    (hf.contDiffAt (ho.mem_nhds (su hx))).differentiableAt (by simp)
  have dd : ∀ x ∈ S, DifferentiableAt ℝ (fderiv ℝ f) x := fun x hx =>
    (hd.contDiffAt (ho.mem_nhds (su hx))).differentiableAt (by simp)
  have lip (y : E) (hy : y ∈ S) : ‖f y - f z‖ ≤ 2 * M * ‖h‖ := by
    have en : ‖y - z‖ ≤ ‖h‖ := by simpa only [mem_closedBall,dist_eq_norm,S] using hy
    exact (hcv.norm_image_sub_le_of_norm_fderiv_le df
      (fun x hx => (hA x (sub hx)).trans ha) hz' hy).trans
        (mul_le_mul (by linarith) en (norm_nonneg _) (by positivity))
  have diff_bound (y : E) (hy : y ∈ S) :
      ‖fderiv ℝ f y - fderiv ℝ f z‖ ≤ M * ‖h‖ := by
    have en : ‖y - z‖ ≤ ‖h‖ := by simpa only [mem_closedBall,dist_eq_norm,S] using hy
    exact (hcv.norm_image_sub_le_of_norm_fderiv_le dd
      (fun x hx => (hB x (sub hx)).trans hb) hz' hy).trans (mul_le_mul_of_nonneg_left en hm.le)
  have tay (y : E) (hy : y ∈ S) :
      ‖f y - f z - fderiv ℝ f z (y-z)‖ ≤ M * ‖h‖^2 := by
    have en : ‖y - z‖ ≤ ‖h‖ := by simpa only [mem_closedBall,dist_eq_norm,S] using hy
    refine (hcv.norm_image_sub_le_of_norm_fderiv_le' df diff_bound hz' hy).trans ?_
    rw [pow_two,← mul_assoc]
    exact mul_le_mul_of_nonneg_left en (by positivity)
  refine ⟨su h₁,su h₂,lip _ h₁,lip _ h₂,?_⟩
  have he : (f (z + h) - f z) + (f (z - h) - f z) =
      (f (z + h) - f z - fderiv ℝ f z (z+h-z)) +
      (f (z - h) - f z - fderiv ℝ f z (z-h-z)) := by
    rw [add_sub_cancel_left,show z - h - z = -h by abel,map_neg]
    abel
  rw [he]
  exact (norm_add_le _ _).trans ((add_le_add (tay _ h₁) (tay _ h₂)).trans (by linarith))

end

open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.Mabuchi.IntegralTransport
open NonlinearHodge.PaperGeometry.MultiComplexRegularity

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y]

private theorem strip_reader (c : Patch n Y) {z : Coord n} (hz : z ∈ c.dom) :
    reader c (c.param z) = z :=
  (Classical.choose_spec (patchInverse c)).1 _ hz

private theorem strip_patch_open (c : Patch n Y) {U : Set (Coord n)}
    (ho : IsOpen U) (hs : U ⊆ c.dom) : IsOpen (c.param '' U) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨z,hz,rfl⟩
  have hy : c.param z ∈ chartSet c := ⟨z,hs hz,rfl⟩
  have h0 : reader c (c.param z) ∈ U := by rwa [strip_reader c (hs hz)]
  filter_upwards [c.openImage.mem_nhds hy,
    (readSpec c hy).2.2.continuousAt (ho.mem_nhds h0)] with y hy' hu
  exact ⟨reader c y,hu,(readSpec c hy').2.1⟩

/-- On a compact set of overlaps, pairs of opposite increments have images
whose sizes are at most linear, and whose sum is at most quadratic. -/
theorem chart_centered_estimates [IsManifold 𝓘(ℂ, Coord n) ∞ Y] [T2Space Y] (c d : Patch n Y)
    {K D : Set (Coord n)} (hk : IsCompact K) (hd : IsCompact D)
    (hkc : K ⊆ c.dom) (hdd : D ⊆ d.dom) :
    ∃ C ε : ℝ, 0 < C ∧ 0 < ε ∧ ∀ z ∈ K, ∀ w ∈ D, c.param z = d.param w →
      ∀ h : Coord n, ‖h‖ ≤ ε → ∃ k : Coord n, w + k ∈ d.dom ∧
        d.param (w+k) = c.param (z+h) ∧ ‖k‖ ≤ C*‖h‖ ∧ ∃ k' : Coord n,
        w + k' ∈ d.dom ∧ d.param (w+k') = c.param (z-h) ∧
        ‖k'‖ ≤ C*‖h‖ ∧ ‖k+k'‖ ≤ C*‖h‖^2 := by
  have hc : ContinuousOn c.param c.dom := fun z hz => (c.hol z hz).continuousAt.continuousWithinAt
  have hD : IsClosed (d.param '' D) :=
    (hd.image_of_continuousOn (fun z hz => (d.hol z (hdd hz)).continuousAt.continuousWithinAt)).isClosed
  obtain ⟨V,hV,he⟩ := _root_.continuousOn_iff'.mp (hc.mono hkc) _ hD.isOpen_compl
  have he' (z : Coord n) (hz : z ∈ K) : c.param z ∈ d.param '' D ↔ z ∈ Vᶜ := by
    have h := Set.ext_iff.mp he z
    simp only [mem_inter_iff,mem_preimage,mem_compl_iff,hz,and_true] at h
    exact (not_not.symm.trans (not_congr h))
  let U := c.dom ∩ c.param ⁻¹' chartSet d
  have ho : IsOpen U := hc.isOpen_inter_preimage c.openDom d.openImage
  have hs : K ∩ Vᶜ ⊆ U := by
    rintro z ⟨hz,hv⟩
    obtain ⟨w,hw,hw'⟩ := (he' z hz).mpr hv
    exact ⟨hkc hz,w,hdd hw,hw'⟩
  let f := changeParam c d
  have hf : ContDiffOn ℝ ∞ f U := differentiableOn_contDiffOn_real ho
    (fun z hz => (transition_data c d hz.1 hz.2).2.1.differentiableWithinAt)
  have hp (z : Coord n) (hz : z ∈ U) : f z ∈ d.dom ∧ d.param (f z) = c.param z :=
    ⟨(readSpec d hz.2).1,(readSpec d hz.2).2.1⟩
  obtain ⟨C,ε,hC,hε,ht⟩ := compact_strip_taylor (hk.inter_right hV.isClosed_compl) ho hs hf
  refine ⟨C,ε,hC,hε,?_⟩
  intro z hz w hw hw' h hh
  have hfw : f z = w := by
    change reader d (c.param z) = w
    rw [hw',strip_reader d (hdd hw)]
  obtain ⟨h₁,h₂,ha,hb,hc'⟩ := ht z ⟨hz,(he' z hz).mp ⟨w,hw,hw'.symm⟩⟩ h hh
  rw [← hfw]
  refine ⟨f (z+h) - f z,?_,?_,ha,f (z-h) - f z,?_,?_,hb,hc'⟩
  · simpa using (hp _ h₁).1
  · simpa using (hp _ h₁).2
  · simpa using (hp _ h₂).1
  · simpa using (hp _ h₂).2

/-- A finite atlas whose central balls cover and whose eightfold closed
balls lie inside the corresponding patch domains. -/
theorem finite_strip_charts (n : ℕ) (Y : Type*) [TopologicalSpace Y]
    [ChartedSpace (Coord n) Y] [MeasurableSpace Y] [IsManifold 𝓘(ℂ, Coord n) ∞ Y]
    [CompactSpace Y] [BorelSpace Y] :
    ∃ (m : ℕ) (c : Fin m → Patch n Y) (x : Fin m → Coord n) (r : Fin m → ℝ),
      (∀ i, 0 < r i) ∧ (∀ i, closedBall (x i) (8*r i) ⊆ (c i).dom) ∧
      ∀ y, ∃ i, y ∈ (c i).param '' ball (x i) (r i) := by
  classical
  have h (y : Y) : ∃ (c : Patch n Y) (x : Coord n) (r : ℝ), 0 < r ∧
      closedBall x (8*r) ⊆ c.dom ∧ y ∈ c.param '' ball x r := by
    obtain ⟨c,_,x,hx,he⟩ := smoothPatchCover (n := n) y
    obtain ⟨ρ,hρ,hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (c.openDom.mem_nhds hx)
    refine ⟨c,x,ρ/8,by positivity,?_,x,mem_ball_self (by positivity),he⟩
    rwa [show 8 * (ρ / 8) = ρ by ring]
  choose c x r hr hs hy using h
  let U (y : Y) := (c y).param '' ball (x y) (r y)
  have hu (y : Y) : IsOpen (U y) :=
    strip_patch_open (c y) isOpen_ball
      ((ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith [hr y]))).trans (hs y))
  have hv : (univ : Set Y) ⊆ ⋃ y, U y := fun y _ => mem_iUnion.mpr ⟨y,hy y⟩
  obtain ⟨s,hs'⟩ := isCompact_univ.elim_finite_subcover U hu hv
  let e := (Fintype.equivFin ↥s).symm
  refine ⟨Fintype.card ↥s,fun i => c (e i),fun i => x (e i),fun i => r (e i),
    fun i => hr (e i),fun i => hs (e i),?_⟩
  intro y
  obtain ⟨a,ha,ha'⟩ := mem_iUnion₂.mp (hs' (mem_univ y))
  refine ⟨e.symm ⟨a,ha⟩,?_⟩
  change y ∈ U (e (e.symm ⟨a,ha⟩))
  rw [e.apply_symm_apply]
  exact ha'

end ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic
end
