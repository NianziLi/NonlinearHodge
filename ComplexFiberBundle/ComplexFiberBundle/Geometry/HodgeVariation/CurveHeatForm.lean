import ComplexFiberBundle.Geometry.Energy.CurvePartition
import ComplexFiberBundle.Geometry.KahlerFibrations.ConnectedActionPreservesKahlerClass
import Mathlib.Analysis.InnerProductSpace.Calculus

noncomputable section

open Set Filter
open scoped Topology ContDiff
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.NonlinearHarmonicMetrics.SmoothHomotopyPrimitive
open NzLean.NonlinearHarmonicMetrics.ConnectedActionPreservesKahlerClass (IsKahler)
open ComplexFiberBundle.Geometry.Energy.HiggsJets (Weights weights_exist)

namespace ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.Common.CurveArea

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

private def area : Bil ℂ :=
  Complex.reCLM.smulRight Complex.imCLM - Complex.imCLM.smulRight Complex.reCLM

private lemma area_apply (u v : ℂ) : area u v = u.re * v.im - u.im * v.re := rfl

private lemma area_alternating (u v : ℂ) : area u v = -area v u := by
  rw [area_apply,area_apply]
  ring

private lemma area_rotate (u v : ℂ) :
    area (Complex.I • u) (Complex.I • v) = area u v := by
  simp only [area_apply,smul_eq_mul,Complex.I_mul_re,Complex.I_mul_im]
  ring

private lemma area_pos {v : ℂ} (hv : v ≠ 0) :
    0 < area v (Complex.I • v) := by
  simpa [area_apply,Complex.normSq_apply] using Complex.normSq_pos.mpr hv

private lemma area_change (L : ℂ →L[ℂ] ℂ) (u v : ℂ) :
    area (L u) (L v) = Complex.normSq (L 1) * area u v := by
  have he (w : ℂ) : L w = w • L 1 := by rw [← map_smul,smul_eq_mul,mul_one]
  rw [he u,he v]
  simp only [area_apply,smul_eq_mul,Complex.mul_re,Complex.mul_im,Complex.normSq_apply]
  ring

/-- An alternating three-form vanishes in the real coordinate plane. -/
private lemma area_closed {α : ℂ → Bil ℂ} {g : ℂ → ℝ} {z : ℂ}
    (hg : ContDiffAt ℝ ∞ g z) (he : α =ᶠ[𝓝 z] fun t => g t • area) :
    closedAt α z := by
  let _ : IsBoundedSMul ℝ (Bil ℂ) := NormedSpace.toIsBoundedSMul (𝕜 := ℝ) (E := Bil ℂ)
  intro a b c
  have h : HasFDerivAt (fun t => g t • area) ((fderiv ℝ g z).smulRight area) z :=
    HasFDerivAt.smul_const (hg.differentiableAt (by simp)).hasFDerivAt area
  have hv : area b c • a = area a c • b - area a b • c := by
    apply Complex.ext <;>
      simp only [Complex.sub_re,Complex.sub_im,Complex.smul_re,Complex.smul_im,
        smul_eq_mul,area_apply] <;> ring
  rw [he.fderiv_eq,h.fderiv]
  change fderiv ℝ g z a * area b c =
    fderiv ℝ g z b * area a c - fderiv ℝ g z c * area a b
  simpa only [map_sub,map_smul,smul_eq_mul,mul_comm] using congrArg (fderiv ℝ g z) hv

variable {Y ι : Type*} [TopologicalSpace Y] (j : CurveAtlas Y ι)

private def coord (i k : ι) (z : ℂ) : ℂ := j.e k ((j.e i).symm z)

private lemma coord_hol {i k : ι} {z : ℂ}
    (hz : z ∈ (j.e i).target) (hk : (j.e i).symm z ∈ (j.e k).source) :
    AnalyticAt ℂ (coord j i k) z := by
  let e := (j.e i).symm.trans (j.e k)
  have hd : DifferentiableOn ℂ (coord j i k) e.source := by
    intro w hw
    have h := j.compatible i k ((j.e i).symm w) ((j.e i).map_target hw.1) hw.2
    rw [(j.e i).right_inv hw.1] at h
    exact h.differentiableWithinAt
  exact hd.analyticAt (e.open_source.mem_nhds ⟨hz,hk⟩)

private def jac (i k : ι) (z : ℂ) : ℝ :=
  Complex.normSq (fderiv ℂ (coord j i k) z 1)

private lemma coord_back {i k : ι} {z : ℂ} (hk : (j.e i).symm z ∈ (j.e k).source) :
    (j.e k).symm (coord j i k z) = (j.e i).symm z := (j.e k).left_inv hk

private lemma jac_chain {i k l : ι} {z : ℂ}
    (hz : z ∈ (j.e i).target) (hk : (j.e i).symm z ∈ (j.e k).source)
    (hl : (j.e i).symm z ∈ (j.e l).source) :
    jac j i l z = jac j k l (coord j i k z) * jac j i k z := by
  let g := coord j i k
  let h := coord j k l
  have hg : DifferentiableAt ℂ g z := (coord_hol j hz hk).differentiableAt
  have hh : DifferentiableAt ℂ h (g z) := by
    apply (coord_hol j (i := k) (k := l) (z := coord j i k z)
      ((j.e k).map_source hk) ?_).differentiableAt
    rwa [coord_back j hk]
  have he : coord j i l =ᶠ[𝓝 z] h ∘ g := by
    filter_upwards [(j.e i).symm.continuousAt hz ((j.e k).open_source.mem_nhds hk)]
      with t ht using congrArg (j.e l) (coord_back j (i := i) (k := k) (z := t) ht).symm
  have eq : fderiv ℂ h (g z) (fderiv ℂ g z 1) =
      fderiv ℂ g z 1 • fderiv ℂ h (g z) 1 := by rw [← map_smul,smul_eq_mul,mul_one]
  unfold jac
  rw [he.fderiv_eq,fderiv_comp z hh hg,ContinuousLinearMap.comp_apply,eq,
    smul_eq_mul,map_mul,mul_comm]

private lemma jac_pos {i k : ι} {z : ℂ}
    (hz : z ∈ (j.e i).target) (hk : (j.e i).symm z ∈ (j.e k).source) :
    0 < jac j i k z := by
  have h := jac_chain j hz hk ((j.e i).map_target hz)
  have hi : jac j i i z = 1 := by
    have he : coord j i i =ᶠ[𝓝 z] id := by
      filter_upwards [(j.e i).open_target.mem_nhds hz] with t ht using (j.e i).right_inv ht
    unfold jac
    rw [he.fderiv_eq,fderiv_id]
    exact map_one Complex.normSq
  refine lt_of_le_of_ne (show 0 ≤ jac j i k z from Complex.normSq_nonneg _) ?_
  intro e
  rw [← e,mul_zero,hi] at h
  exact one_ne_zero h

private lemma jac_smooth {i k : ι} {z : ℂ}
    (hz : z ∈ (j.e i).target) (hk : (j.e i).symm z ∈ (j.e k).source) :
    ContDiffAt ℝ ∞ (jac j i k) z := by
  have hg : ContDiffAt ℂ ∞ (coord j i k) z := (coord_hol j hz hk).contDiffAt
  have ht : ContDiffAt ℂ ∞ (fun w => fderiv ℂ (coord j i k) w 1) z :=
    (hg.fderiv_right (by simp)).clm_apply contDiffAt_const
  unfold jac
  simpa only [Complex.normSq_eq_norm_sq] using (ht.restrict_scalars ℝ).norm_sq ℂ

variable (r : Y → ι) (W : Weights j (fun a => (j.e (r a)).source))

/-- Squared moduli make the weights nonnegative without any reality
hypothesis on the complex partition of unity. -/
private def density (i : ι) (z : ℂ) : ℝ :=
  ∑ a ∈ W.indices, Complex.normSq (W.val a ((j.e i).symm z)) * jac j i (r a) z

private lemma density_pos {i : ι} {z : ℂ} (hz : z ∈ (j.e i).target) :
    0 < density j r W i z := by
  unfold density
  refine Finset.sum_pos' (fun a _ =>
    mul_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)) ?_
  let x := (j.e i).symm z
  have hne : ∑ a ∈ W.indices, W.val a x ≠ 0 := by rw [W.total]; exact one_ne_zero
  obtain ⟨a,ha,he⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  have hx : x ∈ (j.e (r a)).source := by
    by_contra hn
    exact he (W.small a x hn).self_of_nhds
  exact ⟨a,ha,mul_pos (Complex.normSq_pos.mpr he) (jac_pos j hz hx)⟩

private lemma density_smooth {i : ι} {z : ℂ} (hz : z ∈ (j.e i).target) :
    ContDiffAt ℝ ∞ (density j r W i) z := by
  unfold density
  apply ContDiffAt.sum
  intro a _
  by_cases h : (j.e i).symm z ∈ (j.e (r a)).source
  · have hs := W.smooth a _ i ((j.e i).map_target hz)
    rw [(j.e i).right_inv hz] at hs
    have hd : ContDiffAt ℝ ∞ (fun w => Complex.normSq (W.val a ((j.e i).symm w))) z := by
      simpa only [Complex.normSq_eq_norm_sq] using hs.norm_sq ℂ
    exact hd.mul (jac_smooth j hz h)
  · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [(j.e i).symm.continuousAt hz (W.small a _ h)] with t ht
    change W.val a ((j.e i).symm t) = 0 at ht
    rw [ht,map_zero,zero_mul]

private lemma density_change {i k : ι} {z : ℂ}
    (hz : z ∈ (j.e i).target) (hk : (j.e i).symm z ∈ (j.e k).source) :
    density j r W i z = density j r W k (coord j i k z) * jac j i k z := by
  unfold density
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  rw [coord_back j hk]
  by_cases h : (j.e i).symm z ∈ (j.e (r a)).source
  · rw [jac_chain j hz hk h,mul_assoc]
  · rw [(W.small a _ h).self_of_nhds,map_zero,zero_mul,zero_mul,zero_mul]

variable [ChartedSpace ℂ Y] (hr : ∀ x : Y, chartAt ℂ x = j.e (r x))

private def form (x : Y) : Bil ℂ :=
  density j r W (r x) (j.e (r x) x) • area

include hr in
private lemma inChart (a : Y) {z : ℂ} (hz : z ∈ (chartAt ℂ a).target) :
    twoChart (form j r W) a z = density j r W (r a) z • area := by
  rw [hr] at hz
  let x := (j.e (r a)).symm z
  have hx : x ∈ (j.e (r x)).source := by rw [← hr]; exact mem_chart_source ℂ x
  let g := coord j (r a) (r x)
  have hd : DifferentiableAt ℂ g z := (coord_hol j hz hx).differentiableAt
  have h : chartD a z = (fderiv ℂ g z).restrictScalars ℝ := by
    unfold chartD transition
    rw [hr a,hr x]
    exact (hd.hasFDerivAt.restrictScalars ℝ).fderiv
  unfold twoChart
  rw [h,hr a,density_change j r W hz hx]
  apply ContinuousLinearMap.ext
  intro u
  apply ContinuousLinearMap.ext
  intro v
  change density j r W (r x) (g z) * area (fderiv ℂ g z u) (fderiv ℂ g z v) =
    density j r W (r x) (g z) * jac j (r a) (r x) z * area u v
  rw [area_change,mul_assoc]
  rfl

include hr in
/-- On a compact complex curve take a finite partition, pull back each
Euclidean area form and add with squared weights. Its representatives
in the preferred tangent coordinates define the Kähler form of the heat
equation, including the chartwise exterior derivative condition. -/
theorem existsKahler [CompactSpace Y] [T2Space Y] :
    ∃ w : Y → Bil ℂ, IsKahler w := by
  let _ : IsBoundedSMul ℝ (Bil ℂ) := NormedSpace.toIsBoundedSMul (𝕜 := ℝ) (E := Bil ℂ)
  have hm (x : Y) : x ∈ (j.e (r x)).source := by rw [← hr]; exact mem_chart_source ℂ x
  obtain ⟨U⟩ := weights_exist j (fun a => (j.e (r a)).source)
    (fun a => (j.e (r a)).open_source.mem_nhds (hm a))
  refine ⟨form j r U,⟨?_,?_⟩,?_,?_⟩
  · intro x u v
    change density j r U (r x) (j.e (r x) x) * area u v =
      -(density j r U (r x) (j.e (r x) x) * area v u)
    rw [area_alternating u v,mul_neg]
  · intro a z hz
    have he : twoChart (form j r U) a =ᶠ[𝓝 z]
        fun t => density j r U (r a) t • area := by
      filter_upwards [(chartAt ℂ a).open_target.mem_nhds hz] with t ht using
        inChart j r U hr a ht
    rw [hr] at hz
    have hg := density_smooth j r U hz
    have hs : ContDiffAt ℝ ∞ (fun t => density j r U (r a) t • area) z :=
      hg.smul contDiffAt_const
    exact ⟨hs.congr_of_eventuallyEq he,area_closed hg he⟩
  · intro x u v
    change density j r U (r x) (j.e (r x) x) * area (Complex.I • u) (Complex.I • v) =
      density j r U (r x) (j.e (r x) x) * area u v
    rw [area_rotate]
  · intro x v hv
    exact mul_pos (density_pos j r U ((j.e (r x)).map_source (hm x))) (area_pos hv)

end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.Common.CurveArea
end
