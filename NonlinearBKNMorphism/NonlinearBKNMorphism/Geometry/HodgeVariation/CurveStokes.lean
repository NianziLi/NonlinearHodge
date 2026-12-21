import NonlinearBKNMorphism.Geometry.HodgeVariation.PlanarDolbeault
import NonlinearBKNMorphism.Geometry.Energy.HiggsTangentQuadraticDifferential
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
A scalar Stokes argument on the compact curve of arXiv:2602.13838v3,
§6. It supplies the global integration step for the harmonic gauge
calculation. The area factors are obtained from the chart derivatives.
-/

noncomputable section

open Complex MeasureTheory
open scoped Topology BigOperators

namespace ComplexFiberBundle.Geometry.HodgeVariation.CurveStokes

open ComplexFiberBundle.Geometry.HodgeVariation.PlanarDolbeault
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential

variable {X ι : Type*} [TopologicalSpace X] {j : CurveAtlas X ι}

def overlap (j : CurveAtlas X ι) (i k : ι) : OpenPartialHomeomorph ℂ ℂ :=
  (j.e i).symm.trans (j.e k)

lemma overlap_diff (j : CurveAtlas X ι) (i k : ι) (z : ℂ)
    (hz : z ∈ (overlap j i k).source) :
    DifferentiableAt ℂ (overlap j i k) z := by
  let x := (j.e i).symm z
  have hi : x ∈ (j.e i).source := (j.e i).map_target hz.1
  have hk : x ∈ (j.e k).source := hz.2
  have hx : j.e i x = z := (j.e i).right_inv hz.1
  have h := j.compatible i k x hi hk
  rw [hx] at h
  exact h

lemma overlap_analytic (j : CurveAtlas X ι) (i k : ι) (z : ℂ)
    (hz : z ∈ (overlap j i k).source) :
    AnalyticAt ℂ (overlap j i k) z := by
  have h : DifferentiableOn ℂ (overlap j i k) (overlap j i k).source :=
    fun w hw => (overlap_diff j i k w hw).differentiableWithinAt
  exact (h.analyticOnNhd (overlap j i k).open_source) z hz

lemma overlap_smooth (j : CurveAtlas X ι) (i k : ι) (z : ℂ)
    (hz : z ∈ (overlap j i k).source) :
    ContDiffAt ℝ 1 (overlap j i k) z := by
  have h : ContDiffAt ℂ 1 (overlap j i k) z :=
    (overlap_analytic j i k z hz).contDiffAt
  first
  | exact h.restrict_scalars ℝ
  | exact h.restrictScalars ℝ

private lemma restrict_integral (f : ℂ → ℝ) (s : Set ℂ) (hs : MeasurableSet s)
    (h : ∀ z, z ∉ s → f z = 0) :
    (∫ z : ℂ, f z) = ∫ z in s, f z := by
  have he : s.indicator f = f := by
    funext z
    by_cases hz : z ∈ s
    · exact Set.indicator_of_mem hz _
    · exact (Set.indicator_of_notMem hz _).trans (h z hz).symm
  rw [← integral_indicator hs, he]

private lemma transfer_integral (e : OpenPartialHomeomorph ℂ ℂ)
    (he : ∀ z, z ∈ e.source → DifferentiableAt ℂ e z)
    (f g : ℂ → ℝ) (hf : ∀ z, z ∉ e.source → f z = 0)
    (hg : ∀ z, z ∉ e.target → g z = 0)
    (hfg : ∀ z, z ∈ e.source → f z = |(fderiv ℝ e z).det| * g (e z)) :
    (∫ z : ℂ, f z) = ∫ z : ℂ, g z := by
  have hs := e.open_source.measurableSet
  have hd : ∀ z ∈ e.source,
      HasFDerivWithinAt e (fderiv ℝ e z) e.source z := by
    intro z hz
    exact ((he z hz).restrictScalars ℝ).hasFDerivAt.hasFDerivWithinAt
  have hi : Set.InjOn e e.source := by
    intro x hx y hy hxy
    exact (e.left_inv hx).symm.trans ((congrArg e.symm hxy).trans (e.left_inv hy))
  have him : e '' e.source = e.target := by
    apply Set.Subset.antisymm
    · rintro _ ⟨z, hz, rfl⟩
      exact e.map_source hz
    · intro z hz
      exact ⟨e.symm z, e.map_target hz, e.right_inv hz⟩
  calc
    _ = ∫ z in e.source, f z := restrict_integral f e.source hs hf
    _ = ∫ z in e.source, |(fderiv ℝ e z).det| • g (e z) := by
      apply setIntegral_congr_fun hs
      intro z hz
      exact hfg z hz
    _ = ∫ z in e '' e.source, g z := by
      symm
      apply integral_image_eq_integral_abs_det_fderiv_smul
      all_goals first | exact hs | exact hd | exact hi
    _ = ∫ z in e.target, g z := by rw [him]
    _ = ∫ z : ℂ, g z := (restrict_integral g e.target e.open_target.measurableSet hg).symm

/-- A C¹ scalar canonical one-form in the given complex atlas. -/
structure ScalarOneForm (j : CurveAtlas X ι) where
  coeff : ι → ℂ → ℂ
  off : ∀ i z, z ∉ (j.e i).target → coeff i z = 0
  smooth : ∀ i z, z ∈ (j.e i).target → ContDiffAt ℝ 1 (coeff i) z
  glue : ∀ i k x, x ∈ (j.e i).source → x ∈ (j.e k).source →
    coeff i (j.e i x) = j.jac i k x * coeff k (j.e k x)

namespace ScalarOneForm

def divergence (ω : ScalarOneForm j) (i : ι) (z : ℂ) : ℝ :=
  (dbar (ω.coeff i) z).re

lemma divergence_cont (ω : ScalarOneForm j) (i : ι) (z : ℂ)
    (hz : z ∈ (j.e i).target) : ContinuousAt (ω.divergence i) z :=
  Complex.continuous_re.continuousAt.comp (continuous_dbar (ω.smooth i z hz))

lemma divergence_zero (ω : ScalarOneForm j) (i : ι) (z : ℂ)
    (h : ω.coeff i =ᶠ[𝓝 z] fun _ => 0) : ω.divergence i z = 0 := by
  rw [divergence, dbar_congr h]
  simp [dbar]

lemma divergence_overlap (ω : ScalarOneForm j) (i k : ι) (z : ℂ)
    (hz : z ∈ (overlap j i k).source) :
    ω.divergence i z = |(fderiv ℝ (overlap j i k) z).det| *
      ω.divergence k (overlap j i k z) := by
  let e := overlap j i k
  have he : ω.coeff i =ᶠ[𝓝 z] fun w => deriv e w * ω.coeff k (e w) := by
    filter_upwards [e.open_source.mem_nhds hz] with w hw
    let x := (j.e i).symm w
    have hi : x ∈ (j.e i).source := (j.e i).map_target hw.1
    have hk : x ∈ (j.e k).source := hw.2
    have hx : j.e i x = w := (j.e i).right_inv hw.1
    have h := ω.glue i k x hi hk
    change ω.coeff i (j.e i x) = deriv e (j.e i x) * ω.coeff k (j.e k x) at h
    rw [hx] at h
    exact h
  have ht : e z ∈ (j.e k).target := (j.e k).map_source hz.2
  change (dbar (ω.coeff i) z).re =
    |(fderiv ℝ e z).det| * (dbar (ω.coeff k) (e z)).re
  rw [dbar_congr he]
  exact real_dbar_pull (overlap_diff j i k z hz)
    (overlap_analytic j i k z hz).deriv.differentiableAt
    ((ω.smooth k (e z) ht).differentiableAt (by simp))

end ScalarOneForm

/-- A chart cutoff with compact support in its chart. -/
structure Window (j : CurveAtlas X ι) (x : X) where
  idx : ι
  K : Set X
  f : X → ℝ
  compact : IsCompact K
  inside : K ⊆ (j.e idx).source
  smooth : ∀ i z, z ∈ (j.e i).target →
    ContDiffAt ℝ 1 (fun w => f ((j.e i).symm w)) z
  nn : ∀ y, 0 ≤ f y
  off : ∀ y, y ∉ K → f y = 0
  center : 0 < f x

lemma Window.continuous {x : X} (P : Window j x) : Continuous P.f := by
  apply continuous_iff_continuousAt.mpr
  intro y
  obtain ⟨i, hi⟩ := j.cover y
  have hc : ContinuousAt (fun v => P.f ((j.e i).symm (j.e i v))) y :=
    (P.smooth i _ ((j.e i).map_source hi)).continuousAt.comp ((j.e i).continuousAt hi)
  apply hc.congr
  filter_upwards [(j.e i).open_source.mem_nhds hi] with w hw
  rw [(j.e i).left_inv hw]

open scoped ContDiff in
lemma window_exists [T2Space X] (j : CurveAtlas X ι) (x : X) :
    Nonempty (Window j x) := by
  classical
  obtain ⟨i, hx⟩ := j.cover x
  let e := j.e i
  have hx' : x ∈ e.source := hx
  obtain ⟨r, hr, hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (e.open_target.mem_nhds (e.map_source hx'))
  let b : ContDiffBump (e x) := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  have hb : ContDiff ℝ ∞ b := by
    apply b.contDiff
    all_goals simp
  let K := e.symm '' Metric.closedBall (e x) r
  have hK : IsCompact K := (isCompact_closedBall (e x) r).image_of_continuousOn
    (e.symm.continuousOn.mono hs)
  have hi : K ⊆ e.source := by
    rintro _ ⟨z, hz, rfl⟩
    exact e.map_target (hs hz)
  let f : X → ℝ := fun y => if y ∈ e.source then b (e y) else 0
  have hoff (y : X) (hy : y ∉ K) : f y = 0 := by
    by_cases h : y ∈ e.source
    · have hd : r ≤ dist (e y) (e x) := by
        apply le_of_not_gt
        intro hl
        exact hy ⟨e y, Metric.mem_closedBall.mpr hl.le, e.left_inv h⟩
      simp only [f, if_pos h]
      apply b.zero_of_le_dist
      exact hd
    · simp only [f, if_neg h]
  refine ⟨⟨i, K, f, hK, hi, ?_, ?_, hoff, ?_⟩⟩
  · intro k z hz
    by_cases h : (j.e k).symm z ∈ e.source
    · have hχ : z ∈ (overlap j k i).source := ⟨hz, h⟩
      have hb1 : ContDiffAt ℝ 1 b (overlap j k i z) :=
        hb.contDiffAt.of_le (by simp)
      have hc : ContDiffAt ℝ 1 (fun w => b (overlap j k i w)) z :=
        hb1.comp z (overlap_smooth j k i z hχ)
      apply hc.congr_of_eventuallyEq
      filter_upwards [(overlap j k i).open_source.mem_nhds hχ] with w hw
      have hw' : (j.e k).symm w ∈ e.source := hw.2
      simp only [f, if_pos hw'] <;> rfl
    · have hn : (j.e k).symm z ∈ Kᶜ := fun hK' => h (hi hK')
      have hu : ∀ᶠ y in 𝓝 ((j.e k).symm z), y ∉ K :=
        hK.isClosed.isOpen_compl.mem_nhds hn
      have hc : ContDiffAt ℝ 1 (fun _ : ℂ => (0 : ℝ)) z := contDiffAt_const
      apply hc.congr_of_eventuallyEq
      filter_upwards [((j.e k).symm.continuousAt hz).eventually hu] with w hw
      simp only [hoff _ hw]
  · intro y
    by_cases hy : y ∈ e.source
    · simp only [f, if_pos hy]
      apply b.nonneg
    · simp [f, hy]
  · have he : b (e x) = 1 := by
      apply b.one_of_mem_closedBall
      exact Metric.mem_closedBall_self b.rIn_pos.le
    simp [f, hx', he]

structure Windows (j : CurveAtlas X ι) where
  win : (x : X) → Window j x
  patches : Finset X
  cover : ∀ x, ∃ a ∈ patches, 0 < (win a).f x

lemma windows_exist [T2Space X] [CompactSpace X] (j : CurveAtlas X ι) :
    Nonempty (Windows j) := by
  classical
  let P : (x : X) → Window j x := fun x => Classical.choice (window_exists j x)
  let U : X → Set X := fun a => {x | 0 < (P a).f x}
  have ho (a : X) : IsOpen (U a) := isOpen_lt continuous_const (P a).continuous
  have hc : Set.univ ⊆ ⋃ a, U a := by
    intro x _
    exact Set.mem_iUnion.mpr ⟨x, (P x).center⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U ho hc
  refine ⟨⟨P, s, ?_⟩⟩
  intro x
  obtain ⟨a, ha⟩ := Set.mem_iUnion.mp (hs (Set.mem_univ x))
  obtain ⟨ham, hp⟩ := Set.mem_iUnion.mp ha
  exact ⟨a, ham, hp⟩

namespace Windows

def mass (A : Windows j) (x : X) : ℝ := ∑ a ∈ A.patches, (A.win a).f x

lemma mass_pos (A : Windows j) (x : X) : 0 < A.mass x := by
  obtain ⟨a, ha, hp⟩ := A.cover x
  unfold mass
  exact hp.trans_le (Finset.single_le_sum (f := fun b => (A.win b).f x)
    (fun b _ => (A.win b).nn x) ha)

lemma mass_smooth (A : Windows j) (i : ι) (z : ℂ) (hz : z ∈ (j.e i).target) :
    ContDiffAt ℝ 1 (fun w => A.mass ((j.e i).symm w)) z := by
  classical
  have h (s : Finset X) : ContDiffAt ℝ 1
      (fun w => ∑ a ∈ s, (A.win a).f ((j.e i).symm w)) z := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      apply contDiffAt_const
    | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact ((A.win a).smooth i z hz).add ih
  exact h A.patches

def weight (A : Windows j) (a x : X) : ℝ := (A.win a).f x / A.mass x

lemma weight_smooth (A : Windows j) (a : X) (i : ι) (z : ℂ)
    (hz : z ∈ (j.e i).target) :
    ContDiffAt ℝ 1 (fun w => A.weight a ((j.e i).symm w)) z :=
  ((A.win a).smooth i z hz).div (A.mass_smooth i z hz) (A.mass_pos _).ne'

lemma weight_off (A : Windows j) (a x : X) (hx : x ∉ (A.win a).K) :
    A.weight a x = 0 := by
  rw [weight, (A.win a).off x hx, zero_div]

lemma weight_sum (A : Windows j) (x : X) : ∑ a ∈ A.patches, A.weight a x = 1 := by
  simp only [weight, div_eq_mul_inv, ← Finset.sum_mul]
  exact mul_inv_cancel₀ (A.mass_pos x).ne'

/-- Multiplication by one member of the smooth partition of unity. -/
def cut (A : Windows j) (a : X) (ω : ScalarOneForm j) : ScalarOneForm j where
  coeff i z := (A.weight a ((j.e i).symm z) : ℂ) * ω.coeff i z
  off := by
    intro i z hz
    rw [ω.off i z hz, mul_zero]
  smooth := by
    intro i z hz
    have hw : ContDiffAt ℝ 1 (fun w => (A.weight a ((j.e i).symm w) : ℂ)) z :=
      Complex.ofRealCLM.contDiff.contDiffAt.comp z (A.weight_smooth a i z hz)
    exact hw.mul (ω.smooth i z hz)
  glue := by
    intro i k x hi hk
    rw [(j.e i).left_inv hi, (j.e k).left_inv hk, ω.glue i k x hi hk,
      mul_left_comm]

lemma cut_off (A : Windows j) (ω : ScalarOneForm j) (a : X) (i : ι) (z : ℂ)
    (hx : (j.e i).symm z ∉ (A.win a).K) : (A.cut a ω).coeff i z = 0 := by
  change (A.weight a ((j.e i).symm z) : ℂ) * ω.coeff i z = 0
  rw [A.weight_off a _ hx, Complex.ofReal_zero, zero_mul]

lemma cut_away [T2Space X] (A : Windows j) (ω : ScalarOneForm j)
    (a : X) (i : ι) (z : ℂ) (hz : z ∈ (j.e i).target)
    (hx : (j.e i).symm z ∉ (A.win a).K) :
    (A.cut a ω).divergence i z = 0 := by
  have hn : (j.e i).symm z ∈ (A.win a).Kᶜ := hx
  have hu : ∀ᶠ y in 𝓝 ((j.e i).symm z), y ∉ (A.win a).K :=
    (A.win a).compact.isClosed.isOpen_compl.mem_nhds hn
  apply (A.cut a ω).divergence_zero i z
  filter_upwards [((j.e i).symm.continuousAt hz).eventually hu] with w hw
  exact A.cut_off ω a i w hw

lemma divergence_sum (A : Windows j) (ω : ScalarOneForm j)
    (i : ι) (z : ℂ) (hz : z ∈ (j.e i).target) :
    ω.divergence i z = ∑ a ∈ A.patches, (A.cut a ω).divergence i z := by
  have hcoeff : (fun w => ∑ a ∈ A.patches, (A.cut a ω).coeff i w) = ω.coeff i := by
    funext w
    let x := (j.e i).symm w
    change (∑ a ∈ A.patches, (A.weight a x : ℂ) * ω.coeff i w) = _
    have hw : (∑ a ∈ A.patches, (A.weight a x : ℂ)) = 1 := by
      change (∑ a ∈ A.patches, Complex.ofRealHom (A.weight a x)) = 1
      rw [← map_sum, A.weight_sum x, map_one]
    rw [← Finset.sum_mul, hw, one_mul]
  have hd := (dbar_sum A.patches (fun a => (A.cut a ω).coeff i) (z := z)
    (fun a => ((A.cut a ω).smooth i z hz).differentiableAt (by simp))).2
  rw [hcoeff] at hd
  change (dbar (ω.coeff i) z).re =
    ∑ a ∈ A.patches, (dbar ((A.cut a ω).coeff i) z).re
  rw [hd]
  exact map_sum Complex.reCLM (fun a => dbar ((A.cut a ω).coeff i) z) A.patches

def term (A : Windows j) (ω : ScalarOneForm j) (a : X) (i : ι) (z : ℂ) : ℝ := by
  classical
  exact if z ∈ (j.e i).target then
    A.weight a ((j.e i).symm z) * ω.divergence i z else 0

lemma term_on (A : Windows j) (ω : ScalarOneForm j) (a : X) (i : ι) (z : ℂ)
    (hz : z ∈ (j.e i).target) : A.term ω a i z =
      A.weight a ((j.e i).symm z) * ω.divergence i z := by
  simp only [term, if_pos hz]

lemma term_off (A : Windows j) (ω : ScalarOneForm j) (a : X) (i : ι) (z : ℂ)
    (hz : z ∉ (j.e i).target) : A.term ω a i z = 0 := by
  simp only [term, if_neg hz]

lemma regular_term (A : Windows j) (ω : ScalarOneForm j) (a : X) (i : ι)
    (K : Set X) (hK : IsCompact K) (hi : K ⊆ (j.e i).source)
    (h0 : ∀ z, z ∈ (j.e i).target → (j.e i).symm z ∉ K →
      A.weight a ((j.e i).symm z) * ω.divergence i z = 0) :
    Continuous (A.term ω a i) ∧ Integrable (A.term ω a i) (volume : Measure ℂ) := by
  let e := j.e i
  let S := e '' K
  have hS : IsCompact S := hK.image_of_continuousOn (e.continuousOn.mono hi)
  have hs : S ⊆ e.target := by
    rintro _ ⟨x, hx, rfl⟩
    exact e.map_source (hi hx)
  have ho (z : ℂ) (hz : z ∉ S) : A.term ω a i z = 0 := by
    by_cases ht : z ∈ e.target
    · rw [A.term_on ω a i z ht]
      exact h0 z ht (fun hx => hz ⟨e.symm z, hx, e.right_inv ht⟩)
    · exact A.term_off ω a i z ht
  have hc : Continuous (A.term ω a i) := by
    apply continuous_iff_continuousAt.mpr
    intro z
    by_cases hz : z ∈ e.target
    · have h : ContinuousAt
          (fun w => A.weight a (e.symm w) * ω.divergence i w) z :=
        (A.weight_smooth a i z hz).continuousAt.mul (ω.divergence_cont i z hz)
      apply h.congr
      filter_upwards [e.open_target.mem_nhds hz] with w hw
      rw [A.term_on ω a i w hw]
    · have hn : z ∈ Sᶜ := fun h => hz (hs h)
      have h : ContinuousAt (fun _ : ℂ => (0 : ℝ)) z := continuousAt_const
      apply h.congr
      filter_upwards [hS.isClosed.isOpen_compl.mem_nhds hn] with w hw
      simp only [ho w hw]
  exact ⟨hc, hc.integrable_of_hasCompactSupport (support_compact hS ho)⟩

lemma regular_self (A : Windows j) (ω : ScalarOneForm j) (a : X) :
    Continuous (A.term ω a (A.win a).idx) ∧
    Integrable (A.term ω a (A.win a).idx) (volume : Measure ℂ) := by
  apply A.regular_term ω a (A.win a).idx (A.win a).K
    (A.win a).compact (A.win a).inside
  intro z _ hx
  rw [A.weight_off a _ hx, zero_mul]

def total (A : Windows j) (ω : ScalarOneForm j) : ℝ :=
  ∑ a ∈ A.patches, ∫ z : ℂ, A.term ω a (A.win a).idx z

/-- Both cutoff factors have compact support in their respective charts.
Consequently the overlap change of variables has no boundary term. -/
lemma transfer [T2Space X] (A : Windows j) (ω : ScalarOneForm j) (a b : X) :
    (∫ z : ℂ, A.term (A.cut a ω) b (A.win b).idx z) =
      ∫ z : ℂ, A.term (A.cut a ω) b (A.win a).idx z := by
  let i := (A.win b).idx
  let k := (A.win a).idx
  let e := overlap j i k
  let η := A.cut a ω
  refine transfer_integral e (overlap_diff j i k)
    (A.term η b i) (A.term η b k) ?_ ?_ ?_
  · intro z hz
    by_cases ht : z ∈ (j.e i).target
    · have hx : (j.e i).symm z ∉ (A.win a).K :=
        fun h => hz ⟨ht, (A.win a).inside h⟩
      have hd : η.divergence i z = 0 := A.cut_away ω a i z ht hx
      rw [A.term_on η b i z ht, hd, mul_zero]
    · exact A.term_off η b i z ht
  · intro z hz
    by_cases ht : z ∈ (j.e k).target
    · have hx : (j.e k).symm z ∉ (A.win b).K :=
        fun h => hz ⟨ht, (A.win b).inside h⟩
      rw [A.term_on η b k z ht, A.weight_off b _ hx, zero_mul]
    · exact A.term_off η b k z ht
  · intro z hz
    have ht : e z ∈ (j.e k).target := (j.e k).map_source hz.2
    have he : (j.e k).symm (e z) = (j.e i).symm z := (j.e k).left_inv hz.2
    have hd := η.divergence_overlap i k z hz
    rw [A.term_on η b i z hz.1, A.term_on η b k (e z) ht, he, hd]
    exact mul_left_comm _ _ _

lemma total_cut [T2Space X] (A : Windows j) (ω : ScalarOneForm j) (a : X) :
    A.total (A.cut a ω) = 0 := by
  let i := (A.win a).idx
  let e := j.e i
  let η := A.cut a ω
  let S := e '' (A.win a).K
  have hS : IsCompact S := (A.win a).compact.image_of_continuousOn
    (e.continuousOn.mono (A.win a).inside)
  have hs : S ⊆ e.target := by
    rintro _ ⟨x, hx, rfl⟩
    exact e.map_source ((A.win a).inside hx)
  have hoff (z : ℂ) (hz : z ∉ S) : η.coeff i z = 0 := by
    by_cases ht : z ∈ e.target
    · exact A.cut_off ω a i z (fun h => hz ⟨e.symm z, h, e.right_inv ht⟩)
    · exact η.off i z ht
  have he (z : ℂ) (hz : z ∉ e.target) : η.coeff i =ᶠ[𝓝 z] fun _ => 0 := by
    have hn : z ∈ Sᶜ := fun h => hz (hs h)
    filter_upwards [hS.isClosed.isOpen_compl.mem_nhds hn] with w hw
    exact hoff w hw
  have hc : ContDiff ℝ 1 (η.coeff i) := by
    apply contDiff_iff_contDiffAt.mpr
    intro z
    by_cases hz : z ∈ e.target
    · exact η.smooth i z hz
    · have h0 : ContDiffAt ℝ 1 (fun _ : ℂ => (0 : ℂ)) z := contDiffAt_const
      apply h0.congr_of_eventuallyEq
      filter_upwards [he z hz] with w hw
      simp only [hw]
  have hd (z : ℂ) (hz : z ∉ e.target) : η.divergence i z = 0 :=
    η.divergence_zero i z (he z hz)
  have hi (b : X) : Integrable (A.term η b i) (volume : Measure ℂ) := by
    refine (A.regular_term η b i (A.win a).K
      (A.win a).compact (A.win a).inside ?_).2
    intro z hz hx
    have h : η.divergence i z = 0 := A.cut_away ω a i z hz hx
    rw [h, mul_zero]
  have hsum : (fun z => ∑ b ∈ A.patches, A.term η b i z) = η.divergence i := by
    funext z
    by_cases hz : z ∈ (j.e i).target
    · simp only [term, if_pos hz, ← Finset.sum_mul, A.weight_sum, one_mul]
    · simp [term, hz, hd z hz]
  calc
    A.total (A.cut a ω) = ∑ b ∈ A.patches, ∫ z : ℂ, A.term η b i z := by
      unfold total
      refine Finset.sum_congr rfl ?_
      intro b _
      exact A.transfer ω a b
    _ = ∫ z : ℂ, ∑ b ∈ A.patches, A.term η b i z :=
      (sum_integrals A.patches (fun b => A.term η b i) hi).2.symm
    _ = ∫ z : ℂ, η.divergence i z :=
      congrArg (fun f : ℂ → ℝ => ∫ z : ℂ, f z) hsum
    _ = 0 := integral_real_dbar (η.coeff i) hc S hS hoff

lemma total_zero [T2Space X] (A : Windows j) (ω : ScalarOneForm j) :
    A.total ω = 0 := by
  have hterm (b : X) : A.term ω b (A.win b).idx =
      fun z => ∑ a ∈ A.patches, A.term (A.cut a ω) b (A.win b).idx z := by
    funext z
    by_cases hz : z ∈ (j.e (A.win b).idx).target
    · simp only [term, if_pos hz, A.divergence_sum ω _ z hz, Finset.mul_sum]
    · simp [term, hz]
  calc
    A.total ω = ∑ b ∈ A.patches, ∑ a ∈ A.patches,
        ∫ z : ℂ, A.term (A.cut a ω) b (A.win b).idx z := by
      unfold total
      refine Finset.sum_congr rfl ?_
      intro b _
      rw [hterm b]
      exact (sum_integrals A.patches
        (fun a => A.term (A.cut a ω) b (A.win b).idx)
        (fun a => (A.regular_self (A.cut a ω) b).2)).2
    _ = ∑ a ∈ A.patches, A.total (A.cut a ω) := by
      unfold total
      rw [Finset.sum_comm]
    _ = 0 := by
      apply Finset.sum_eq_zero
      intro a _
      exact A.total_cut ω a

lemma zero_in_chart [T2Space X] (A : Windows j) (ω : ScalarOneForm j)
    (hn : ∀ i z, z ∈ (j.e i).target → 0 ≤ ω.divergence i z) (x : X) :
    ∃ i, x ∈ (j.e i).source ∧ ω.divergence i (j.e i x) = 0 := by
  let g := fun a => A.term ω a (A.win a).idx
  have hnn (a : X) (z : ℂ) : 0 ≤ g a z := by
    by_cases hz : z ∈ (j.e (A.win a).idx).target
    · change 0 ≤ A.term ω a (A.win a).idx z
      rw [A.term_on ω a _ z hz]
      exact mul_nonneg (div_nonneg ((A.win a).nn _) (A.mass_pos _).le) (hn _ _ hz)
    · exact le_of_eq (A.term_off ω a _ z hz).symm
  obtain ⟨a, ha, hp⟩ := A.cover x
  have hi : ∀ b ∈ A.patches, 0 ≤ (∫ z : ℂ, g b z) :=
    fun b _ => integral_nonneg (hnn b)
  have ht : (∑ b ∈ A.patches, ∫ z : ℂ, g b z) = 0 := A.total_zero ω
  have iz : (∫ z : ℂ, g a z) = 0 :=
    le_antisymm ((Finset.single_le_sum hi ha).trans ht.le) (hi a ha)
  have hc : Continuous (g a) := (A.regular_self ω a).1
  have ae0 : g a =ᵐ[volume] (0 : ℂ → ℝ) :=
    (integral_eq_zero_iff_of_nonneg (hnn a) (A.regular_self ω a).2).mp iz
  have zero (z : ℂ) : g a z = 0 := by
    by_contra h
    have h0 : Continuous (fun _ : ℂ => (0 : ℝ)) := continuous_const
    have ho : IsOpen {w | g a w ≠ 0} := (isClosed_eq hc h0).isOpen_compl
    have he : (volume : Measure ℂ) {w | g a w ≠ 0} = 0 := ae_iff.mp ae0
    exact (ho.measure_pos volume ⟨z, h⟩).ne' he
  have hx : x ∈ (j.e (A.win a).idx).source := by
    apply (A.win a).inside
    by_contra h
    exact hp.ne' ((A.win a).off x h)
  refine ⟨(A.win a).idx, hx, ?_⟩
  have he : A.term ω a (A.win a).idx (j.e (A.win a).idx x) = 0 := zero _
  rw [A.term_on ω a _ _ ((j.e (A.win a).idx).map_source hx),
    (j.e (A.win a).idx).left_inv hx] at he
  have hw : 0 < A.weight a x := div_pos hp (A.mass_pos x)
  exact (mul_eq_zero.mp he).resolve_left hw.ne'

end Windows

/-- On a closed curve a nonnegative real part of the antiholomorphic
derivative of a global canonical one-form vanishes everywhere. -/
theorem ScalarOneForm.divergence_eq_zero [T2Space X] [CompactSpace X]
    (ω : ScalarOneForm j)
    (hn : ∀ i z, z ∈ (j.e i).target → 0 ≤ ω.divergence i z)
    (i : ι) (z : ℂ) (hz : z ∈ (j.e i).target) : ω.divergence i z = 0 := by
  let A := Classical.choice (windows_exist j)
  let x := (j.e i).symm z
  obtain ⟨k, hk, he⟩ := A.zero_in_chart ω hn x
  have ht : z ∈ (overlap j i k).source := ⟨hz, hk⟩
  have h : ω.divergence k (overlap j i k z) = 0 := he
  rw [ω.divergence_overlap i k z ht, h, mul_zero]

end ComplexFiberBundle.Geometry.HodgeVariation.CurveStokes

end
