import NonlinearBKNMorphism.Geometry.KahlerFibrations.HermitianTwoFormWedgeIdentity
import Mathlib
import NonlinearBKNMorphism.Geometry.KahlerFibrations.KahlerVolumeDensity
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section

open MeasureTheory
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open ComplexFiberBundle.Geometry.KahlerFibrations.ComponentPrimitives

namespace ComplexFiberBundle.Geometry.KahlerFibrations.WeakPrimitive

/- Associated relatively Kähler bundles, Example 4.28, line 1807.
   The local Friedrichs commutator is dominated by a weighted average
   of translates. We first prove its scalar square estimate, including
   the case of a kernel of zero mass. -/
private lemma weightedSquare {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (g v : X → ℝ) (hg : Integrable g μ) (hg0 : ∀ z, 0 ≤ g z)
    (hv : Integrable (fun z => g z * v z ^ 2) μ) :
    (∫ z, g z * v z ∂μ) ^ 2 ≤
      (∫ z, g z ∂μ) * ∫ z, g z * v z ^ 2 ∂μ := by
  have hG : 0 ≤ ∫ z, g z ∂μ := integral_nonneg hg0
  have hB : 0 ≤ ∫ z, g z * v z ^ 2 ∂μ :=
    integral_nonneg fun z => mul_nonneg (hg0 z) (sq_nonneg _)
  by_cases hi : Integrable (fun z => g z * v z) μ
  · rcases hG.eq_or_lt with hz | hp
    · have hz' : g =ᵐ[μ] 0 := (integral_eq_zero_iff_of_nonneg hg0 hg).mp hz.symm
      have ha : (∫ z, g z * v z ∂μ) = 0 := by
        apply integral_eq_zero_of_ae
        filter_upwards [hz'] with z h
        change g z = 0 at h
        change g z * v z = 0
        rw [h, zero_mul]
      rw [ha, ← hz, zero_mul, zero_pow (by decide : 2 ≠ 0)]
    · have h (t : ℝ) :
          2 * t * (∫ z, g z * v z ∂μ) - t ^ 2 * (∫ z, g z ∂μ) ≤
            ∫ z, g z * v z ^ 2 ∂μ := by
        have hm := integral_mono ((hi.const_mul (2 * t)).sub (hg.const_mul (t ^ 2))) hv
          (show (fun z => 2 * t * (g z * v z) - t ^ 2 * g z) ≤
              (fun z => g z * v z ^ 2) from by
            intro z
            dsimp only
            nlinarith [mul_nonneg (hg0 z) (sq_nonneg (v z - t))])
        simp only [Pi.sub_apply] at hm
        rw [integral_sub (hi.const_mul (2 * t)) (hg.const_mul (t ^ 2)),
          integral_const_mul, integral_const_mul] at hm
        exact hm
      let A := ∫ z, g z * v z ∂μ
      let G := ∫ z, g z ∂μ
      have hne : G ≠ 0 := hp.ne'
      calc
        A ^ 2 = G * (2 * (A / G) * A - (A / G) ^ 2 * G) := by
          field_simp; ring
        _ ≤ G * ∫ z, g z * v z ^ 2 ∂μ := mul_le_mul_of_nonneg_left (h (A / G)) hp.le
  · rw [integral_undef hi, zero_pow (by decide : 2 ≠ 0)]
    exact mul_nonneg hG hB

/-- Weighted square estimate for a measurable family of chart coefficients.
Only the slices on the support of the weight need a common square bound. -/
theorem weightedChartSquare {n : ℕ} (u : Coord n × Coord n → ℝ) (g : Coord n → ℝ)
    (hu : Measurable u)
    (hu2 : ∀ z, Integrable (fun x => u (z,x) ^ 2) (chartLebesgue n))
    (hg : Continuous g) (hgc : HasCompactSupport g) (hg0 : ∀ z, 0 ≤ g z)
    (D : ℝ) (hD : ∀ z, g z ≠ 0 → (∫ x, u (z,x) ^ 2 ∂chartLebesgue n) ≤ D) :
    let μ := chartLebesgue n
    let A := fun x => ∫ z, g z * |u (z,x)| ∂μ
    Integrable (fun x => A x ^ 2) μ ∧
      (∀ᵐ x ∂μ, Integrable (fun z => g z * |u (z,x)|) μ) ∧
      (∫ x, A x ^ 2 ∂μ) ≤ (∫ z, g z ∂μ) ^ 2 * D := by
  let μ := chartLebesgue n
  let A := fun x => ∫ z, g z * |u (z,x)| ∂μ
  let F := fun p : Coord n × Coord n => g p.1 * u p ^ 2
  let G := ∫ z, g z ∂μ
  have hgi : Integrable g μ := hg.integrable_of_hasCompactSupport hgc
  have huabs : Measurable (fun p => |u p|) := by
    simpa only [Real.norm_eq_abs] using hu.norm
  have hFm : Measurable F :=
    (hg.measurable.comp measurable_fst).mul (hu.pow_const (2 : ℕ))
  have hFn (z x : Coord n) : 0 ≤ F (z,x) :=
    mul_nonneg (hg0 z) (sq_nonneg _)
  have hn (z x : Coord n) : ‖F (z,x)‖ = F (z,x) :=
    Real.norm_of_nonneg (hFn z x)
  have hval (z : Coord n) : (∫ x, F (z,x) ∂μ) ≤ g z * D := by
    change (∫ x, g z * u (z,x) ^ 2 ∂μ) ≤ _
    rw [integral_const_mul]
    by_cases hz : g z = 0
    · rw [hz, zero_mul, zero_mul]
    · exact mul_le_mul_of_nonneg_left (hD z hz) (hg0 z)
  have hFi : Integrable (fun z => ∫ x, F (z,x) ∂μ) μ := by
    have hm : Measurable (fun z => ∫ x, F (z,x) ∂μ) := by
      apply StronglyMeasurable.measurable
      apply StronglyMeasurable.integral_prod_right
      exact hFm.stronglyMeasurable
    apply (hgi.mul_const D).mono' hm.aestronglyMeasurable
    filter_upwards with z
    rw [Real.norm_of_nonneg (integral_nonneg (hFn z))]
    exact hval z
  have hF : Integrable F (μ.prod μ) := by
    apply (integrable_prod_iff hFm.aestronglyMeasurable).mpr
    constructor
    · exact Filter.Eventually.of_forall fun z => (hu2 z).const_mul (g z)
    · simpa only [hn] using hFi
  have hr := (integrable_prod_iff' hFm.aestronglyMeasurable).mp hF
  have hb : Integrable (fun x => ∫ z, F (z,x) ∂μ) μ := by
    simpa only [hn] using hr.2
  have hbound : ∀ᵐ x ∂μ, A x ^ 2 ≤ G * ∫ z, F (z,x) ∂μ := by
    filter_upwards [hr.1] with x hx
    have hx' : Integrable (fun z => g z * |u (z,x)| ^ 2) μ := by
      simpa only [sq_abs, F] using hx
    have hw := weightedSquare g (fun z => |u (z,x)|) hgi hg0 hx'
    simpa only [A, G, F, sq_abs] using hw
  have hAm : Measurable A := by
    let K := fun p : Coord n × Coord n => g p.2 * |u (p.2,p.1)|
    have hKm : Measurable K :=
      (hg.measurable.comp measurable_snd).mul (huabs.comp measurable_swap)
    change Measurable (fun x => ∫ z, K (x,z) ∂μ)
    apply StronglyMeasurable.measurable
    apply StronglyMeasurable.integral_prod_right
    exact hKm.stronglyMeasurable
  have hAi : Integrable (fun x => A x ^ 2) μ := by
    apply (hb.const_mul G).mono' (hAm.pow_const 2).aestronglyMeasurable
    filter_upwards [hbound] with x hx
    rw [Real.norm_of_nonneg (sq_nonneg (A x))]
    exact hx
  refine ⟨hAi, ?_, ?_⟩
  · filter_upwards [hr.1] with x hx
    have hvm : Measurable (fun z => |u (z,x)|) :=
      huabs.comp (measurable_id.prodMk measurable_const)
    apply (hgi.add hx).mono' (hg.measurable.mul hvm).aestronglyMeasurable
    filter_upwards with z
    change ‖g z * |u (z,x)|‖ ≤ g z + g z * u (z,x) ^ 2
    rw [Real.norm_of_nonneg (mul_nonneg (hg0 z) (abs_nonneg _))]
    have hv : |u (z,x)| ≤ 1 + |u (z,x)| ^ 2 := by
      nlinarith [sq_nonneg (|u (z,x)| - 1)]
    simpa only [mul_add, mul_one, sq_abs] using mul_le_mul_of_nonneg_left hv (hg0 z)
  calc
    (∫ x, A x ^ 2 ∂μ) ≤ ∫ x, G * (∫ z, F (z,x) ∂μ) ∂μ :=
      integral_mono_ae hAi (hb.const_mul G) hbound
    _ = G * ∫ z, ∫ x, F (z,x) ∂μ ∂μ := by
      rw [integral_const_mul, ← integral_prod_symm F hF, integral_prod F hF]
    _ ≤ G * ∫ z, g z * D ∂μ :=
      mul_le_mul_of_nonneg_left (integral_mono hFi (hgi.mul_const D) hval)
        (integral_nonneg hg0)
    _ = G ^ 2 * D := by
      rw [integral_mul_const]
      change G * (G * D) = _
      rw [sq, mul_assoc]

open Filter
open scoped Topology

/-- Classical differentiability and a bound for the first derivative on
each compact part of the patch. No continuity of the derivative is required. -/
structure ChartCoefficientOn {n : ℕ} (D : Set (Coord n)) (B : Coord n → ℝ) : Prop where
  diff : DifferentiableOn ℝ B D
  bound : ∀ K, IsCompact K → K ⊆ D → ∃ C : ℝ, ∀ x ∈ K, ‖fderiv ℝ B x‖ ≤ C

theorem ChartCoefficientOn.of_bounded {n : ℕ} {D : Set (Coord n)} {B : Coord n → ℝ}
    (hd : DifferentiableOn ℝ B D) {C : ℝ} (hb : ∀ x ∈ D, ‖fderiv ℝ B x‖ ≤ C) :
    ChartCoefficientOn D B :=
  ⟨hd, fun _ _ hK => ⟨C, fun x hx => hb x (hK hx)⟩⟩

theorem ChartCoefficientOn.of_contDiffOn {n : ℕ} {D : Set (Coord n)} {B : Coord n → ℝ}
    (hd : IsOpen D) (hb : ContDiffOn ℝ 1 B D) : ChartCoefficientOn D B :=
  ⟨hb.differentiableOn one_ne_zero, fun _ hK hs =>
    hK.exists_bound_of_continuousOn ((hb.continuousOn_fderiv_of_isOpen hd le_rfl).mono hs)⟩

/-- Globally bounded first derivative after localization. -/
structure BoundedCoefficient {n : ℕ} (B : Coord n → ℝ) : Prop where
  diff : Differentiable ℝ B
  bound : ∃ C : ℝ, ∀ x, ‖fderiv ℝ B x‖ ≤ C

theorem BoundedCoefficient.on_univ {n : ℕ} {B : Coord n → ℝ}
    (hb : BoundedCoefficient B) : ChartCoefficientOn Set.univ B := by
  obtain ⟨C,hC⟩ := hb.bound
  exact ChartCoefficientOn.of_bounded hb.diff.differentiableOn (C := C) (fun x _ => hC x)

private theorem measurable_directional {n : ℕ} (B : Coord n → ℝ) (v : Coord n) :
    Measurable (fun x => fderiv ℝ B x v) := by
  have h : Continuous (fun L : Coord n →L[ℝ] ℝ => L v) :=
    continuous_id.clm_apply continuous_const
  exact h.measurable.comp (measurable_fderiv ℝ B)

/-- The cutoff is C¹. Its product with a chart coefficient is only
differentiable, with a global derivative bound obtained by Leibniz. -/
theorem local_extension {n : ℕ} {D : Set (Coord n)} (hd : IsOpen D)
    {η B : Coord n → ℝ} (he : ContDiff ℝ 1 η)
    (hc : HasCompactSupport η) (hs : tsupport η ⊆ D) (hb : ChartCoefficientOn D B) :
    BoundedCoefficient (η * B) ∧ HasCompactSupport (η * B) := by
  have he' := he.differentiable one_ne_zero
  refine ⟨⟨?_, ?_⟩, hc.mul_right⟩
  · intro x
    by_cases hx : x ∈ D
    · exact (he' x).mul (hb.diff.differentiableAt (hd.mem_nhds hx))
    · have ht : x ∉ tsupport η := fun h => hx (hs h)
      apply (differentiableAt_const (0 : ℝ)).congr_of_eventuallyEq
      filter_upwards [(isClosed_tsupport η).isOpen_compl.mem_nhds ht] with y hy
      simp [image_eq_zero_of_notMem_tsupport hy]
  · obtain ⟨C,hC⟩ := hb.bound _ hc.isCompact hs
    obtain ⟨A,hA⟩ := hc.isCompact.exists_bound_of_continuousOn
      (hb.diff.continuousOn.mono hs)
    obtain ⟨E,hE⟩ := hc.exists_bound_of_continuous he.continuous
    obtain ⟨G,hG⟩ := (hc.fderiv ℝ).exists_bound_of_continuous (he.continuous_fderiv one_ne_zero)
    refine ⟨max 0 (E * C + A * G), ?_⟩
    intro x
    by_cases hx : x ∈ tsupport η
    · have hh := (he' x).hasFDerivAt.mul
        (hb.diff.differentiableAt (hd.mem_nhds (hs hx))).hasFDerivAt
      rw [hh.fderiv]
      refine (norm_add_le _ _).trans (le_max_of_le_right (add_le_add ?_ ?_))
      · exact (norm_smul_le _ _).trans (mul_le_mul (hE x) (hC x hx)
          (norm_nonneg _) ((norm_nonneg _).trans (hE x)))
      · exact (norm_smul_le _ _).trans (mul_le_mul (hA x hx) (hG x)
          (norm_nonneg _) ((norm_nonneg _).trans (hA x hx)))
    · have hz : x ∉ tsupport (fderiv ℝ (η * B)) :=
        fun h => hx (tsupport_mul_subset_left (tsupport_fderiv_subset ℝ h))
      rw [image_eq_zero_of_notMem_tsupport hz, norm_zero]
      exact le_max_left _ _

theorem compact_bounds {n : ℕ} {B : Coord n → ℝ} (hB : BoundedCoefficient B)
    (v : Coord n) :
    ∃ L : ℝ, 0 ≤ L ∧ (∀ x y, |B x - B y| ≤ L * ‖x - y‖) ∧
      ∀ y, |fderiv ℝ B y v| ≤ L := by
  obtain ⟨K,hK⟩ := hB.bound
  let C : NNReal := ⟨K, (norm_nonneg _).trans (hK 0)⟩
  have hC : LipschitzWith C B :=
    lipschitzWith_of_nnNorm_fderiv_le hB.diff fun x => NNReal.coe_le_coe.mp (hK x)
  refine ⟨max (C : ℝ) (K * ‖v‖), C.coe_nonneg.trans (le_max_left _ _), ?_, ?_⟩
  · intro x y
    rw [← Real.norm_eq_abs]
    exact (hC.norm_sub_le x y).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  · intro y
    rw [← Real.norm_eq_abs]
    exact ((fderiv ℝ B y).le_of_opNorm_le (hK y) v).trans (le_max_right _ _)

/-- The differentiated test pairing belongs to L² by measurability,
a uniform bound and compact support, including at discontinuities of dB. -/
private theorem test_derivative_L2 {n : ℕ} {B ψ : Coord n → ℝ} (v : Coord n)
    (hb : BoundedCoefficient B) (hs : ContDiff ℝ 1 ψ) (hc : HasCompactSupport ψ) :
    MemLp (fun x => -(fderiv ℝ (B * ψ) x v)) 2 (chartLebesgue n) := by
  obtain ⟨h,hk⟩ := local_extension isOpen_univ hs hc (Set.subset_univ _) hb.on_univ
  obtain ⟨L,_,_,hL⟩ := compact_bounds h v
  rw [mul_comm B ψ]
  have ht : HasCompactSupport (fun x => -(fderiv ℝ (ψ * B) x v)) :=
    (hk.fderiv ℝ).comp_left (g := fun T : Coord n →L[ℝ] ℝ => -(T v)) (by simp)
  apply ht.memLp_of_bound (measurable_directional _ v).neg.aestronglyMeasurable L
  exact Eventually.of_forall fun x => by rw [norm_neg, Real.norm_eq_abs]; exact hL x

/-- The scalar Friedrichs commutator kernel for the term B ∂ᵥ after the
change of variables y = x − εz. The derivative of B comes from integration
by parts in the distributional derivative. -/
def friedrichsKernel {n : ℕ} (B ρ : Coord n → ℝ) (v : Coord n)
    (ε : ℝ) (x z : Coord n) : ℝ :=
  ((B x - B (x - ε • z)) / ε) * fderiv ℝ ρ z v +
    fderiv ℝ B (x - ε • z) v * ρ z

/-- Uniform square estimate for a single coordinate term of the
commutator in the mollification argument of Example 4.28, line 1807.
The majorant depends on the coefficient bounds and the unscaled kernel.
Both signs of the nonzero scale are allowed. -/
theorem friedrichsChartSliceBound {n : ℕ} (u : Coord n × Coord n → ℝ)
    (B ρ : Coord n → ℝ) (v : Coord n)
    (hu : Measurable u)
    (hu2 : ∀ z, Integrable (fun x => u (z,x) ^ 2) (chartLebesgue n))
    (hB : BoundedCoefficient B) (hρ : ContDiff ℝ 1 ρ) (hc : HasCompactSupport ρ)
    (L : ℝ) (hL : 0 ≤ L)
    (hlip : ∀ x y, |B x - B y| ≤ L * ‖x - y‖)
    (hd : ∀ y, |fderiv ℝ B y v| ≤ L)
    (ε : ℝ) (hε : ε ≠ 0) (D : ℝ)
    (hD : ∀ z ∈ closure (Function.support ρ),
      (∫ x, u (z,x) ^ 2 ∂chartLebesgue n) ≤ D) :
    let μ := chartLebesgue n
    let g := fun z => L * (‖z‖ * |fderiv ℝ ρ z v| + |ρ z|)
    let C := fun x => ∫ z, friedrichsKernel B ρ v ε x z * u (z,x) ∂μ
    Integrable (fun x => C x ^ 2) μ ∧
      (∫ x, C x ^ 2 ∂μ) ≤ (∫ z, g z ∂μ) ^ 2 * D := by
  let μ := chartLebesgue n
  let g := fun z : Coord n => L * (‖z‖ * |fderiv ℝ ρ z v| + |ρ z|)
  let A := fun x : Coord n => ∫ z, g z * |u (z,x)| ∂μ
  let K := fun p : Coord n × Coord n =>
    friedrichsKernel B ρ v ε p.1 p.2 * u (p.2,p.1)
  let C := fun x : Coord n => ∫ z, K (x,z) ∂μ
  have hdρ : Continuous (fun z => fderiv ℝ ρ z v) :=
    (hρ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hdB := measurable_directional B v
  have hg : Continuous g :=
    continuous_const.mul ((continuous_norm.mul hdρ.abs).add hρ.continuous.abs)
  have hg0 (z : Coord n) : 0 ≤ g z :=
    mul_nonneg hL (add_nonneg (mul_nonneg (norm_nonneg _) (abs_nonneg _)) (abs_nonneg _))
  have hsupp : Function.support g ⊆ closure (Function.support ρ) := by
    intro z hz
    by_contra hout
    have ho : IsOpen (closure (Function.support ρ))ᶜ := isClosed_closure.isOpen_compl
    have he : ρ =ᶠ[𝓝 z] (fun _ => (0 : ℝ)) := by
      filter_upwards [ho.mem_nhds hout] with y hy
      by_contra hn
      exact hy (subset_closure (show y ∈ Function.support ρ from hn))
    have he' : fderiv ℝ ρ z = fderiv ℝ (fun _ : Coord n => (0 : ℝ)) z :=
      he.fderiv_eq
    have hz0 : ρ z = 0 := he.eq_of_nhds
    apply hz
    simp [g, he', hz0]
  have hgc : HasCompactSupport g := by
    change IsCompact (closure (Function.support g))
    have hcompact : IsCompact (closure (Function.support ρ)) := hc
    exact hcompact.of_isClosed_subset isClosed_closure
      (closure_minimal hsupp isClosed_closure)
  obtain ⟨hAi, hslice, hA⟩ := weightedChartSquare u g hu hu2 hg hgc hg0 D
    (fun z hz => hD z (hsupp hz))
  have hkernel (x z : Coord n) : |friedrichsKernel B ρ v ε x z| ≤ g z := by
    have hdiff : |(B x - B (x - ε • z)) / ε| ≤ L * ‖z‖ := by
      rw [abs_div, div_le_iff₀ (abs_pos.mpr hε)]
      calc
        |B x - B (x - ε • z)| ≤ L * ‖x - (x - ε • z)‖ := hlip _ _
        _ = L * ‖z‖ * |ε| := by
          rw [sub_sub_cancel, norm_smul, Real.norm_eq_abs]
          ring
    unfold friedrichsKernel
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    calc
      _ ≤ L * ‖z‖ * |fderiv ℝ ρ z v| + L * |ρ z| :=
        add_le_add (mul_le_mul_of_nonneg_right hdiff (abs_nonneg _))
          (mul_le_mul_of_nonneg_right (hd _) (abs_nonneg _))
      _ = g z := by unfold g; ring
  have hshift : Continuous (fun p : Coord n × Coord n => p.1 - ε • p.2) :=
    continuous_fst.sub (continuous_snd.const_smul ε)
  have hkc : Measurable (fun p : Coord n × Coord n =>
      friedrichsKernel B ρ v ε p.1 p.2) :=
    ((((hB.diff.continuous.comp continuous_fst).sub
      (hB.diff.continuous.comp hshift)).div_const ε).mul
      (hdρ.comp continuous_snd)).measurable.add
        ((hdB.comp hshift.measurable).mul (hρ.continuous.comp continuous_snd).measurable)
  have hKm : Measurable K := hkc.mul (hu.comp measurable_swap)
  have hCm : Measurable C := by
    change Measurable (fun x => ∫ z, K (x,z) ∂μ)
    apply StronglyMeasurable.measurable
    apply StronglyMeasurable.integral_prod_right
    exact hKm.stronglyMeasurable
  have hdom (x z : Coord n) : ‖K (x,z)‖ ≤ g z * |u (z,x)| := by
    change ‖friedrichsKernel B ρ v ε x z * u (z,x)‖ ≤ _
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (hkernel x z) (abs_nonneg _)
  have hsq : ∀ᵐ x ∂μ, C x ^ 2 ≤ A x ^ 2 := by
    filter_upwards [hslice] with x hx
    have hkm : Measurable (fun z => K (x,z)) :=
      hKm.comp (measurable_const.prodMk measurable_id)
    have hki : Integrable (fun z => K (x,z)) μ :=
      hx.mono' hkm.aestronglyMeasurable (Eventually.of_forall (hdom x))
    have hn : ‖C x‖ ≤ A x := by
      calc
        ‖C x‖ ≤ ∫ z, ‖K (x,z)‖ ∂μ := norm_integral_le_integral_norm _
        _ ≤ A x := integral_mono hki.norm hx (hdom x)
    rw [Real.norm_eq_abs] at hn
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg (C x)) hn 2
  have hCi : Integrable (fun x => C x ^ 2) μ := by
    apply hAi.mono' (hCm.pow_const 2).aestronglyMeasurable
    filter_upwards [hsq] with x hx
    rw [Real.norm_of_nonneg (sq_nonneg (C x))]
    exact hx
  exact ⟨hCi, (integral_mono_ae hCi hAi hsq).trans hA⟩

/-- The scaled Friedrichs kernel has integral zero. In the chart argument
for Example 4.28, line 1807, this cancellation allows convergence to be
proved using translation continuity of the original L² coefficients. -/
theorem friedrichsKernel_mass {n : ℕ} (B ρ : Coord n → ℝ) (v : Coord n)
    (hB : BoundedCoefficient B) (hρ : ContDiff ℝ 1 ρ) (hc : HasCompactSupport ρ)
    (ε : ℝ) (hε : ε ≠ 0) (x : Coord n) :
    Integrable (friedrichsKernel B ρ v ε x) (chartLebesgue n) ∧
      (∫ z, friedrichsKernel B ρ v ε x z ∂chartLebesgue n) = 0 := by
  let μ := chartLebesgue n
  let τ : Coord n → Coord n := fun z => x - ε • z
  let f : Coord n → ℝ := fun z => ε⁻¹ * (B x - B (τ z))
  have hBd := hB.diff
  have hρd : Differentiable ℝ ρ := hρ.differentiable one_ne_zero
  have hf (z : Coord n) : DifferentiableAt ℝ f z ∧
      fderiv ℝ f z v = fderiv ℝ B (τ z) v := by
    have ht := ((hasFDerivAt_id (𝕜 := ℝ) z).const_smul ε).const_sub x
    change HasFDerivAt τ _ z at ht
    have h := ((((hBd (τ z)).hasFDerivAt.comp z ht).const_sub (B x)).const_smul ε⁻¹)
    change HasFDerivAt f _ z at h
    refine ⟨h.differentiableAt, ?_⟩
    rw [h.fderiv]
    simp only [smul_apply, neg_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, map_neg,
      map_smul, neg_neg, smul_eq_mul, inv_mul_cancel_left₀ hε]
  have hfd : Differentiable ℝ f := fun z => (hf z).1
  have hdf := measurable_directional f v
  have hdρ : Continuous (fun z => fderiv ℝ ρ z v) :=
    (hρ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hint (w : Coord n → ℝ) (hw : Continuous w)
      (hw0 : ∀ z, ρ z = 0 → fderiv ℝ ρ z = 0 → w z = 0) : Integrable w μ := by
    apply hw.integrable_of_hasCompactSupport
    change IsCompact (closure (Function.support w))
    have hcompact : IsCompact (closure (Function.support ρ)) := hc
    refine hcompact.of_isClosed_subset isClosed_closure (closure_minimal ?_ isClosed_closure)
    intro z hz
    by_contra hout
    have ho : IsOpen (closure (Function.support ρ))ᶜ := isClosed_closure.isOpen_compl
    have he : ρ =ᶠ[𝓝 z] (fun _ => (0 : ℝ)) := by
      filter_upwards [ho.mem_nhds hout] with y hy
      by_contra hn
      exact hy (subset_closure (show y ∈ Function.support ρ from hn))
    have he' : fderiv ℝ ρ z = fderiv ℝ (fun _ : Coord n => (0 : ℝ)) z :=
      he.fderiv_eq
    apply hz
    exact hw0 z he.eq_of_nhds (by rw [he']; simp)
  have hleft : Integrable (fun z => f z * fderiv ℝ ρ z v) μ := by
    apply hint (fun z => f z * fderiv ℝ ρ z v) (hfd.continuous.mul hdρ)
    intro z _ hz
    rw [hz, zero_apply, mul_zero]
  have hright : Integrable (fun z => fderiv ℝ f z v * ρ z) μ := by
    obtain ⟨L,_,_,hd⟩ := compact_bounds hB v
    apply (hρ.continuous.integrable_of_hasCompactSupport hc).bdd_mul
      hdf.aestronglyMeasurable (c := L)
    filter_upwards with z
    rw [Real.norm_eq_abs, (hf z).2]
    exact hd _
  have hprod : Integrable (fun z => f z * ρ z) μ := by
    apply hint (fun z => f z * ρ z) (hfd.continuous.mul hρ.continuous)
    intro z hz _
    rw [hz, mul_zero]
  have hibp : (∫ z, f z * fderiv ℝ ρ z v ∂μ) =
      -(∫ z, fderiv ℝ f z v * ρ z ∂μ) := by
    apply integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable <;> try assumption
    · exact fun y _ => hfd y
    · exact fun y _ => hρd y
  have heq : friedrichsKernel B ρ v ε x =
      (fun z => f z * fderiv ℝ ρ z v + fderiv ℝ f z v * ρ z) := by
    funext z
    rw [(hf z).2]
    simp only [friedrichsKernel, f, τ, div_eq_mul_inv, mul_comm ε⁻¹]
  rw [heq]
  refine ⟨hleft.add hright, ?_⟩
  rw [integral_add hleft hright, hibp, neg_add_cancel]

/-- Centering the commutator is valid for arbitrary scalar coefficients.
The nonintegrable case uses the convention for the Bochner integral. -/
theorem friedrichsChartCentered {n : ℕ} (u B ρ : Coord n → ℝ) (v : Coord n)
    (hB : BoundedCoefficient B) (hρ : ContDiff ℝ 1 ρ) (hc : HasCompactSupport ρ)
    (ε : ℝ) (hε : ε ≠ 0) (x : Coord n) :
    (∫ z, friedrichsKernel B ρ v ε x z * u (x - ε • z) ∂chartLebesgue n) =
      ∫ z, friedrichsKernel B ρ v ε x z * (u (x - ε • z) - u x) ∂chartLebesgue n := by
  let μ := chartLebesgue n
  let K := friedrichsKernel B ρ v ε x
  let F := fun z => K z * u (x - ε • z)
  let G := fun z => K z * u x
  obtain ⟨hki, hk0⟩ := friedrichsKernel_mass B ρ v hB hρ hc ε hε x
  have hgi : Integrable G μ := hki.mul_const (u x)
  have hg0 : (∫ z, G z ∂μ) = 0 := by
    change (∫ z, friedrichsKernel B ρ v ε x z * u x ∂chartLebesgue n) = 0
    rw [integral_mul_const, hk0, zero_mul]
  simp only [mul_sub]
  change (∫ z, F z ∂μ) = ∫ z, F z - G z ∂μ
  by_cases hfi : Integrable F μ
  · rw [integral_sub hfi hgi, hg0, sub_zero]
  · have hn : ¬Integrable (fun z => F z - G z) μ := by
      intro hi
      apply hfi
      have hsum : Integrable (F - G + G) μ := hi.add hgi
      rwa [sub_add_cancel] at hsum
    rw [integral_undef hfi, integral_undef hn]

/-- The commutator square is controlled by the translation differences
of the original L² coefficient over the scaled support of the mollifier.
This is the local convergence estimate in Example 4.28, line 1807. -/
theorem friedrichsChartCenteredBound {n : ℕ} (u B ρ : Coord n → ℝ) (v : Coord n)
    (hu : Measurable u) (hu2 : MemLp u 2 (chartLebesgue n))
    (hB : BoundedCoefficient B) (hρ : ContDiff ℝ 1 ρ) (hc : HasCompactSupport ρ)
    (L : ℝ) (hL : 0 ≤ L)
    (hlip : ∀ x y, |B x - B y| ≤ L * ‖x - y‖)
    (hd : ∀ y, |fderiv ℝ B y v| ≤ L)
    (ε : ℝ) (hε : ε ≠ 0) (D : ℝ)
    (hD : ∀ z ∈ closure (Function.support ρ),
      (∫ x, (u (x - ε • z) - u x) ^ 2 ∂chartLebesgue n) ≤ D) :
    let μ := chartLebesgue n
    let g := fun z => L * (‖z‖ * |fderiv ℝ ρ z v| + |ρ z|)
    let C := fun x => ∫ z, friedrichsKernel B ρ v ε x z * u (x - ε • z) ∂μ
    Integrable (fun x => C x ^ 2) μ ∧
      (∫ x, C x ^ 2 ∂μ) ≤ (∫ z, g z ∂μ) ^ 2 * D := by
  let μ := chartLebesgue n
  let W := fun p : Coord n × Coord n => u (p.2 - ε • p.1) - u p.2
  have hshift : Continuous (fun p : Coord n × Coord n => p.2 - ε • p.1) :=
    continuous_snd.sub (continuous_fst.const_smul ε)
  have hW : Measurable W :=
    (hu.comp hshift.measurable).sub (hu.comp measurable_snd)
  have hW2 (z : Coord n) : Integrable (fun x => W (z,x) ^ 2) μ := by
    have ht : MemLp (fun x => u (x - ε • z)) 2 μ := by
      simp only [sub_eq_add_neg]
      exact hu2.comp_measurePreserving (measurePreserving_add_right μ (-(ε • z)))
    exact (ht.sub hu2).integrable_sq
  have hbound := friedrichsChartSliceBound W B ρ v hW hW2 hB hρ hc L hL hlip hd
    ε hε D hD
  dsimp only
  simp only [friedrichsChartCentered u B ρ v hB hρ hc ε hε]
  exact hbound

private theorem translated_sq_continuous {n : ℕ} (u : Coord n → ℝ)
    (hu : MemLp u 2 (chartLebesgue n)) :
    Continuous (fun a : Coord n => ∫ x, (u (x - a) - u x)^2 ∂chartLebesgue n) := by
  let μ := chartLebesgue n
  let g : Coord n → C(Coord n, Coord n) := fun a => ⟨fun x => x - a,
      continuous_id.sub continuous_const⟩
  have hg : Continuous g := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact continuous_snd.sub continuous_fst
  have hm (a : Coord n) : MeasurePreserving (g a) μ μ := by
    change MeasurePreserving (fun x => x - a) μ μ
    simp only [sub_eq_add_neg]
    exact measurePreserving_add_right μ (-a)
  let U := hu.toLp u
  have hU : Continuous (fun _ : Coord n => U) := continuous_const
  have h := ((hU.compMeasurePreservingLp hg hm (by simp)).sub hU).norm.pow 2
  apply h.congr
  intro a
  have ha := hu.comp_measurePreserving (hm a)
  change ‖Lp.compMeasurePreserving (g a) (hm a) (hu.toLp u) - hu.toLp u‖ ^ 2 = _
  rw [Lp.toLp_compMeasurePreserving, ← MemLp.toLp_sub,
      ← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(ha.sub hu).coeFn_toLp] with x hx
  rw [hx, Real.inner_apply, pow_two]
  rfl

theorem translationControl {n : ℕ} (u : Coord n → ℝ)
    (hu : MemLp u 2 (chartLebesgue n)) (K : Set (Coord n)) (hK : IsCompact K)
    {D : ℝ} (hD : 0 < D) :
    ∀ᶠ ε : ℝ in 𝓝 0, ∀ z ∈ K,
      (∫ x, (u (x - ε • z) - u x)^2 ∂chartLebesgue n) ≤ D := by
  let F := fun p : ℝ × Coord n => ∫ x, (u (x - p.1 • p.2) - u x)^2 ∂chartLebesgue n
  have hf : Continuous F := (translated_sq_continuous u hu).comp
    (continuous_fst.smul continuous_snd)
  apply hK.eventually_forall_of_forall_eventually
  intro z _
  have hz : F (0,z) < D := by simpa [F] using hD
  exact ((hf.tendsto (0,z)).eventually (gt_mem_nhds hz)).mono fun _ h => le_of_lt h

/-- Strong commutator convergence for an arbitrary chart L² coefficient.
No differentiability or pointwise bounds on the coefficient being regularized
are required, and the scales may approach zero from either side. -/
theorem friedrichsChartConvergence {n : ℕ} (u B ρ : Coord n → ℝ) (v : Coord n)
    (hu : Measurable u) (hu2 : MemLp u 2 (chartLebesgue n))
    (hB : BoundedCoefficient B) (hρ : ContDiff ℝ 1 ρ) (hc : HasCompactSupport ρ)
    (L : ℝ) (hL : 0 ≤ L)
    (hlip : ∀ x y, |B x - B y| ≤ L * ‖x - y‖)
    (hd : ∀ y, |fderiv ℝ B y v| ≤ L) :
    let μ := chartLebesgue n
    let C := fun ε x => ∫ z, friedrichsKernel B ρ v ε x z * u (x - ε • z) ∂μ
    (∀ᶠ ε in 𝓝[≠] (0 : ℝ), Integrable (fun x => C ε x ^ 2) μ) ∧
      Tendsto (fun ε => ∫ x, C ε x ^ 2 ∂μ) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
  let μ := chartLebesgue n
  let C := fun ε x => ∫ z, friedrichsKernel B ρ v ε x z * u (x - ε • z) ∂μ
  let g := fun z : Coord n => L * (‖z‖ * |fderiv ℝ ρ z v| + |ρ z|)
  let G := (∫ z, g z ∂μ)^2
  have hG : 0 ≤ G := sq_nonneg _
  have hev (D : ℝ) (hD : 0 < D) : ∀ᶠ ε in 𝓝[≠] (0 : ℝ),
      Integrable (fun x => C ε x ^ 2) μ ∧ (∫ x, C ε x ^ 2 ∂μ) ≤ G * D := by
    filter_upwards [self_mem_nhdsWithin,
      (translationControl u hu2 _ hc hD).filter_mono nhdsWithin_le_nhds] with ε hε hb
    exact friedrichsChartCenteredBound u B ρ v hu hu2 hB hρ hc L hL hlip hd ε hε D hb
  refine ⟨(hev 1 one_pos).mono fun _ h => h.1, tendsto_order.mpr ⟨?_, ?_⟩⟩
  · intro b hb
    exact Eventually.of_forall fun ε => hb.trans_le (integral_nonneg fun _ => sq_nonneg _)
  · intro b hb
    have hp : 0 < G + 1 := by linarith
    filter_upwards [hev (b / (G + 1)) (div_pos hb hp)] with ε h
    apply h.2.trans_lt
    rw [← mul_div_assoc, div_lt_iff₀ hp]
    nlinarith

open scoped ContDiff Convolution

def moll {n : ℕ} (ρ u : Coord n → ℝ) (ε : ℝ) (x : Coord n) :=
  ∫ z, ρ z * u (x - ε • z) ∂chartLebesgue n

private theorem scaled_local {n : ℕ} {u : Coord n → ℝ}
    (hu : Measurable u) (hu2 : MemLp u 2 (chartLebesgue n)) {ε : ℝ} (hε : ε ≠ 0) :
    LocallyIntegrable (fun x => u (ε • x)) (chartLebesgue n) := by
  have hm : Measurable (fun x => u (ε • x)) :=
    hu.comp (continuous_id.const_smul ε).measurable
  exact ((memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr
    (hu2.integrable_sq.comp_smul hε)).locallyIntegrable (by norm_num)

theorem moll_integrable {n : ℕ} {ρ u : Coord n → ℝ}
    (hu : Measurable u) (hu2 : MemLp u 2 (chartLebesgue n))
    (hρ : Continuous ρ) (hc : HasCompactSupport ρ) {ε : ℝ} (hε : ε ≠ 0) (x : Coord n) :
    Integrable (fun z => ρ z * u (x - ε • z)) (chartLebesgue n) := by
  have h := hc.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ) hρ
    (scaled_local hu hu2 hε) (ε⁻¹ • x)
  change Integrable (fun z => ρ z * u (ε • (ε⁻¹ • x - z))) (chartLebesgue n) at h
  simpa only [smul_sub, smul_inv_smul₀ hε] using h

theorem moll_smooth_deriv {n : ℕ} {ρ u : Coord n → ℝ}
    (hu : Measurable u) (hu2 : MemLp u 2 (chartLebesgue n))
    (hρ : ContDiff ℝ ∞ ρ) (hc : HasCompactSupport ρ) {ε : ℝ} (hε : ε ≠ 0) :
    ContDiff ℝ ∞ (moll ρ u ε) ∧
    ∀ x v, fderiv ℝ (moll ρ u ε) x v =
      ε⁻¹ * ∫ z, fderiv ℝ ρ z v * u (x - ε • z) ∂chartLebesgue n := by
  let L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.lsmul ℝ ℝ
  let U := fun z => u (ε • z)
  let S := fun x : Coord n => ε⁻¹ • x
  let μ := chartLebesgue n
  have he : moll ρ u ε = (ρ ⋆[L, μ] U) ∘ S := by
    funext x
    rw [Function.comp_apply, convolution_def]
    change _ = ∫ z, ρ z * u (ε • (ε⁻¹ • x - z)) ∂chartLebesgue n
    simp only [smul_sub, smul_inv_smul₀ hε, moll]
  rw [he]
  have hu' : LocallyIntegrable U μ := scaled_local hu hu2 hε
  constructor
  · exact (hc.contDiff_convolution_left L hρ hu').comp (by unfold S; fun_prop)
  · intro x v
    have hρ1 : ContDiff ℝ 1 ρ := hρ.of_le (by simp)
    have h := (hc.hasFDerivAt_convolution_left L hρ1 hu' (S x)).comp x
      ((hasFDerivAt_id (𝕜 := ℝ) x).const_smul ε⁻¹)
    have hi := (hc.fderiv ℝ).convolutionExists_left (L.precompL (Coord n))
      (hρ1.continuous_fderiv one_ne_zero) hu' (S x)
    rw [h.fderiv, ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply,
        map_smul, smul_eq_mul, convolution_def, ContinuousLinearMap.integral_apply hi]
    change ε⁻¹ * (∫ z, fderiv ℝ ρ z v * u (ε • (ε⁻¹ • x - z)) ∂chartLebesgue n) = _
    simp only [smul_sub, smul_inv_smul₀ hε]

theorem moll_convergence {n : ℕ} {ρ u : Coord n → ℝ}
    (hu : Measurable u) (hu2 : MemLp u 2 (chartLebesgue n))
    (hρ : ContDiff ℝ ∞ ρ) (hc : HasCompactSupport ρ) (hp : ∀ z, 0 ≤ ρ z)
    (hm : (∫ z, ρ z ∂chartLebesgue n) = 1) :
    (∀ᶠ ε in 𝓝[≠] (0 : ℝ), Integrable (fun x => (moll ρ u ε x - u x)^2) (chartLebesgue n)) ∧
      Tendsto (fun ε => ∫ x, (moll ρ u ε x - u x)^2 ∂chartLebesgue n)
        (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
  let μ := chartLebesgue n
  have hev (D : ℝ) (hD : 0 < D) : ∀ᶠ ε in 𝓝[≠] (0 : ℝ),
      Integrable (fun x => (moll ρ u ε x - u x)^2) μ ∧
        (∫ x, (moll ρ u ε x - u x)^2 ∂μ) ≤ D := by
    filter_upwards [self_mem_nhdsWithin,
      (translationControl u hu2 _ hc hD).filter_mono nhdsWithin_le_nhds] with ε he hb
    have hε : ε ≠ 0 := he
    let W := fun p : Coord n × Coord n => u (p.2 - ε • p.1) - u p.2
    have hshift : Continuous (fun p : Coord n × Coord n => p.2 - ε • p.1) :=
      continuous_snd.sub (continuous_fst.const_smul ε)
    have hW : Measurable W := (hu.comp hshift.measurable).sub (hu.comp measurable_snd)
    have hW2 (z : Coord n) : Integrable (fun x => W (z,x) ^ 2) μ := by
      have ht : MemLp (fun x => u (x - ε • z)) 2 μ := by
        simp only [sub_eq_add_neg]
        exact hu2.comp_measurePreserving (measurePreserving_add_right μ (-(ε • z)))
      exact (ht.sub hu2).integrable_sq
    obtain ⟨hAi, -, hA⟩ := weightedChartSquare W ρ hW hW2 hρ.continuous hc hp D
      (fun z hz => hb z (subset_closure hz))
    let A := fun x => ∫ z, ρ z * |W (z,x)| ∂μ
    have hsq (x : Coord n) : (moll ρ u ε x - u x)^2 ≤ A x ^ 2 := by
      have hw : moll ρ u ε x - u x = ∫ z, ρ z * W (z,x) ∂μ := by
        simp only [W, mul_sub]
        rw [integral_sub (moll_integrable hu hu2 hρ.continuous hc hε x)
          ((hρ.continuous.integrable_of_hasCompactSupport hc).mul_const (u x)),
          integral_mul_const, hm, one_mul]
        rfl
      rw [hw, ← sq_abs]
      apply pow_le_pow_left₀ (abs_nonneg _)
      simpa only [A, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hp _)] using
        norm_integral_le_integral_norm (μ := μ) (fun z => ρ z * W (z,x))
    have hi : Integrable (fun x => (moll ρ u ε x - u x)^2) μ := by
      have hmc := (moll_smooth_deriv hu hu2 hρ hc hε).1.continuous.measurable
      apply hAi.mono' ((hmc.sub hu).pow_const 2).aestronglyMeasurable
      filter_upwards with x
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hsq x
    exact ⟨hi, (integral_mono hi hAi hsq).trans (by simpa only [hm, one_pow, one_mul] using hA)⟩
  refine ⟨(hev 1 one_pos).mono fun _ h => h.1, tendsto_order.mpr ⟨?_, ?_⟩⟩
  · intro b hb
    exact Eventually.of_forall fun ε => hb.trans_le (integral_nonneg fun _ => sq_nonneg _)
  · intro b hb
    filter_upwards [hev (b/2) (half_pos hb)] with ε h
    exact h.2.trans_lt (half_lt_self hb)

variable {n : ℕ}

private def testAt (ρ : Coord n → ℝ) (ε : ℝ) (x y : Coord n) :=
  ρ (ε⁻¹ • (x - y))

private def scaling (n : ℕ) (ε : ℝ) : ℝ := |(ε ^ Module.finrank ℝ (Coord n))⁻¹|

private theorem scaling_integral (f : Coord n → ℝ) (ε : ℝ) (x : Coord n) :
    (∫ z, f (x - ε • z) ∂chartLebesgue n) =
      scaling n ε * ∫ y, f y ∂chartLebesgue n := by
  rw [Measure.integral_comp_smul (chartLebesgue n) (fun t => f (x-t)) ε,
      integral_sub_left_eq_self]
  rfl

private theorem scaled_test (ρ : Coord n → ℝ) (hρ : ContDiff ℝ ∞ ρ)
    (hc : HasCompactSupport ρ) {ε : ℝ} (hε : ε ≠ 0) (x : Coord n) :
    ContDiff ℝ ∞ (testAt ρ ε x) ∧ HasCompactSupport (testAt ρ ε x) ∧
    ∀ z v, testAt ρ ε x (x - ε • z) = ρ z ∧
      fderiv ℝ (testAt ρ ε x) (x - ε • z) v = -(ε⁻¹ * fderiv ℝ ρ z v) := by
  refine ⟨by unfold testAt; fun_prop, ?_, ?_⟩
  · exact hc.comp_homeomorph ((Homeomorph.subLeft x).trans
      (Homeomorph.smulOfNeZero ε⁻¹ (inv_ne_zero hε)))
  · intro z v
    let τ := fun y : Coord n => ε⁻¹ • (x-y)
    have ht : τ (x - ε • z) = z := by simp [τ, hε]
    have hd := (((hasFDerivAt_id (𝕜 := ℝ) (x - ε • z)).const_sub x).const_smul ε⁻¹)
    change HasFDerivAt τ _ _ at hd
    have h := ((hρ.differentiable (by simp) (τ (x - ε • z))).hasFDerivAt.comp _ hd)
    change HasFDerivAt (testAt ρ ε x) _ _ at h
    refine ⟨congrArg ρ ht, ?_⟩
    rw [h.fderiv, ht]
    simp [smul_eq_mul]

/-- Distribution pairing for the non-divergence form term B ∂ᵥu. -/
def weakTerm (u B : Coord n → ℝ) (v : Coord n) (ψ : Coord n → ℝ) :=
  ∫ y, (-(fderiv ℝ (B * ψ) y v)) * u y ∂chartLebesgue n

private theorem weakTerm_commutator (u B ρ : Coord n → ℝ) (v : Coord n)
    (hu : Measurable u) (hu2 : MemLp u 2 (chartLebesgue n))
    (hB : BoundedCoefficient B) (hρ : ContDiff ℝ ∞ ρ) (hc : HasCompactSupport ρ)
    {ε : ℝ} (hε : ε ≠ 0) (x : Coord n) :
    B x * fderiv ℝ (moll ρ u ε) x v - scaling n ε * weakTerm u B v (testAt ρ ε x) =
      ∫ z, friedrichsKernel B ρ v ε x z * u (x - ε • z) ∂chartLebesgue n := by
  let ψ := testAt ρ ε x
  obtain ⟨hs,hk,he⟩ := scaled_test ρ hρ hc hε x
  have hr := test_derivative_L2 v hB (hs.of_le (by simp)) hk
  have hdρ : Continuous (fun z => fderiv ℝ ρ z v) :=
    (hρ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdk : HasCompactSupport (fun z => fderiv ℝ ρ z v) :=
    (hc.fderiv ℝ).comp_left (g := fun L : Coord n →L[ℝ] ℝ => L v) (by simp)
  have hi := moll_integrable hu hu2 hdρ hdk hε x
  have hj := ((hr.integrable_mul hu2).comp_sub_left x).comp_smul hε
  change Integrable (fun z => -(fderiv ℝ (B * testAt ρ ε x) (x - ε • z) v) *
    u (x - ε • z)) (chartLebesgue n) at hj
  rw [(moll_smooth_deriv hu hu2 hρ hc hε).2 x v, weakTerm, ← scaling_integral _ ε x,
      ← integral_const_mul, ← integral_const_mul,
      ← integral_sub (hi.const_mul ε⁻¹ |>.const_mul (B x)) hj]
  apply integral_congr_ae
  filter_upwards with z
  have h := ((hB.diff (x - ε • z)).hasFDerivAt.mul
    (hs.differentiable (by simp) (x - ε • z)).hasFDerivAt)
  rw [h.fderiv]
  simp only [smul_apply, add_apply, smul_eq_mul, (he z v).1, (he z v).2,
    friedrichsKernel, div_eq_mul_inv]
  ring

/-- A chartwise strong L² limit, expressed as convergence of square integrals.
The integrability clause prevents a non-integrable error from being interpreted
as having vanishing integral. -/
def ChartDecay (A : ℝ → Coord n → ℝ) : Prop :=
  (∀ᶠ ε in 𝓝[≠] (0 : ℝ), Integrable (fun x => A ε x ^ 2) (chartLebesgue n)) ∧
    Tendsto (fun ε => ∫ x, A ε x ^ 2 ∂chartLebesgue n) (𝓝[≠] (0 : ℝ)) (𝓝 0)

private theorem chart_decay_sum {ι : Type*} [Fintype ι]
    (A : ι → ℝ → Coord n → ℝ) (B : ℝ → Coord n → ℝ)
    (h : ∀ i, ChartDecay (A i))
    (he : ∀ ε : ℝ, ε ≠ 0 → ∀ x, B ε x = ∑ i, A i ε x)
    (hm : ∀ ε : ℝ, ε ≠ 0 → Measurable (B ε)) : ChartDecay B := by
  let μ := chartLebesgue n
  let c := (Fintype.card ι : ℝ)
  let S := fun ε => c * ∑ i, ∫ x, A i ε x ^ 2 ∂μ
  have hs : Tendsto S (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    have ht := tendsto_finsetSum (f := fun i ε => ∫ x, A i ε x ^ 2 ∂μ)
      (a := fun _ => (0 : ℝ)) Finset.univ (fun i _ => (h i).2)
    simpa only [S, Finset.sum_const_zero, mul_zero] using ht.const_mul c
  have hb : ∀ᶠ ε in 𝓝[≠] (0 : ℝ),
      Integrable (fun x => B ε x ^ 2) μ ∧ (∫ x, B ε x ^ 2 ∂μ) ≤ S ε := by
    have hi : ∀ᶠ ε in 𝓝[≠] (0 : ℝ), ∀ i, Integrable (fun x => A i ε x ^ 2) μ :=
      eventually_all.mpr fun i => (h i).1
    filter_upwards [hi, self_mem_nhdsWithin] with ε hε hne
    have hj := (integrable_finsetSum (f := fun i x => A i ε x ^ 2) Finset.univ
      (fun i _ => hε i)).const_mul c
    have hsq (x : Coord n) : B ε x ^ 2 ≤ c * ∑ i, A i ε x ^ 2 := by
      rw [he ε hne x]
      simpa [c] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun _ : ι => (1 : ℝ)) (fun i => A i ε x)
    have hk : Integrable (fun x => B ε x ^ 2) μ := by
      apply hj.mono' ((hm ε hne).pow_const 2).aestronglyMeasurable
      filter_upwards with x
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hsq x
    refine ⟨hk, (integral_mono hk hj hsq).trans_eq ?_⟩
    rw [integral_const_mul,
      integral_finsetSum (f := fun i x => A i ε x ^ 2) Finset.univ (fun i _ => hε i)]
  exact ⟨hb.mono fun _ h => h.1,
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hs
      (Eventually.of_forall fun _ => integral_nonneg fun _ => sq_nonneg _)
      (hb.mono fun _ h => h.2)⟩

/-- The weak equation for one row of a first-order, non-divergence-form
system. Repeated components and directions in the row are allowed. -/
def ChartEquation {ι : Type*} [Fintype ι]
    (u B : ι → Coord n → ℝ) (v : ι → Coord n) (F : Coord n → ℝ) : Prop :=
  ∀ ψ : Coord n → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
    (∑ i, weakTerm (u i) (B i) (v i) ψ) = ∫ y, ψ y * F y ∂chartLebesgue n

/-- Friedrichs graph approximation in coordinates. The equation is tested
only on smooth compactly supported functions, and no derivative of any
individual input is required to be a function. -/
theorem friedrichsChartSystem {ι : Type*} [Fintype ι]
    (u B : ι → Coord n → ℝ) (v : ι → Coord n) (F ρ : Coord n → ℝ)
    (hu : ∀ i, Measurable (u i)) (hu2 : ∀ i, MemLp (u i) 2 (chartLebesgue n))
    (hF : Measurable F) (hF2 : MemLp F 2 (chartLebesgue n))
    (hB : ∀ i, BoundedCoefficient (B i))
    (hρ : ContDiff ℝ ∞ ρ) (hc : HasCompactSupport ρ) (hp : ∀ z, 0 ≤ ρ z)
    (hm : (∫ z, ρ z ∂chartLebesgue n) = 1)
    (hweak : ChartEquation u B v F) :
    (∀ ε : ℝ, ε ≠ 0 → ∀ i, ContDiff ℝ ∞ (moll ρ (u i) ε)) ∧
    (∀ i, ChartDecay (fun ε x => moll ρ (u i) ε x - u i x)) ∧
    ChartDecay (fun ε x =>
      (∑ i, B i x * fderiv ℝ (moll ρ (u i) ε) x (v i)) - F x) := by
  have hs (ε : ℝ) (he : ε ≠ 0) (i : ι) :=
    (moll_smooth_deriv (hu i) (hu2 i) hρ hc he).1
  refine ⟨hs, fun i => moll_convergence (hu i) (hu2 i) hρ hc hp hm, ?_⟩
  let C := fun i ε x => ∫ z,
    friedrichsKernel (B i) ρ (v i) ε x z * u i (x - ε • z) ∂chartLebesgue n
  let A : Option ι → ℝ → Coord n → ℝ :=
    fun j => Option.elim j (fun ε x => moll ρ F ε x - F x) C
  apply chart_decay_sum A
  · intro j
    cases j with
    | none => exact moll_convergence hF hF2 hρ hc hp hm
    | some i =>
      obtain ⟨L,hL,hlip,hd⟩ := compact_bounds (hB i) (v i)
      exact friedrichsChartConvergence (u i) (B i) ρ (v i) (hu i) (hu2 i) (hB i)
        (hρ.of_le (by simp)) hc L hL hlip hd
  · intro ε he x
    obtain ⟨ht,hk,htest⟩ := scaled_test ρ hρ hc he x
    have hf : moll ρ F ε x = scaling n ε * ∑ i, weakTerm (u i) (B i) (v i) (testAt ρ ε x) := by
      rw [hweak _ ht hk, ← scaling_integral _ ε x]
      unfold moll
      exact integral_congr_ae (Eventually.of_forall fun z =>
        congrArg (· * F (x - ε • z)) ((htest z 0).1.symm))
    rw [Fintype.sum_option]
    change _ = (moll ρ F ε x - F x) + ∑ i, C i ε x
    have hci (i : ι) := weakTerm_commutator (u i) (B i) ρ (v i) (hu i)
      (hu2 i) (hB i) hρ hc he x
    simp only [C, ← hci, Finset.sum_sub_distrib, ← Finset.mul_sum, hf]
    ring
  · intro ε he
    apply Measurable.sub _ hF
    apply Finset.measurable_sum
    intro i _
    exact (hB i).diff.continuous.measurable.mul
      (((hs ε he i).continuous_fderiv (by simp)).clm_apply continuous_const).measurable

/-- A compact chart localization remains inside the chart under regularization. -/
theorem moll_support_chart {n : ℕ} (u ρ : Coord n → ℝ) {O : Set (Coord n)}
    (hO : IsOpen O) (hu : HasCompactSupport u) (hU : tsupport u ⊆ O)
    (hc : HasCompactSupport ρ) :
    ∀ᶠ ε : ℝ in 𝓝 0, HasCompactSupport (moll ρ u ε) ∧ tsupport (moll ρ u ε) ⊆ O := by
  let K := tsupport u ×ˢ tsupport ρ
  have hk : IsCompact K := hu.isCompact.prod hc.isCompact
  let F := fun (ε : ℝ) (p : Coord n × Coord n) => p.1 + ε • p.2
  have hf : Continuous (Function.uncurry F) :=
    continuous_snd.fst.add (continuous_fst.smul continuous_snd.snd)
  have hev : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ z ∈ K, F ε z ∈ O := by
    refine hk.eventually_forall_of_forall_eventually ?_
    intro z hz
    have hz' : F 0 z ∈ O := by simpa only [F, zero_smul, add_zero] using hU hz.1
    exact (hf.tendsto (0,z)).eventually (hO.mem_nhds hz')
  filter_upwards [hev] with ε hε
  have him := hk.image (show Continuous (F ε) from
    continuous_fst.add (continuous_snd.const_smul ε))
  have hs : tsupport (moll ρ u ε) ⊆ F ε '' K := by
    apply closure_minimal _ him.isClosed
    intro x hx
    by_contra hout
    apply hx
    unfold moll
    apply integral_eq_zero_of_ae
    filter_upwards with z
    by_cases hρ : ρ z = 0
    · simp [hρ]
    by_cases hu' : u (x - ε • z) = 0
    · simp [hu']
    exact (hout ⟨(x - ε • z,z), ⟨subset_closure hu', subset_closure hρ⟩,
      sub_add_cancel _ _⟩).elim
  exact ⟨him.of_isClosed_subset (isClosed_tsupport _) hs,
    hs.trans (Set.image_subset_iff.mpr fun p hp => hε p hp)⟩

open HermitianTwoForm

section Energy

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {Y : Type*} [MeasurableSpace Y] {A : Type*} [Ring A] [Algebra ℝ A]
  {S : Type*}

/-- Pointwise norm square of (Λα, √2 α⁻) in an adapted orthonormal frame. -/
def symbolSquare (e : OrthonormalBasis (Fin n × Bool) ℝ V)
    (J : V →ₗᵢ[ℝ] V) (α : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) : ℝ :=
  (∑ i, α (e (i,false)) (J (e (i,false))))^2 +
    2 * exteriorNormSq e ((2 : ℝ)⁻¹ • (α - α.compl₁₂ J.toLinearMap J.toLinearMap))

private theorem small_dimension (h : n < 2)
    (e : OrthonormalBasis (Fin n × Bool) ℝ V) (J : V →ₗᵢ[ℝ] V)
    (hJ : ∀ i, J (e (i, false)) = e (i, true)) (hJJ : ∀ v, J (J v) = -v)
    (α : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (ha : α.IsAlt) :
    symbolSquare e J α = exteriorNormSq e α := by
  unfold symbolSquare
  rw [exteriorNormSq_anti e J hJ hJJ α ha]
  have ht (i : Fin n) : Finset.univ.filter (i < ·) = ∅ := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
      iff_false]
    omega
  simp only [hJ, exteriorNormSq, normSq, ht, Finset.sum_empty, Finset.sum_const_zero,
    add_zero, Pi.zero_apply, zero_pow (by decide : 2 ≠ 0), mul_zero]
  interval_cases n <;> simp

/-- Smooth exterior forms with a normalized oriented volume functional.
The graded Leibniz rule uses the parity involution. The boundary operator
of the integration current is zero on a closed manifold. -/
structure SmoothCalculus (n : ℕ) (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (Y : Type*) [MeasurableSpace Y] (A : Type*) [Ring A] [Algebra ℝ A] (S : Type*) where
  μ : Measure Y
  e : OrthonormalBasis (Fin n × Bool) ℝ V
  J : V →ₗᵢ[ℝ] V
  adapted : ∀ i, J (e (i, false)) = e (i, true)
  complex : ∀ v, J (J v) = -v
  omegaForm : A
  d : A →ₗ[ℝ] A
  parity : A → A
  grade : ℕ → Submodule ℝ A
  decomposition : DirectSum.IsInternal grade
  unit_degree : (1 : A) ∈ grade 0
  mul_degree : ∀ m k, ∀ a ∈ grade m, ∀ b ∈ grade k, a * b ∈ grade (m + k)
  d_degree : ∀ m, ∀ a ∈ grade m, d a ∈ grade (m + 1)
  form_degree : omegaForm ∈ grade 2
  parity_linear : ∀ (a b : A) (r : ℝ), parity (r • a + b) = r • parity a + parity b
  parity_involutive : Function.Involutive parity
  parity_degree : ∀ k, ∀ a ∈ grade k, parity a = ((-1 : ℝ) ^ k) • a
  d_mul : ∀ a b, d (a * b) = d a * b + parity a * d b
  d_one : d 1 = 0
  d_d : ∀ a, d (d a) = 0
  closed : d omegaForm = 0
  ev : Y → A →ₐ[ℝ] ExteriorAlgebra ℝ (V →ₗ[ℝ] ℝ)
  measurable_coefficients : ∀ a (ℓ : ExteriorAlgebra ℝ (V →ₗ[ℝ] ℝ) →ₗ[ℝ] ℝ),
    Measurable (fun y => ℓ (ev y a))
  ev_degree : ∀ k, ∀ a ∈ grade k, ∀ y, ev y a ∈
    Submodule.span ℝ (Set.range (fun t => ExteriorAlgebra.ιMulti ℝ k
      (t : Fin k → (V →ₗ[ℝ] ℝ))))
  fundamental : ∀ y, ev y omegaForm = exteriorIn e ((innerₗ V).comp J.toLinearMap)
  top : ExteriorAlgebra ℝ (V →ₗ[ℝ] ℝ) →ₗ[ℝ] ℝ
  top_degree : ∀ k, k ≠ 2 * n → ∀ t : Fin k → (V →ₗ[ℝ] ℝ),
    top (ExteriorAlgebra.ιMulti ℝ k t) = 0
  oriented : top ((n.factorial : ℝ)⁻¹ • exteriorIn e ((innerₗ V).comp J.toLinearMap) ^ n) = 1
  stokes : ∀ β, (∫ y, top (ev y (d β)) ∂μ) = 0
  one : S → A
  one_degree : ∀ b, one b ∈ grade 1
  two : S → Y → V →ₗ[ℝ] V →ₗ[ℝ] ℝ
  alt : ∀ b y, (two b y).IsAlt
  eval_d : ∀ b y, ev y (d (one b)) = exteriorIn e (two b y)
  int_d : ∀ b, Integrable (fun y => exteriorNormSq e (two b y)) μ
  int_D : ∀ b, Integrable (fun y => symbolSquare e J (two b y)) μ

/-- Global smooth energy identity, including dimensions zero and one. -/
theorem smoothEnergy (M : SmoothCalculus n V Y A S) (b : S) :
    (∫ y, exteriorNormSq M.e (M.two b y) ∂M.μ) =
      ∫ y, symbolSquare M.e M.J (M.two b y) ∂M.μ := by
  by_cases hn : 2 ≤ n
  · let c := ((n - 2).factorial : ℝ)⁻¹
    let β := M.one b * M.d (M.one b) * (c • M.omegaForm^(n-2))
    have hpow (k : ℕ) : M.d (M.omegaForm ^ k) = 0 := by
      induction k with
      | zero => rw [pow_zero, M.d_one]
      | succ k ih => rw [pow_succ, M.d_mul, M.closed, ih, zero_mul, mul_zero, add_zero]
    have hβ : M.d β = M.d (M.one b) ^ 2 * (c • M.omegaForm^(n-2)) := by
      unfold β
      rw [M.d_mul, M.d_mul, map_smul, hpow, M.d_d, smul_zero, mul_zero,
        add_zero, mul_zero, add_zero, pow_two]
    have he (y : Y) : M.top (M.ev y (M.d β)) =
        symbolSquare M.e M.J (M.two b y) - exteriorNormSq M.e (M.two b y) := by
      rw [hβ, map_mul, map_pow, M.eval_d, map_smul, map_pow, M.fundamental]
      have h := hermitianTwoFormWedgeIdentity hn M.e M.J M.adapted M.complex
        (M.two b y) (M.alt b y)
      dsimp only at h
      unfold c
      rw [h, map_smul, M.oriented, smul_eq_mul, mul_one]
      unfold symbolSquare
      ring
    apply Eq.symm
    apply sub_eq_zero.mp
    rw [← integral_sub (M.int_D b) (M.int_d b)]
    exact (integral_congr_ae (Eventually.of_forall fun y => (he y).symm)).trans (M.stokes β)
  · exact integral_congr_ae (Eventually.of_forall fun y =>
      (small_dimension (lt_of_not_ge hn) M.e M.J M.adapted M.complex _ (M.alt b y)).symm)

end Energy

/-- Class of a square-integrable coordinate coefficient. -/
def chartClass {n : ℕ} (u : Coord n → ℝ) : Lp ℝ 2 (chartLebesgue n) := by
  classical
  exact if h : MemLp u 2 (chartLebesgue n) then h.toLp u else 0

theorem chartClass_limit {n : ℕ} {u : Coord n → ℝ} {f : ℝ → Coord n → ℝ}
    (hu : Measurable u) (hu2 : MemLp u 2 (chartLebesgue n))
    (hf : ∀ ε : ℝ, ε ≠ 0 → Measurable (f ε))
    (h : ChartDecay (fun ε x => f ε x - u x)) :
    Tendsto (fun ε => chartClass (f ε)) (𝓝[≠] (0 : ℝ)) (𝓝 (chartClass u)) := by
  have ht := (Real.continuous_sqrt.tendsto 0).comp h.2
  rw [Real.sqrt_zero] at ht
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply ht.congr'
  filter_upwards [h.1, self_mem_nhdsWithin] with ε hi he
  have ha : MemLp (f ε - u) 2 (chartLebesgue n) :=
    (memLp_two_iff_integrable_sq ((hf ε he).sub hu).aestronglyMeasurable).mpr hi
  have hb : MemLp (f ε) 2 (chartLebesgue n) := by
    simpa only [sub_add_cancel] using ha.add hu2
  have heq : (∫ x, (f ε x - u x)^2 ∂chartLebesgue n) =
      ‖hb.toLp (f ε) - hu2.toLp u‖ ^ 2 := by
    rw [← MemLp.toLp_sub, ← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [ha.coeFn_toLp] with x hx
    rw [hx, Real.inner_apply, pow_two]
    rfl
  simp only [Function.comp_apply, heq, Real.sqrt_sq (norm_nonneg _),
    chartClass, dite_eq_left hu2, dite_eq_left hb]

/-- Choose a compactly supported C¹ cutoff equal to one on a neighborhood
of the prescribed compact set inside an arbitrary open chart. -/
theorem local_cutoff {n : ℕ} {D K : Set (Coord n)}
    (hd : IsOpen D) (hk : IsCompact K) (hi : K ⊆ D) :
    ∃ O : Set (Coord n), ∃ η : Coord n → ℝ, IsOpen O ∧ K ⊆ O ∧
      (∀ x ∈ O, η x = 1) ∧ HasCompactSupport η ∧ tsupport η ⊆ D ∧
      ContDiff ℝ 1 η := by
  obtain ⟨V,hv,hs,hc,hk'⟩ := exists_open_between_and_isCompact_closure hk hd hi
  obtain ⟨O,ho,hs',hc',-⟩ := exists_open_between_and_isCompact_closure hk hv hs
  obtain ⟨η,hη,-,he,h1⟩ := exists_contDiff_support_eq_eq_one_iff (n := 1) hv
    isClosed_closure hc'
  have ht : tsupport η = closure V := by rw [tsupport, he]
  exact ⟨O,η,ho,hs',fun x hx => (h1 x).mp (subset_closure hx),
    show IsCompact (tsupport η) by rw [ht]; exact hk', ht.subset.trans hc, hη⟩

section Assembly

variable {n : ℕ} {I R K P : Type*} [Fintype I] [Fintype R] [Fintype K] [Fintype P]
  {H E : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Type*}

abbrev ChartArray (n : ℕ) (P I : Type*) := P → I → Lp ℝ 2 (chartLebesgue n)

def classes {n : ℕ} {P I : Type*} (u : P → I → Coord n → ℝ) : ChartArray n P I :=
  fun p i => chartClass (u p i)

def localRow (B : P → R → K → Coord n → ℝ) (v : P → R → K → Coord n)
    (pick : P → R → K → I) (w : P → I → Coord n → ℝ) (p : P) (r : R) (x : Coord n) :=
  ∑ k, B p r k x * fderiv ℝ (w p (pick p r k)) x (v p r k)

/-- Finite patch data of a first-order differential operator D on a
closed manifold, in local frames with no zeroth-order term. The two
localizations represent χₚa and σ_D(dχₚ)a. The push maps extend
components by zero and sum them. Their two identities express
∑χₚ = 1 and ∑dχₚ = 0. Smooth patch data extend inside the patch
by the indicated differential expression. -/
structure Localizations (n : ℕ) (P I R K : Type*)
    [Fintype P] [Fintype I] [Fintype R] [Fintype K] (S : Type*) (H E : Type*)
    [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (inc : S → H) (D : S → E) where
  dom : P → Set (Coord n)
  open_dom : ∀ p, IsOpen (dom p)
  cut : H → P → I → Coord n → ℝ
  symbol : H → P → R → Coord n → ℝ
  cut_meas : ∀ a p i, Measurable (cut a p i)
  cut_L2 : ∀ a p i, MemLp (cut a p i) 2 (chartLebesgue n)
  cut_compact : ∀ a p i, HasCompactSupport (cut a p i)
  cut_dom : ∀ a p i, tsupport (cut a p i) ⊆ dom p
  symbol_meas : ∀ a p r, Measurable (symbol a p r)
  symbol_L2 : ∀ a p r, MemLp (symbol a p r) 2 (chartLebesgue n)
  push : ChartArray n P I →L[ℝ] H
  pushD : ChartArray n P R →L[ℝ] E
  partition : ∀ a, push (classes (cut a)) = a
  partition_diff : ∀ a, pushD (classes (symbol a)) = 0
  B : P → R → K → Coord n → ℝ
  v : P → R → K → Coord n
  pick : P → R → K → I
  regular_B : ∀ p r k, ChartCoefficientOn (dom p) (B p r k)
  extend : ∀ w, (∀ p i, ContDiff ℝ ∞ (w p i) ∧ HasCompactSupport (w p i) ∧
      tsupport (w p i) ⊆ dom p) →
    ∃ b, inc b = push (classes w) ∧ D b = pushD (classes (localRow B v pick w))

variable {inc : S → H} {D : S → E}

def Localizations.WeakZero (L : Localizations n P I R K S H E inc D) (a : H) : Prop :=
  ∃ (O : P → Set (Coord n)) (F : P → R → K → Coord n → ℝ),
    (∀ p, IsOpen (O p)) ∧ (∀ p i, tsupport (L.cut a p i) ⊆ O p) ∧
    (∀ p r k x, x ∈ O p → F p r k x = L.B p r k x) ∧
    (∀ p r k, BoundedCoefficient (F p r k) ∧ HasCompactSupport (F p r k)) ∧
    ∀ p r, ChartEquation (fun k => L.cut a p (L.pick p r k)) (F p r) (L.v p r)
      (L.symbol a p r)

/-- Finite patch assembly of Friedrichs' construction. -/
theorem Localizations.graph_closure
    (L : Localizations n P I R K S H E inc D) (a : H) (h : L.WeakZero a) :
    (a, (0 : E)) ∈ closure (Set.range (fun b => (inc b, D b))) := by
  obtain ⟨O,F,hO,hcut,hFE,hF,hweak⟩ := h
  let bump : ContDiffBump (0 : Coord n) := ⟨1, 2, by norm_num, by norm_num⟩
  let ρ := bump.normed (chartLebesgue n)
  have hρ : ContDiff ℝ ∞ ρ := bump.contDiff_normed
  have hc : HasCompactSupport ρ := bump.hasCompactSupport_normed
  have hp : ∀ z, 0 ≤ ρ z := bump.nonneg_normed
  have hm : (∫ z, ρ z ∂chartLebesgue n) = 1 := bump.integral_normed
  let w := fun ε p i => moll ρ (L.cut a p i) ε
  let dw := fun ε => localRow F L.v L.pick (w ε)
  have hs (ε : ℝ) (he : ε ≠ 0) (p : P) (i : I) : ContDiff ℝ ∞ (w ε p i) :=
    (moll_smooth_deriv (L.cut_meas a p i) (L.cut_L2 a p i) hρ hc he).1
  have ht : Tendsto (fun ε => classes (w ε)) (𝓝[≠] (0 : ℝ)) (𝓝 (classes (L.cut a))) := by
    refine tendsto_pi_nhds.mpr fun p => tendsto_pi_nhds.mpr fun i => ?_
    exact chartClass_limit (f := fun ε => w ε p i) (L.cut_meas a p i) (L.cut_L2 a p i)
      (fun ε he => (hs ε he p i).continuous.measurable)
      (moll_convergence (L.cut_meas a p i) (L.cut_L2 a p i) hρ hc hp hm)
  have hd : Tendsto (fun ε => classes (dw ε)) (𝓝[≠] (0 : ℝ))
      (𝓝 (classes (L.symbol a))) := by
    refine tendsto_pi_nhds.mpr fun p => tendsto_pi_nhds.mpr fun r => ?_
    have hd' := friedrichsChartSystem (fun k => L.cut a p (L.pick p r k))
      (F p r) (L.v p r) (L.symbol a p r) ρ
      (fun k => L.cut_meas a p _) (fun k => L.cut_L2 a p _)
      (L.symbol_meas a p r) (L.symbol_L2 a p r)
      (fun k => (hF p r k).1)
      hρ hc hp hm (hweak p r)
    refine chartClass_limit (f := fun ε => dw ε p r)
      (L.symbol_meas a p r) (L.symbol_L2 a p r) ?_ hd'.2.2
    intro ε he
    apply Finset.measurable_sum
    intro k _
    exact (hF p r k).1.diff.continuous.measurable.mul
      (((hs ε he p (L.pick p r k)).continuous_fderiv (by simp)).clm_apply
        continuous_const).measurable
  have ht' := (L.push.continuous.tendsto _).comp ht
  have hd' := (L.pushD.continuous.tendsto _).comp hd
  rw [L.partition] at ht'
  rw [L.partition_diff] at hd'
  have hev : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ p i,
      HasCompactSupport (w ε p i) ∧ tsupport (w ε p i) ⊆ L.dom p ∧ tsupport (w ε p i) ⊆ O p :=
    eventually_all.mpr fun p => eventually_all.mpr fun i =>
      ((moll_support_chart _ _ (L.open_dom p) (L.cut_compact a p i) (L.cut_dom a p i) hc).and
        (moll_support_chart _ _ (hO p) (L.cut_compact a p i) (hcut p i) hc)).mono
          fun _ h => ⟨h.1.1,h.1.2,h.2.2⟩
  apply mem_closure_of_tendsto (ht'.prodMk_nhds hd')
  filter_upwards [self_mem_nhdsWithin, hev.filter_mono nhdsWithin_le_nhds] with ε he hz
  obtain ⟨b,hb,hb'⟩ := L.extend (w ε) (fun p i => ⟨hs ε he p i, (hz p i).1, (hz p i).2.1⟩)
  have hdw : localRow L.B L.v L.pick (w ε) = dw ε := by
    funext p r x
    unfold dw localRow
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hx : x ∈ O p
    · rw [hFE p r k x hx]
    · have hnot : x ∉ tsupport (fderiv ℝ (w ε p (L.pick p r k))) :=
        fun h => hx ((hz p _).2.2 (tsupport_fderiv_subset ℝ h))
      simp [image_eq_zero_of_notMem_tsupport hnot]
  rw [hdw] at hb'
  exact ⟨b, Prod.ext hb hb'⟩

end Assembly
section Fields

open HermitianTwoForm
open scoped RealInnerProductSpace

variable {n : ℕ} {Y : Type*} [MeasurableSpace Y] {V : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {A : Type*} [Ring A] [Algebra ℝ A] {S : Type*}

abbrev PairIndex (n : ℕ) := Fin n ⊕ (Fin n × Fin n × Bool × Bool)

def pairCoeff (e : OrthonormalBasis (Fin n × Bool) ℝ V)
    (α : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) : PairIndex n → ℝ
  | .inl i => α (e (i,false)) (e (i,true))
  | .inr (i,j,b,c) => if i < j then α (e (i,b)) (e (j,c)) else 0

def splitCoeff (e : OrthonormalBasis (Fin n × Bool) ℝ V) (J : V →ₗᵢ[ℝ] V)
    (α : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) : Option (PairIndex n) → ℝ
  | none => ∑ i, α (e (i,false)) (J (e (i,false)))
  | some ij => pairCoeff e ((2 : ℝ)⁻¹ • (α - α.compl₁₂ J.toLinearMap J.toLinearMap)) ij

private theorem pairCoeff_sq (e : OrthonormalBasis (Fin n × Bool) ℝ V)
    (α : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) :
    ∑ i, pairCoeff e α i ^ 2 = exteriorNormSq e α := by
  rw [Fintype.sum_sum_type]
  unfold exteriorNormSq normSq
  congr 1
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_prod_type, Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_prod_type]
  by_cases hij : i < j <;> simp [pairCoeff, hij, add_assoc, add_comm]

/-- Measurable coordinates of smooth two-forms in a measurable adapted frame. -/
structure FrameIntegrability (M : SmoothCalculus n V Y A S) : Prop where
  d_coeff : ∀ b ij, MemLp (fun y => pairCoeff M.e (M.two b y) ij) 2 M.μ
  D_coeff : ∀ b ij, MemLp (fun y => splitCoeff M.e M.J (M.two b y) ij) 2 M.μ

variable {M : SmoothCalculus n V Y A S}

def FrameIntegrability.full (Q : FrameIntegrability M) (b : S) (ij : PairIndex n) :
    Lp ℝ 2 M.μ :=
  (Q.d_coeff b ij).toLp _

def FrameIntegrability.split (Q : FrameIntegrability M) (b : S) (ij : Option (PairIndex n)) :
    Lp ℝ 2 M.μ :=
  (Q.D_coeff b ij).toLp _

def weightedSquareSum {μ : Measure Y} (z : Option (PairIndex n) → Lp ℝ 2 μ) :=
  ‖z none‖^2 + 2 * ∑ i, ‖z (some i)‖^2

private theorem integrable_sq_norm {μ : Measure Y} {u : Y → ℝ} (h : MemLp u 2 μ) :
    ‖h.toLp u‖ ^ 2 = ∫ y, u y ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [h.coeFn_toLp] with y hy
  rw [hy, Real.inner_apply, pow_two]

theorem FrameIntegrability.energy (Q : FrameIntegrability M) (b : S) :
    (∑ i, ‖Q.full b i‖^2) = weightedSquareSum (Q.split b) := by
  unfold weightedSquareSum FrameIntegrability.full FrameIntegrability.split
  simp only [integrable_sq_norm]
  have h (j : PairIndex n) := (Q.d_coeff b j).integrable_sq
  have h' (j : PairIndex n) := (Q.D_coeff b (some j)).integrable_sq
  have hs := integrable_finsetSum (f := fun j y =>
      splitCoeff M.e M.J (M.two b y) (some j) ^ 2) Finset.univ (fun j _ => h' j)
  rw [← integral_finsetSum (f := fun j y => pairCoeff M.e (M.two b y) j ^ 2)
        Finset.univ (fun j _ => h j),
      ← integral_finsetSum (f := fun j y => splitCoeff M.e M.J (M.two b y) (some j) ^ 2)
        Finset.univ (fun j _ => h' j), ← integral_const_mul,
      ← integral_add (Q.D_coeff b none).integrable_sq (hs.const_mul 2)]
  simp only [splitCoeff, pairCoeff_sq]
  exact smoothEnergy M b

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
  {P I K : Type*} [Fintype P] [Fintype I] [Fintype K]
  {inc : S → H}

theorem smooth_approximation_vanishing (Q : FrameIntegrability M)
    (L : Localizations n P I (Option (PairIndex n)) K S H _ inc Q.split)
    (a : H) (h : L.WeakZero a) :
    ∃ b : ℕ → S, Tendsto (fun j => inc (b j)) atTop (𝓝 a) ∧
      Tendsto (fun j => Q.full (b j)) atTop (𝓝 0) := by
  obtain ⟨p, hp, ht⟩ := mem_closure_iff_seq_limit.mp (L.graph_closure a h)
  choose b hb using hp
  have hb' : p = fun j => (inc (b j), Q.split (b j)) := (funext hb).symm
  rw [hb'] at ht
  refine ⟨b, (continuous_fst.tendsto _).comp ht, ?_⟩
  have hd : Tendsto (fun j => Q.split (b j)) atTop (𝓝 0) := (continuous_snd.tendsto _).comp ht
  have hc : Continuous (weightedSquareSum (n := n) (μ := M.μ)) := by
    unfold weightedSquareSum
    fun_prop
  have he : Tendsto (fun j => ∑ i, ‖Q.full (b j) i‖^2) atTop (𝓝 0) := by
    simp_rw [Q.energy]
    have ht' := (hc.tendsto 0).comp hd
    have hz : weightedSquareSum (n := n) (μ := M.μ) 0 = 0 := by simp [weightedSquareSum]
    rw [hz] at ht'
    exact ht'
  refine tendsto_pi_nhds.mpr fun i => ?_
  have hi : Tendsto (fun j => ‖Q.full (b j) i‖^2) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds he
      (fun _ => sq_nonneg _)
      (fun j => Finset.single_le_sum (f := fun k => ‖Q.full (b j) k‖^2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ i))
  have hi' := (Real.continuous_sqrt.tendsto 0).comp hi
  rw [Real.sqrt_zero] at hi'
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using hi'

/-- Distributional closedness tested against the full adjoint domain.
Each smooth compactly supported two-form gives such a test by integration
by parts. This also permits nonsmooth test forms with L² codifferential. -/
def DistributionallyClosed (inc : S → H) (Q : FrameIntegrability M) (a : H) : Prop :=
  ∀ (δφ : H →L[ℝ] ℝ) (φ : (PairIndex n → Lp ℝ 2 M.μ) →L[ℝ] ℝ),
    (∀ b, δφ (inc b) = φ (Q.full b)) → δφ a = 0

theorem weakExactPrimitiveVanishing (Q : FrameIntegrability M)
    (L : Localizations n P I (Option (PairIndex n)) K S H _ inc Q.split)
    (a : H) (h : L.WeakZero a) :
    DistributionallyClosed inc Q a := by
  obtain ⟨b,hb,hd⟩ := smooth_approximation_vanishing Q L a h
  intro δφ φ ht
  have l := (δφ.continuous.tendsto a).comp hb
  have r := (φ.continuous.tendsto 0).comp hd
  rw [map_zero] at r
  exact tendsto_nhds_unique l (r.congr' (Eventually.of_forall fun j => (ht (b j)).symm))

end Fields

section Cut
variable {n : ℕ} {I R K P : Type*} [Fintype I] [Fintype R] [Fintype K] [Fintype P]
  {H E : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Type*}
  {inc : S → H} {D : S → E}

/-- Raw coefficients in the chart belong to L² on compact subsets.
Both the localization and its principal symbol are written pointwise. -/
structure ChartRepresentative (L : Localizations n P I R K S H E inc D) (a : H) where
  raw : P → I → Coord n → ℝ
  local_L2 : ∀ p i K, IsCompact K → K ⊆ L.dom p →
    MemLp (raw p i) 2 ((chartLebesgue n).restrict K)
  χ : P → Coord n → ℝ
  smooth : ∀ p, ContDiff ℝ ∞ (χ p)
  compact : ∀ p, HasCompactSupport (χ p)
  inside : ∀ p, tsupport (χ p) ⊆ L.dom p
  cut : ∀ p i, L.cut a p i = χ p * raw p i
  symbol : ∀ p r x, L.symbol a p r x =
    ∑ k, (L.B p r k x * fderiv ℝ (χ p) x (L.v p r k)) * raw p (L.pick p r k) x

variable {L : Localizations n P I R K S H E inc D} {a : H}

def ChartRepresentative.TestZero (U : ChartRepresentative L a) : Prop :=
  ∀ p r ψ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ L.dom p →
    (∑ k, weakTerm (U.raw p (L.pick p r k)) (L.B p r k) (L.v p r k) ψ) = 0

theorem cutoff_integrable {u B χ ψ : Coord n → ℝ} (v : Coord n)
    (hu : MemLp u 2 (chartLebesgue n)) (hB : Continuous B)
    (hχ : ContDiff ℝ ∞ χ) (hs : Continuous ψ) (hc : HasCompactSupport ψ) :
    Integrable (fun x => ψ x * ((B x * fderiv ℝ χ x v) * u x)) (chartLebesgue n) := by
  let f := fun x => B x * fderiv ℝ χ x v
  have hf : Continuous f := hB.mul ((hχ.continuous_fderiv (by simp)).clm_apply continuous_const)
  have hi : MemLp (ψ * f) 2 (chartLebesgue n) :=
    (hs.mul hf).memLp_of_hasCompactSupport hc.mul_right
  simpa only [Pi.mul_def, mul_assoc, f] using hi.integrable_mul hu

theorem weakTerm_cutoff {u B χ ψ : Coord n → ℝ} (v : Coord n)
    (hu : MemLp u 2 (chartLebesgue n)) (hB : BoundedCoefficient B)
    (hχ : ContDiff ℝ ∞ χ) (hs : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) :
    weakTerm (χ * u) B v ψ =
      weakTerm u B v (χ * ψ) +
        ∫ x, ψ x * ((B x * fderiv ℝ χ x v) * u x) ∂chartLebesgue n := by
  have h := cutoff_integrable v hu hB.diff.continuous hχ hs.continuous hc
  have hi := test_derivative_L2 v hB ((hχ.mul hs).of_le (by simp)) hc.mul_left
  have hi' : Integrable (fun x => -(fderiv ℝ (B * (χ * ψ)) x v) * u x)
      (chartLebesgue n) := hi.integrable_mul hu
  unfold weakTerm
  rw [← integral_add hi' h]
  apply integral_congr_ae
  filter_upwards with x
  have he : B * (χ * ψ) = χ * (B * ψ) := mul_left_comm _ _ _
  have hd₁ : Differentiable ℝ (B * ψ) := hB.diff.mul (hs.differentiable (by simp))
  have hd := (hχ.differentiable (by simp) x).hasFDerivAt.mul (hd₁ x).hasFDerivAt
  rw [he, hd.fderiv]
  simp only [Pi.mul_apply, add_apply, smul_apply, smul_eq_mul]
  ring

theorem weakTerm_localize {B F χ ψ u : Coord n → ℝ} (v : Coord n)
    (he : ∀ x ∈ tsupport χ, F x = B x) :
    weakTerm ((tsupport χ).indicator u) F v (χ * ψ) = weakTerm u B v (χ * ψ) := by
  have hg : F * (χ * ψ) = B * (χ * ψ) := by
    funext x
    by_cases hx : x ∈ tsupport χ
    · simp only [Pi.mul_apply, he x hx]
    · simp [image_eq_zero_of_notMem_tsupport hx]
  unfold weakTerm
  rw [hg]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ tsupport χ
  · rw [Set.indicator_of_mem hx]
  · have hnot : x ∉ tsupport (fderiv ℝ (B * (χ * ψ))) :=
      fun h => hx (tsupport_mul_subset_left (tsupport_mul_subset_right
        (tsupport_fderiv_subset ℝ h)))
    simp [image_eq_zero_of_notMem_tsupport hnot]

/-- Derive compact coefficient extensions and the localization equation
by testing the original distribution with χψ. The raw coefficient is
restricted to tsupport χ only after the product rule has been justified. -/
theorem ChartRepresentative.localized (U : ChartRepresentative L a) (h : U.TestZero) :
    L.WeakZero a := by
  choose O η hη using fun p =>
    local_cutoff (L.open_dom p) (U.compact p).isCompact (U.inside p)
  let F := fun p r k => η p * L.B p r k
  have hf (p : P) (r : R) (k : K) :
      BoundedCoefficient (F p r k) ∧ HasCompactSupport (F p r k) :=
    local_extension (L.open_dom p) (hη p).2.2.2.2.2 (hη p).2.2.2.1
      (hη p).2.2.2.2.1 (L.regular_B p r k)
  have he (p : P) (r : R) (k : K) (x : Coord n) (hx : x ∈ O p) : F p r k x = L.B p r k x :=
    by simp only [F, Pi.mul_apply, (hη p).2.2.1 x hx, one_mul]
  refine ⟨O,F,fun p => (hη p).1,?_,he,hf,?_⟩
  · intro p i
    rw [U.cut]
    exact tsupport_mul_subset_left.trans (hη p).2.1
  intro p r ψ hs hc
  let raw := fun i => (tsupport (U.χ p)).indicator (U.raw p i)
  have hraw (i : I) : MemLp (raw i) 2 (chartLebesgue n) :=
    (memLp_indicator_iff_restrict (isClosed_tsupport _).measurableSet.nullMeasurableSet).mpr
      (U.local_L2 p i _ (U.compact p).isCompact (U.inside p))
  have hcut (i : I) : L.cut a p i = U.χ p * raw i := by
    rw [U.cut]
    funext x
    by_cases hx : x ∈ tsupport (U.χ p)
    · simp only [raw, Pi.mul_apply, Set.indicator_of_mem hx]
    · simp [image_eq_zero_of_notMem_tsupport hx]
  let f := fun k x => ψ x * ((F p r k x * fderiv ℝ (U.χ p) x (L.v p r k)) *
    raw (L.pick p r k) x)
  have hfi (k : K) : Integrable (f k) (chartLebesgue n) :=
    cutoff_integrable _ (hraw _) (hf p r k).1.diff.continuous (U.smooth p) hs.continuous hc
  have hw (k : K) : weakTerm (L.cut a p (L.pick p r k)) (F p r k) (L.v p r k) ψ =
      weakTerm (U.raw p (L.pick p r k)) (L.B p r k) (L.v p r k) (U.χ p * ψ) +
        ∫ x, f k x ∂chartLebesgue n := by
    rw [hcut, weakTerm_cutoff _ (hraw _) (hf p r k).1 (U.smooth p) hs hc]
    exact congrArg (· + ∫ x, f k x ∂chartLebesgue n)
      (weakTerm_localize _ (fun x hx => he p r k x ((hη p).2.1 hx)))
  have hz := h p r (U.χ p * ψ) ((U.smooth p).mul hs) hc.mul_left
    (tsupport_mul_subset_left.trans (U.inside p))
  simp only [hw, Finset.sum_add_distrib, hz, zero_add]
  rw [← integral_finsetSum (f := f) Finset.univ (fun k _ => hfi k)]
  apply integral_congr_ae
  filter_upwards with x
  rw [U.symbol, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hx : x ∈ tsupport (U.χ p)
  · simp only [f, raw, Set.indicator_of_mem hx, he p r k x ((hη p).2.1 hx)]
  · have hn : x ∉ tsupport (fderiv ℝ (U.χ p)) := fun h => hx (tsupport_fderiv_subset ℝ h)
    simp [f, image_eq_zero_of_notMem_tsupport hn]

end Cut

/-- Weak exact primitive vanishing in the finite-atlas realization.
The rows of D in this statement are the trace and the components of
the anti-invariant part of the exterior derivative. The only condition
on the L² input beyond its coordinate representation is distributional
annihilation of these rows on smooth compactly supported chart tests.
The conclusion tests da on the entire L² adjoint domain. -/
theorem weakExactPrimitiveVanishingOnCharts
    {n : ℕ} {Y : Type*} [MeasurableSpace Y] {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {A : Type*} [Ring A] [Algebra ℝ A] {S : Type*}
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {P I K : Type*} [Fintype P] [Fintype I] [Fintype K] {inc : S → H}
    {M : SmoothCalculus n V Y A S} (Q : FrameIntegrability M)
    (L : Localizations n P I (Option (PairIndex n)) K S H _ inc Q.split)
    (a : H) (U : ChartRepresentative L a) (h : U.TestZero) :
    (∃ b : ℕ → S, Tendsto (fun j => inc (b j)) atTop (𝓝 a) ∧
        Tendsto (fun j => Q.full (b j)) atTop (𝓝 0)) ∧
      DistributionallyClosed inc Q a := by
  have hw := U.localized h
  exact ⟨smooth_approximation_vanishing Q L a hw, weakExactPrimitiveVanishing Q L a hw⟩

end ComplexFiberBundle.Geometry.KahlerFibrations.WeakPrimitive

end
