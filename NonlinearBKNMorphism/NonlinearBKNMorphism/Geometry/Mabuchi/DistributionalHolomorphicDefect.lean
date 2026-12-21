import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import NonlinearBKNMorphism.Geometry.Mabuchi.WeakPotentialApproximation
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.Analysis.SpecificLimits.Normed

noncomputable section
open Filter MeasureTheory
open scoped ContDiff Manifold Topology InnerProductSpace Matrix ENNReal
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.KahlerFibrations.ComponentPrimitives
namespace ComplexFiberBundle.Geometry.Mabuchi.HolomorphicVariation

set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2400000

/- For the weak Poisson projection the L² fields are *abstract*
   completions. We realize their contractions as actual local L²
   functions by comparing norms and choosing a fast subsequence. -/

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y] {A : Forms n Y}

private lemma pairing_bound {D : Set (Coord n)} {M : Coord n → Bilinear n}
    (hA : LocalKahler D M) {z : Coord n} (hz : z ∈ D) (v a : Coord n) :
    (M z v a)^2 ≤ M z a (Complex.I • a) * M z v (Complex.I • v) := by
  obtain ⟨halt,hJ,hpos,_⟩ := hA.2.2 z hz
  let w := -(Complex.I • a)
  have hj : Complex.I • w = a := by
    unfold w
    rw [smul_neg,smul_smul,Complex.I_mul_I,neg_one_smul,neg_neg]
  have he : M z w (Complex.I • w) = M z a (Complex.I • a) := by
    rw [hj]
    have h := halt (a + Complex.I • a)
    rw [map_add (M z),add_apply,map_add,map_add,halt,halt,zero_add,add_zero] at h
    unfold w
    rw [map_neg,ContinuousLinearMap.neg_apply]
    exact (eq_neg_of_add_eq_zero_left h).symm
  let L := rotateCovector n (M z v)
  have hv : kahlerGradientIn (M z) L = v := by
    apply sub_eq_zero.mp
    by_contra hn
    let u := kahlerGradientIn (M z) L - v
    have hp := hpos u hn
    change 0 < M z (kahlerGradientIn (M z) L - v) (Complex.I • u) at hp
    rw [map_sub,ContinuousLinearMap.sub_apply,
      (kahlerGradientIn_spec hpos L).2 u] at hp
    exact (lt_irrefl (0 : ℝ)) ((sub_self _ : L u - M z v (Complex.I • u) = 0) ▸ hp)
  have h := kahlerDifferential_sq_le hA hz L w
  rw [he,hv] at h
  have hl : L w = M z v a := congrArg (M z v) hj
  rwa [hl] at h

private lemma coefficientBounds {D B : Set (Coord n)} {A : Coord n → Bilinear n}
    (hA : LocalKahler D A) (hB : IsCompact B) (hne : B.Nonempty)
    (hs : B ⊆ D) (a : Coord n) :
    ∃ L H R : ℝ, 0 < L ∧ 0 ≤ H ∧ 0 < R ∧
      (∀ z ∈ B, L ≤ symplecticDensity (A z) ∧ symplecticDensity (A z) ≤ H) ∧
      (∀ z ∈ B, A z a (Complex.I • a) ≤ R) := by
  have hd : Continuous (fun M : Bilinear n => (formMatrix M).det) := by
    have he (i j : Fin n × Bool) :
        Continuous (fun M : Bilinear n => formMatrix M i j) := by
      have h₀ : Continuous (fun M : Bilinear n => M) := continuous_id
      have h₁ : Continuous (fun M : Bilinear n => M (realFrame n j)) :=
        h₀.clm_apply continuous_const
      exact h₁.clm_apply continuous_const
    simp only [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
    apply continuous_finsetSum
    intro σ _
    apply Continuous.mul continuous_const
    apply continuous_finsetProd
    intro i _
    exact he _ _
  have hρ : ContinuousOn (fun z => symplecticDensity (A z)) B :=
    hd.abs.sqrt.comp_continuousOn (hA.1.continuousOn.mono hs)
  obtain ⟨z₀,hz₀,hmin⟩ := hB.exists_isMinOn hne hρ
  obtain ⟨H,hH⟩ := hB.bddAbove_image hρ
  have hL : 0 < symplecticDensity (A z₀) :=
    (kahlerGradientIn_spec ((hA.2.2 z₀ (hs hz₀)).2.2.1)
      (0 : Coord n →L[ℝ] ℝ)).1
  have hc : ContinuousOn (fun z => A z a (Complex.I • a)) B :=
    ((hA.1.continuousOn.mono hs).clm_apply continuousOn_const).clm_apply continuousOn_const
  obtain ⟨R,hR⟩ := hB.bddAbove_image hc
  refine ⟨symplecticDensity (A z₀), max H 0, max R 1, hL,
    le_max_right _ _, lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_, ?_⟩
  · intro z hz
    exact ⟨hmin hz, (hH ⟨z,hz,rfl⟩).trans (le_max_left _ _)⟩
  · intro z hz
    exact (hR ⟨z,hz,rfl⟩).trans (le_max_left _ _)

def coefficient (A : Forms n Y) (c : Patch n Y) (a : Coord n)
    (W : poissonFields n Y) (z : Coord n) : ℝ := A c z (W.val c z) a

lemma coefficient_memLp (hA : Kahler A) (c : Patch n Y) (a : Coord n)
    {B : Set (Coord n)} (hB : IsCompact B) (hs : B ⊆ c.dom)
    (W : poissonFields n Y) :
    MemLp (coefficient A c a W) 2 ((chartLebesgue n).restrict B) := by
  have hc : ContinuousOn (coefficient A c a W) B :=
    (((hA.1 c).1.continuousOn.clm_apply (W.property.2.1 c)).clm_apply continuousOn_const).mono hs
  exact (memLp_two_iff_integrable_sq (hc.aestronglyMeasurable hB.measurableSet)).mpr
    ((hc.pow 2).integrableOn_compact hB)

variable [BorelSpace Y] [IsManifold 𝓘(ℂ, Coord n) ∞ Y] [CompactSpace Y] [T2Space Y]

lemma coefficient_bound (hA : Kahler A) (c : Patch n Y) (a : Coord n)
    {B : Set (Coord n)} (hB : IsCompact B) (hs : B ⊆ c.dom) :
    ∃ C : ℝ, 0 < C ∧ ∀ W : poissonFields n Y,
      (∫ z in B, (coefficient A c a W z)^2 ∂chartLebesgue n) ≤ C * ‖poissonL2In hA W‖^2 := by
  rcases B.eq_empty_or_nonempty with he | hne
  · subst B
    exact ⟨1,one_pos,fun W => by simp [sq_nonneg]⟩
  obtain ⟨L,H,R,hL,hH,hR,hρ,hr⟩ := coefficientBounds (hA.1 c) hB hne hs a
  refine ⟨R / L, div_pos hR hL,?_⟩
  intro W
  let g := poissonMetric A W.val W.val
  have hg : Continuous g := continuous_poissonMetric hA W.property.1 W.property.1
    W.property.2.1 W.property.2.1
  have hn : ∀ y, 0 ≤ g y := poissonMetric_self_nonneg hA W.property.1
  have hcomp := (compactPatchIntegralComparison hA c hB hs hL hH hρ hg hn).1
  have htotal : (∫ y in c.param '' B, g y ∂kahlerVolume A) ≤ ‖poissonL2In hA W‖^2 := by
    rw [← real_inner_self_eq_norm_sq, poissonL2In_inner]
    exact integral_mono_measure Measure.restrict_le_self (ae_of_all _ hn) (poissonIntegrable hA hg)
  have h1 : (∫ z in B, g (c.param z) ∂chartLebesgue n) ≤ ‖poissonL2In hA W‖^2 / L :=
    (le_div_iff₀' hL).mpr (hcomp.trans htotal)
  have h2 : (∫ z in B, (coefficient A c a W z)^2 ∂chartLebesgue n) ≤
      ∫ z in B, R * g (c.param z) ∂chartLebesgue n := by
    have hc : ContinuousOn c.param B := fun z hz =>
      (c.hol z (hs hz)).continuousAt.continuousWithinAt
    have hi := ((hg.comp_continuousOn hc).integrableOn_compact
      (μ := chartLebesgue n) hB).const_mul R
    apply integral_mono_ae (coefficient_memLp hA c a hB hs W).integrable_sq hi
    filter_upwards [ae_restrict_mem hB.measurableSet] with z hz
    have h := pairing_bound (hA.1 c) (hs hz) (W.val c z) a
    have he : g (c.param z) = A c z (W.val c z) (Complex.I • W.val c z) :=
      poissonMetric_in_patch hA W.property.1 W.property.1 c z (hs hz)
    rw [← he] at h
    exact h.trans (mul_le_mul_of_nonneg_right (hr z hz) (hn _))
  rw [integral_const_mul] at h2
  apply h2.trans
  exact (mul_le_mul_of_nonneg_left h1 hR.le).trans_eq (by ring)


private lemma eLpNorm_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : X → ℝ} (hf : MemLp f 2 μ) {r : ℝ} (hr : 0 < r)
    (h : (∫ x, (f x)^2 ∂μ) < r^2) :
    eLpNorm f 2 μ < ENNReal.ofReal r := by
  let v := hf.toLp f
  have hv : ‖v‖ ^ 2 = ∫ x, (f x)^2 ∂μ := by
    rw [← real_inner_self_eq_norm_sq,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp] with x hx
    change ⟪hf.toLp f x,hf.toLp f x⟫_ℝ = _
    rw [hx,real_inner_self_eq_norm_sq,Real.norm_eq_abs,sq_abs]
  have hlt : ‖v‖ < r := by
    by_contra! hn
    exact (hv.trans_lt h).not_ge (pow_le_pow_left₀ hr.le hn 2)
  have he : ENNReal.ofReal ‖v‖ = eLpNorm f 2 μ := by
    rw [Lp.norm_toLp,ENNReal.ofReal_toReal hf.eLpNorm_ne_top]
  rw [← he]
  by_contra! hle
  have hcontra := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
  rw [ENNReal.toReal_ofReal hr.le, ENNReal.toReal_ofReal (norm_nonneg _)] at hcontra
  exact hlt.not_ge hcontra

/-- A single fast subsequence works simultaneously for all charts and
    vectors. The comparison constants can depend on the chart and set. -/
lemma fast_sequence {Z : Type*} [MetricSpace Z] {f : ℕ → Z} (h : CauchySeq f) :
    ∃ σ : ℕ → ℕ, Tendsto σ atTop atTop ∧
      ∀ k i j : ℕ, k ≤ i → k ≤ j → dist (f (σ i)) (f (σ j)) < (1/2 : ℝ)^k := by
  choose N hN using fun k : ℕ => Metric.cauchySeq_iff.mp h ((1/2 : ℝ)^k)
    (pow_pos (half_pos zero_lt_one) _)
  let σ := fun i => max i (Finset.range (i+1) |>.sup N)
  refine ⟨σ,tendsto_atTop_mono (fun i => le_max_left i _) tendsto_id,?_⟩
  have he (k i : ℕ) (hki : k ≤ i) : N k ≤ σ i :=
    (Finset.le_sup (f := N) (Finset.mem_range.mpr (Nat.lt_succ_of_le hki))).trans
      (le_max_right _ _)
  intro k i j hi hj
  exact hN k _ (he k i hi) _ (he k j hj)

lemma local_limit (hA : Kahler A) (W : ℕ → poissonFields n Y)
    (hW : ∀ k i j : ℕ, k ≤ i → k ≤ j →
      dist (poissonL2In hA (W i)) (poissonL2In hA (W j)) < (1/2 : ℝ)^k)
    (c : Patch n Y) (a : Coord n) {B : Set (Coord n)} (hB : IsCompact B) (hs : B ⊆ c.dom) :
    let μ := (chartLebesgue n).restrict B
    let f := fun i => coefficient A c a (W i)
    let g := fun z => limUnder atTop (fun i => f i z)
    MemLp g 2 μ ∧ Tendsto (fun i => eLpNorm (f i - g) 2 μ) atTop (𝓝 0) ∧
      ∀ᵐ z ∂μ, Tendsto (fun i => f i z) atTop (𝓝 (g z)) := by
  intro μ f g
  obtain ⟨C,hC,hbound⟩ := coefficient_bound hA c a hB hs
  let R := fun k : ℕ => Real.sqrt C * (1/2 : ℝ)^k
  have hsum : Summable R :=
    (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num)).mul_left _
  have hr (k) : 0 < R k := mul_pos (Real.sqrt_pos.mpr hC) (pow_pos (half_pos zero_lt_one) _)
  have hsum' : ∑' k, ENNReal.ofReal (R k) ≠ ⊤ := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => (hr k).le) hsum]
    exact ENNReal.ofReal_ne_top
  have hf (i) : MemLp (f i) 2 μ := coefficient_memLp hA c a hB hs (W i)
  have hmeas (i) := (hf i).aestronglyMeasurable
  have hc (k i j : ℕ) (hi : k ≤ i) (hj : k ≤ j) :
      eLpNorm (f i - f j) 2 μ < ENNReal.ofReal (R k) := by
    apply eLpNorm_le ((hf i).sub (hf j)) (hr k)
    have he : f i - f j = coefficient A c a (W i - W j) := by
      funext z
      exact (DFunLike.congr_fun (map_sub (A c z) ((W i).val c z) ((W j).val c z)) a).symm
    rw [he]
    apply (hbound (W i - W j)).trans_lt
    unfold R
    rw [map_sub,← dist_eq_norm,mul_pow,Real.sq_sqrt hC.le]
    exact mul_lt_mul_of_pos_left (pow_lt_pow_left₀ (hW k i j hi hj) dist_nonneg (by norm_num)) hC
  have hlim : ∀ᵐ z ∂μ, Tendsto (fun i => f i z) atTop (𝓝 (g z)) := by
    filter_upwards [Lp.ae_tendsto_of_cauchy_eLpNorm hmeas (by norm_num) hsum' hc] with z hz
    obtain ⟨l,ht⟩ := hz
    have he : g z = l := ht.limUnder_eq
    rw [he]
    exact ht
  have ht := Lp.cauchy_tendsto_of_tendsto hmeas g hsum' hc hlim
  exact ⟨Lp.memLp_of_cauchy_tendsto (by norm_num) hf g ht, ht, hlim⟩

def limitingCovector (A : Forms n Y) (W : ℕ → poissonFields n Y)
    (c : Patch n Y) (z : Coord n) : Coord n →L[ℝ] ℝ :=
  ((realFrame n).constr ℝ (fun i => limUnder atTop
    (fun j => coefficient A c (realFrame n i) (W j) z))).toContinuousLinearMap

private lemma expandCovector (ℓ : Coord n →L[ℝ] ℝ) (v : Coord n) :
    ℓ v = ∑ i, (realFrame n).repr v i * ℓ (realFrame n i) := by
  let b := realFrame n
  calc
    ℓ v = ℓ (∑ i, b.repr v i • b i) := congrArg ℓ (b.sum_repr v).symm
    _ = _ := by simp only [map_sum,map_smul,smul_eq_mul,b]

lemma local_covector (hA : Kahler A) (W : ℕ → poissonFields n Y)
    (hW : ∀ k i j : ℕ, k ≤ i → k ≤ j →
      dist (poissonL2In hA (W i)) (poissonL2In hA (W j)) < (1/2 : ℝ)^k)
    (c : Patch n Y) {B : Set (Coord n)} (hB : IsCompact B) (hs : B ⊆ c.dom) :
    let μ := (chartLebesgue n).restrict B
    let β := limitingCovector A W c
    (∀ᵐ z ∂μ, ∀ a : Coord n, Tendsto (fun i => coefficient A c a (W i) z)
        atTop (𝓝 (β z a))) ∧
    ∀ a : Coord n, MemLp (fun z => β z a) 2 μ ∧
      Tendsto (fun i => eLpNorm (coefficient A c a (W i) - (fun z => β z a)) 2 μ) atTop (𝓝 0) := by
  intro μ β
  have h0 (i : Fin n × Bool) :
      ∀ᵐ z ∂μ, Tendsto (fun j => coefficient A c (realFrame n i) (W j) z)
        atTop (𝓝 (β z (realFrame n i))) := by
    filter_upwards [(local_limit hA W hW c (realFrame n i) hB hs).2.2] with z hz
    have he : β z (realFrame n i) =
        limUnder atTop (fun j => coefficient A c (realFrame n i) (W j) z) := by
      unfold β limitingCovector
      simp
    rw [he]
    exact hz
  have hlim : ∀ᵐ z ∂μ, ∀ a : Coord n, Tendsto (fun i => coefficient A c a (W i) z)
        atTop (𝓝 (β z a)) := by
    filter_upwards [ae_all_iff.mpr h0] with z hz
    intro a
    rw [expandCovector (β z) a]
    have h := tendsto_finsetSum Finset.univ (fun i _ =>
      (tendsto_const_nhds (x := (realFrame n).repr a i)).mul (hz i))
    apply h.congr'
    exact Eventually.of_forall fun j => (expandCovector (A c z ((W j).val c z)) a).symm
  refine ⟨hlim,?_⟩
  intro a
  obtain ⟨hmem,ht,_⟩ := local_limit hA W hW c a hB hs
  let g := fun z => limUnder atTop (fun j => coefficient A c a (W j) z)
  have he : g =ᵐ[μ] (fun z => β z a) := hlim.mono fun z hz => (hz a).limUnder_eq
  refine ⟨hmem.ae_eq he,?_⟩
  apply ht.congr'
  refine Eventually.of_forall fun i => eLpNorm_congr_ae ?_
  exact he.mono fun z hz => congrArg (fun r => coefficient A c a (W i) z - r) hz

/-- Recover a single L²_loc covector on every chart from convergence in
    the abstract Hilbert completion. One subsequence suffices globally.
    Outside a null set, coefficients converge for all vectors at once. -/
theorem realizeCovector (hA : Kahler A) (W : ℕ → poissonFields n Y)
    (hW : CauchySeq (fun i => poissonL2In hA (W i))) :
    ∃ σ : ℕ → ℕ, Tendsto σ atTop atTop ∧
    ∃ β : Patch n Y → Coord n → Coord n →L[ℝ] ℝ,
      ∀ (c : Patch n Y) B, IsCompact B → B ⊆ c.dom →
        let μ := (chartLebesgue n).restrict B
        (∀ᵐ z ∂μ, ∀ a : Coord n, Tendsto (fun i => coefficient A c a (W (σ i)) z)
          atTop (𝓝 (β c z a))) ∧
        ∀ a : Coord n, MemLp (fun z => β c z a) 2 μ ∧
          Tendsto (fun i => eLpNorm (coefficient A c a (W (σ i)) - (fun z => β c z a)) 2 μ)
            atTop (𝓝 0) := by
  obtain ⟨σ,ht,hσ⟩ := fast_sequence hW
  refine ⟨σ,ht,limitingCovector A (W ∘ σ),?_⟩
  intro c B hB hs
  exact local_covector hA (W ∘ σ) hσ c hB hs

section Pairing

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

private lemma innerRealL2 {f g : X → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ⟪hf.toLp f,hg.toLp g⟫_ℝ = ∫ z, f z * g z ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp,hg.coeFn_toLp] with z hz hw
  change ⟪hf.toLp f z,hg.toLp g z⟫_ℝ = _
  rw [hz,hw,Real.inner_apply,mul_comm]

lemma pair_limit {f : ℕ → X → ℝ} {g h : X → ℝ}
    (hf : ∀ i, MemLp (f i) 2 μ) (hg : MemLp g 2 μ) (hh : MemLp h 2 μ)
    (ht : Tendsto (fun i => eLpNorm (f i - g) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun i => ∫ z, h z * f i z ∂μ) atTop (𝓝 (∫ z, h z * g z ∂μ)) := by
  let s := fun i => (hf i).toLp (f i)
  let v := hg.toLp g
  have hl : Tendsto s atTop (𝓝 v) := by
    rw [tendsto_iff_dist_tendsto_zero]
    have he (i) : dist (s i) v = ENNReal.toReal (eLpNorm (f i - g) 2 μ) := by
      unfold s v
      rw [dist_eq_norm,← MemLp.toLp_sub, Lp.norm_toLp]
    simp only [he]
    simpa only [ENNReal.toReal_zero] using!
      (ENNReal.continuousAt_toReal (by simp : (0 : ℝ≥0∞) ≠ ⊤)).tendsto.comp ht
  have hpair : Tendsto (fun i => ⟪hh.toLp h,s i⟫_ℝ) atTop (𝓝 ⟪hh.toLp h,v⟫_ℝ) :=
    tendsto_const_nhds.inner hl
  simp only [s,v,innerRealL2] at hpair
  exact hpair

end Pairing

/-- The derivative of a local L² coefficient, evaluated on a compactly
    supported scalar test. -/
def weakD (u : Coord n → ℝ) (a : Coord n) (ψ : Coord n → ℝ) : ℝ :=
  ∫ z, (-(fderiv ℝ ψ z a)) * u z ∂chartLebesgue n

def weakExterior (β : Coord n → Coord n →L[ℝ] ℝ) (a b : Coord n) (ψ : Coord n → ℝ) : ℝ :=
  weakD (fun z => β z b) a ψ - weakD (fun z => β z a) b ψ

private lemma zeroDerivative {ψ : Coord n → ℝ} {z : Coord n} (hz : z ∉ tsupport ψ)
    (a : Coord n) : fderiv ℝ ψ z a = 0 := by
  have he : ψ =ᶠ[𝓝 z] (fun _ => (0 : ℝ)) := by
    filter_upwards [(isClosed_tsupport ψ).isOpen_compl.mem_nhds hz] with w hw
    exact image_eq_zero_of_notMem_tsupport hw
  rw [he.fderiv_eq]
  simp

lemma weakD_limit {ψ : Coord n → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hk : HasCompactSupport ψ) (a : Coord n)
    {f : ℕ → Coord n → ℝ} {g : Coord n → ℝ}
    (hf : ∀ i, MemLp (f i) 2 ((chartLebesgue n).restrict (tsupport ψ)))
    (hg : MemLp g 2 ((chartLebesgue n).restrict (tsupport ψ)))
    (ht : Tendsto (fun i => eLpNorm (f i - g) 2 ((chartLebesgue n).restrict (tsupport ψ)))
      atTop (𝓝 0)) :
    Tendsto (fun i => weakD (f i) a ψ) atTop (𝓝 (weakD g a ψ)) := by
  let h := fun z => -(fderiv ℝ ψ z a)
  have hc : Continuous h := ((hψ.continuous_fderiv (by simp)).clm_apply continuous_const).neg
  have hh : MemLp h 2 ((chartLebesgue n).restrict (tsupport ψ)) :=
    (memLp_two_iff_integrable_sq hc.aestronglyMeasurable).mpr
      ((hc.pow 2).continuousOn.integrableOn_compact hk)
  have he (u : Coord n → ℝ) : weakD u a ψ = ∫ z in tsupport ψ, h z * u z ∂chartLebesgue n := by
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    simp [h,zeroDerivative hx]
  simp only [he]
  exact pair_limit hf hg hh ht

lemma weakExterior_limit {ψ : Coord n → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hk : HasCompactSupport ψ) (a b : Coord n)
    {f : ℕ → Coord n → Coord n →L[ℝ] ℝ} {g : Coord n → Coord n →L[ℝ] ℝ}
    (hf : ∀ i v, MemLp (fun z => f i z v) 2 ((chartLebesgue n).restrict (tsupport ψ)))
    (hg : ∀ v, MemLp (fun z => g z v) 2 ((chartLebesgue n).restrict (tsupport ψ)) ∧
      Tendsto (fun i => eLpNorm ((fun z => f i z v) - (fun z => g z v)) 2
        ((chartLebesgue n).restrict (tsupport ψ))) atTop (𝓝 0)) :
    Tendsto (fun i => weakExterior (f i) a b ψ) atTop (𝓝 (weakExterior g a b ψ)) :=
  (weakD_limit hψ hk a (fun i => hf i b) (hg b).1 (hg b).2).sub
    (weakD_limit hψ hk b (fun i => hf i a) (hg a).1 (hg a).2)

private lemma ibp {ψ f : Coord n → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hk : HasCompactSupport ψ)
    (hf : ∀ z ∈ tsupport ψ, ContDiffAt ℝ ∞ f z) (a : Coord n) :
    Integrable (fun z => ψ z * fderiv ℝ f z a) (chartLebesgue n) ∧
    weakD f a ψ = ∫ z, ψ z * fderiv ℝ f z a ∂chartLebesgue n := by
  have hc : ContinuousOn f (tsupport ψ) :=
    fun z hz => (hf z hz).continuousAt.continuousWithinAt
  have hd : ContinuousOn (fun z => fderiv ℝ f z a) (tsupport ψ) :=
    fun z hz => (((hf z hz).continuousAt_fderiv (by simp)).clm_apply
      continuousAt_const).continuousWithinAt
  have hi : Integrable (fun z => ψ z * fderiv ℝ f z a) (chartLebesgue n) :=
    ((hψ.continuous.continuousOn.mul hd).integrableOn_compact hk).integrable_of_forall_notMem_eq_zero
      (fun z hz => by simp [image_eq_zero_of_notMem_tsupport hz])
  have hi' : Integrable (fun z => fderiv ℝ ψ z a * f z) (chartLebesgue n) := by
    have hdp : Continuous (fun z => fderiv ℝ ψ z a) :=
      (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
    exact ((hdp.continuousOn.mul hc).integrableOn_compact hk).integrable_of_forall_notMem_eq_zero
      (fun z hz => by simp [zeroDerivative hz])
  have h0 : Integrable (fun z => ψ z * f z) (chartLebesgue n) :=
    ((hψ.continuous.continuousOn.mul hc).integrableOn_compact hk).integrable_of_forall_notMem_eq_zero
      (fun z hz => by simp [image_eq_zero_of_notMem_tsupport hz])
  refine ⟨hi,?_⟩
  rw [integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable hi' hi h0
    (fun z _ => hψ.differentiable (by simp) z)
    (fun z hz => (hf z hz).differentiableAt (by simp))]
  simp only [weakD,neg_mul,integral_neg]

lemma weakExterior_smooth {ψ : Coord n → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hk : HasCompactSupport ψ)
    {α : Coord n → Coord n →L[ℝ] ℝ} (hα : ∀ z ∈ tsupport ψ, ContDiffAt ℝ ∞ α z)
    (a b : Coord n) :
    weakExterior α a b ψ = ∫ z, ψ z * exteriorOne α z a b ∂chartLebesgue n := by
  have he (w : Coord n) (z) (hz : z ∈ tsupport ψ) :
      ContDiffAt ℝ ∞ (fun y => α y w) z := (hα z hz).clm_apply contDiffAt_const
  have hd (v w : Coord n) (z) (hz : z ∈ tsupport ψ) :
      fderiv ℝ (fun y => α y w) z v = fderiv ℝ α z v w :=
    DFunLike.congr_fun (((ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp z
      ((hα z hz).differentiableAt (by simp)).hasFDerivAt).fderiv) v
  obtain ⟨ha,he₁⟩ := ibp hψ hk (he b) a
  obtain ⟨hb,he₂⟩ := ibp hψ hk (he a) b
  rw [weakExterior,he₁,he₂,← integral_sub ha hb]
  apply integral_congr_ae
  refine ae_of_all _ fun z => ?_
  change ψ z * fderiv ℝ (fun y => α y b) z a - ψ z * fderiv ℝ (fun y => α y a) z b = _
  by_cases hz : z ∈ tsupport ψ
  · rw [hd a b z hz,hd b a z hz,← mul_sub]
    rfl
  · simp [image_eq_zero_of_notMem_tsupport hz]

def contractField (A : Forms n Y) (W : poissonFields n Y) (c : Patch n Y)
    (z : Coord n) : Coord n →L[ℝ] ℝ := A c z (W.val c z)

lemma smooth_defect (hA : Kahler A) (V : holomorphicFields n Y)
    (u : Scalar n Y) (c : Patch n Y) {z : Coord n} (hz : z ∈ c.dom) :
    ContDiffAt ℝ ∞ (defect A V u c) z := by
  have hdu : ContDiffAt ℝ ∞ (fderiv ℝ (u.val ∘ c.param)) z :=
    (u.property.2 c z hz).fderiv_right (by simp)
  have hv : ContDiffAt ℝ ∞ (fun x => (2 : ℝ) • insertion A V c x) z :=
    (contDiffAt_const (c := (2 : ℝ))).smul (smoothInsertion hA V c z hz)
  exact hv.add ((rotateCovector n).contDiff.contDiffAt.comp z hdu)

lemma weak_defect_formula (hA : Kahler A) (V : holomorphicFields n Y)
    (u : Scalar n Y) (c : Patch n Y) {ψ : Coord n → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hk : HasCompactSupport ψ) (hs : tsupport ψ ⊆ c.dom) (a b : Coord n) :
    weakExterior (contractField A (residual hA V u) c) a b ψ =
      ∫ z, ψ z * (2 * (lieTwo (A c) (V.val c) z a b - ddc u.val c z a b)) ∂chartLebesgue n := by
  have he (v w : Coord n) : weakD (fun z => contractField A (residual hA V u) c z w) v ψ =
      weakD (fun z => defect A V u c z w) v ψ := by
    apply integral_congr_ae
    refine ae_of_all _ fun z => ?_
    by_cases hz : z ∈ tsupport ψ
    · dsimp only
      rw [defect_pair hA V u c z (hs hz)]
      rfl
    · simp [zeroDerivative hz]
  have he' : weakExterior (contractField A (residual hA V u) c) a b ψ =
      weakExterior (defect A V u c) a b ψ := congrArg₂ (· - ·) (he a b) (he b a)
  rw [he',weakExterior_smooth hψ hk (fun z hz => smooth_defect hA V u c (hs hz))]
  apply integral_congr_ae
  refine ae_of_all _ fun z => ?_
  change ψ z * exteriorOne (defect A V u c) z a b = _
  by_cases hz : z ∈ tsupport ψ
  · dsimp only
    rw [defect_exterior hA V u c z (hs hz),lie_formula hA V c z (hs hz)]
    rfl
  · simp [image_eq_zero_of_notMem_tsupport hz]

def Realizes (A : Forms n Y) (W : ℕ → poissonFields n Y)
    (β : Patch n Y → Coord n → Coord n →L[ℝ] ℝ) : Prop :=
  ∀ (c : Patch n Y) B, IsCompact B → B ⊆ c.dom →
    let μ := (chartLebesgue n).restrict B
    (∀ᵐ z ∂μ, ∀ a : Coord n, Tendsto (fun i => coefficient A c a (W i) z)
      atTop (𝓝 (β c z a))) ∧
    ∀ a : Coord n, MemLp (fun z => β c z a) 2 μ ∧
      Tendsto (fun i => eLpNorm (coefficient A c a (W i) - (fun z => β c z a)) 2 μ)
        atTop (𝓝 0)

lemma weakExterior_convergence (hA : Kahler A) {W : ℕ → poissonFields n Y}
    {β : Patch n Y → Coord n → Coord n →L[ℝ] ℝ} (h : Realizes A W β)
    (c : Patch n Y) {ψ : Coord n → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hk : HasCompactSupport ψ) (hs : tsupport ψ ⊆ c.dom) (a b : Coord n) :
    Tendsto (fun i => weakExterior (contractField A (W i) c) a b ψ)
      atTop (𝓝 (weakExterior (β c) a b ψ)) := by
  refine weakExterior_limit hψ hk a b ?_ ?_
  · intro i v
    exact coefficient_memLp hA c v hk hs (W i)
  · exact (h c _ hk hs).2

lemma weak_defect_type (hA : Kahler A) (V : holomorphicFields n Y)
    (u : Scalar n Y) (c : Patch n Y) {ψ : Coord n → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hk : HasCompactSupport ψ) (hs : tsupport ψ ⊆ c.dom) (a b : Coord n) :
    weakExterior (contractField A (residual hA V u) c) (Complex.I • a) (Complex.I • b) ψ =
      weakExterior (contractField A (residual hA V u) c) a b ψ := by
  rw [weak_defect_formula hA V u c hψ hk hs, weak_defect_formula hA V u c hψ hk hs]
  apply integral_congr_ae
  refine ae_of_all _ fun z => ?_
  change ψ z * (2 * (lieTwo (A c) (V.val c) z (Complex.I • a) (Complex.I • b) -
    ddc u.val c z (Complex.I • a) (Complex.I • b))) =
    ψ z * (2 * (lieTwo (A c) (V.val c) z a b - ddc u.val c z a b))
  by_cases hz : z ∈ tsupport ψ
  · have h := defect_type hA V u c z (hs hz) a b
    rw [defect_exterior hA V u c z (hs hz), defect_exterior hA V u c z (hs hz)] at h
    rw [lie_formula hA V c z (hs hz),lie_formula hA V c z (hs hz)]
    exact congrArg (fun t => ψ z * t) h
  · simp [image_eq_zero_of_notMem_tsupport hz]

/-- Recover L²_loc coefficients of the limiting error form directly from
    the smooth Hilbert-space approximants. Their exterior derivatives converge
    distributionally, with type (1,1) preserved in the limit. -/
theorem distributionalDefect (hA : Kahler A) (V : holomorphicFields n Y) :
    ∃ u : ℕ → Scalar n Y, ∃ β : Patch n Y → Coord n → Coord n →L[ℝ] ℝ,
      CauchySeq (fun i => poissonTestGrad hA (u i)) ∧
      Realizes A (fun i => residual hA V (u i)) β ∧
      (∀ φ : Scalar n Y, Tendsto
        (fun i => poissonFieldPair A (residual hA V (u i)) (poissonGrad hA φ))
          atTop (𝓝 0)) ∧
      ∀ (c : Patch n Y) (ψ : Coord n → ℝ), ContDiff ℝ ∞ ψ →
        HasCompactSupport ψ → tsupport ψ ⊆ c.dom → ∀ a b : Coord n,
          weakExterior (β c) (Complex.I • a) (Complex.I • b) ψ = weakExterior (β c) a b ψ ∧
          Tendsto (fun i => ∫ z, ψ z * (2 * (lieTwo (A c) (V.val c) z a b -
            ddc (u i).val c z a b)) ∂chartLebesgue n)
            atTop (𝓝 (weakExterior (β c) a b ψ)) := by
  obtain ⟨u,hc,hr,ht,_⟩ := weakPotentialApproximation hA V
  let W := fun i => residual hA V (u i)
  obtain ⟨σ,hσ,β,hβ⟩ := realizeCovector hA W hr
  have hb : Realizes A (W ∘ σ) β := hβ
  refine ⟨u ∘ σ,β,?_,hb,(fun φ => (ht φ).comp hσ),?_⟩
  · obtain ⟨w,hw⟩ := cauchySeq_tendsto_of_complete hc
    exact (hw.comp hσ).cauchySeq
  intro c ψ hψ hk hs a b
  have h := weakExterior_convergence hA hb c hψ hk hs a b
  constructor
  · apply tendsto_nhds_unique (weakExterior_convergence hA hb c hψ hk hs
      (Complex.I • a) (Complex.I • b))
    apply h.congr'
    exact Eventually.of_forall fun i => (weak_defect_type hA V (u (σ i)) c hψ hk hs a b).symm
  · apply h.congr'
    exact Eventually.of_forall fun i => weak_defect_formula hA V (u (σ i)) c hψ hk hs a b

end ComplexFiberBundle.Geometry.Mabuchi.HolomorphicVariation
end
