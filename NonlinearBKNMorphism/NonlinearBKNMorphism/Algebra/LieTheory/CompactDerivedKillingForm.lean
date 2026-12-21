import NonlinearBKNMorphism.Algebra.LieTheory.ConjugationTangentAlgebra
import NonlinearBKNMorphism.Algebra.LieTheory.OrthogonalCommutator
import NonlinearBKNMorphism.Algebra.LieTheory.ComplexifiedKilling
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Basic

namespace ComplexFiberBundle.Algebra.LieGroups

noncomputable section

open Filter ChartedSpace IsManifold MeasureTheory LieAlgebra
open scoped Manifold ContDiff Topology
open NzLean.Algebra.RealFormDifferentialExtension

/- Li–Sheng, arXiv 2602.13838v3, Associated bundles, Definition 2.34,
source line 1051. This is the Lie-algebra step in the compact central
covering argument. The adjoint action is differentiated in identity
charts. Normalized Haar averaging supplies the invariant positive form
used in the orthogonal decomposition and the negative trace calculation. -/

section Forms

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

private def symmetricBilinear (f : E → E → ℝ)
    (hs : ∀ x y, f x y = f y x)
    (ha : ∀ x y z, f (x + y) z = f x z + f y z)
    (hm : ∀ (r : ℝ) x y, f (r • x) y = r * f x y) :
    E →ₗ[ℝ] E →ₗ[ℝ] ℝ where
  toFun x :=
    { toFun := f x
      map_add' := by
        intro y z
        rw [hs x (y + z), ha, hs y x, hs z x]
      map_smul' := by
        intro r y
        change f x (r • y) = r * f x y
        rw [hs x (r • y), hm, hs y x] }
  map_add' := by
    intro x y
    apply LinearMap.ext
    intro z
    exact ha x y z
  map_smul' := by
    intro r x
    apply LinearMap.ext
    intro y
    exact hm r x y

private lemma initialForm (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] :
    ∃ B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ, (∀ x y, B x y = B y x) ∧
      ∀ x, x ≠ 0 → 0 < B x x := by
  classical
  let b := Module.finBasis ℝ E
  let f : E → E → ℝ := fun x y => ∑ i, b.coord i x * b.coord i y
  have hs (x y : E) : f x y = f y x := by
    apply Finset.sum_congr rfl
    intro i _
    exact mul_comm _ _
  have ha (x y z : E) : f (x + y) z = f x z + f y z := by
    simp only [f, map_add, add_mul, Finset.sum_add_distrib]
  have hm (r : ℝ) (x y : E) : f (r • x) y = r * f x y := by
    simp only [f, map_smul, smul_eq_mul, mul_assoc, Finset.mul_sum]
  refine ⟨symmetricBilinear f hs ha hm, hs, ?_⟩
  intro x hx
  change 0 < f x x
  have hw : ∃ i, b.coord i x ≠ 0 := by
    by_contra h
    apply hx
    apply b.repr.injective
    rw [map_zero]
    apply Finsupp.ext
    intro i
    change b.coord i x = 0
    by_contra hi
    exact h ⟨i, hi⟩
  obtain ⟨i, hi⟩ := hw
  apply Finset.sum_pos'
  · intro j _
    exact mul_self_nonneg _
  · refine ⟨i, Finset.mem_univ i, ?_⟩
    simpa only [pow_two] using sq_pos_of_ne_zero hi

private def continuousForm (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) :
    E →L[ℝ] (E →L[ℝ] ℝ) :=
  let L : E →ₗ[ℝ] (E →L[ℝ] ℝ) :=
    { toFun := fun x => (B x).toContinuousLinearMap
      map_add' := by
        intro x y
        apply ContinuousLinearMap.ext
        intro z
        exact congrArg (fun T : E →ₗ[ℝ] ℝ => T z) (map_add B x y)
      map_smul' := by
        intro r x
        apply ContinuousLinearMap.ext
        intro y
        exact congrArg (fun T : E →ₗ[ℝ] ℝ => T y) (map_smul B r x) }
  L.toContinuousLinearMap

private lemma averagedForm {K : Type*} [Group K] [TopologicalSpace K]
    [IsTopologicalGroup K] [T2Space K] [CompactSpace K]
    (A : K →* (E →L[ℝ] E)) (hA : Continuous A) :
    ∃ B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ, (∀ x y, B x y = B y x) ∧
      (∀ x, x ≠ 0 → 0 < B x x) ∧ ∀ g : K, ∀ x y, B (A g x) (A g y) = B x y := by
  classical
  letI : MeasurableSpace K := borel K
  letI : BorelSpace K := ⟨rfl⟩
  let μ : Measure K := Measure.haar
  letI : IsFiniteMeasure μ := ⟨isCompact_univ.measure_lt_top⟩
  have hvol : 0 < μ.real Set.univ :=
    ENNReal.toReal_pos (isOpen_univ.measure_pos μ Set.univ_nonempty).ne'
      (measure_ne_top μ Set.univ)
  obtain ⟨B, hs, hp⟩ := initialForm E
  let f : E → E → K → ℝ := fun x y g => B (A g⁻¹ x) (A g⁻¹ y)
  have hc (x y : E) : Continuous (f x y) := by
    have he (u : E) : Continuous (fun g : K => A g⁻¹ u) :=
      (hA.comp continuous_inv).clm_apply continuous_const
    exact ((continuousForm B).continuous.comp (he x)).clm_apply (he y)
  have hi (x y : E) : Integrable (f x y) μ := by
    obtain ⟨g, _, hg⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
      (hc x y).norm.continuousOn
    have hbound : Integrable (fun _ : K => ‖f x y g‖) μ := integrable_const _
    exact hbound.mono' (hc x y).aestronglyMeasurable
      (Filter.Eventually.of_forall fun a => hg (Set.mem_univ a))
  let F : E → E → ℝ := fun x y =>
    (μ.real Set.univ)⁻¹ * ∫ g, f x y g ∂μ
  have hsym (x y : E) : F x y = F y x := by
    have he : f x y = f y x := funext fun g => hs _ _
    unfold F
    rw [he]
  have hadd (x y z : E) : F (x + y) z = F x z + F y z := by
    have he : f (x + y) z = fun g => f x z g + f y z g := by
      funext g
      simp only [f, map_add, LinearMap.add_apply]
    unfold F
    rw [he, integral_add (hi x z) (hi y z), mul_add]
  have hsmul (r : ℝ) (x y : E) : F (r • x) y = r * F x y := by
    have he : f (r • x) y = fun g => r * f x y g := by
      funext g
      simp only [f, map_smul, LinearMap.smul_apply, smul_eq_mul]
    unfold F
    rw [he, integral_const_mul, mul_left_comm]
  refine ⟨symmetricBilinear F hsym hadd hsmul, hsym, ?_, ?_⟩
  · intro x hx
    change 0 < F x x
    have hpos (g : K) : 0 < f x x g := by
      apply hp
      intro h
      apply hx
      have he := congrArg (A g) h
      change (A g * A g⁻¹) x = A g 0 at he
      rw [← map_mul, mul_inv_cancel, map_one, map_zero] at he
      exact he
    obtain ⟨g, _, hg⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty
      (hc x x).continuousOn
    have hle : (∫ _ : K, f x x g ∂μ) ≤ ∫ a, f x x a ∂μ :=
      integral_mono (integrable_const _) (hi x x) (fun a => hg (Set.mem_univ a))
    unfold F
    refine mul_pos (inv_pos.mpr hvol) (lt_of_lt_of_le ?_ hle)
    rw [integral_const, smul_eq_mul]
    exact mul_pos hvol (hpos g)
  · intro k x y
    change F (A k x) (A k y) = F x y
    have he : f (A k x) (A k y) = fun g => f x y (k⁻¹ * g) := by
      funext g
      unfold f
      rw [mul_inv_rev, inv_inv, map_mul] <;> rfl
    unfold F
    rw [he]
    congr 1
    apply integral_mul_left_eq_self

private lemma infinitesimalInvariance (M : E → E →L[ℝ] E)
    (D : E →L[ℝ] (E →L[ℝ] E)) (c : E)
    (h0 : M c = 1) (hd : HasFDerivAt M D c)
    (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (h : ∀ t x y, B (M t x) (M t y) = B x y) (x y z : E) :
    B (D x y) z + B y (D x z) = 0 := by
  let b := continuousForm B
  have hv := variationOfEvaluation
    (b.hasFDerivAt.comp c (evaluationDerivative hd y)) (evaluationDerivative hd z) x
  change fderiv ℝ (fun t => B (M t y) (M t z)) c x =
    B (D x y) (M c z) + B (M c y) (D x z) at hv
  have he : (fun t => B (M t y) (M t z)) = (fun _ : E => B y z) :=
    funext fun t => h t y z
  have hc : HasFDerivAt (fun _ : E => B y z) (0 : E →L[ℝ] ℝ) c := by
    apply hasFDerivAt_const
  rw [he, hc.fderiv, h0] at hv
  exact hv.symm

end Forms

private lemma chartHausdorff (E : Type*) [NormedAddCommGroup E]
    (K : Type*) [Group K] [TopologicalSpace K] [ChartedSpace E K]
    [IsTopologicalGroup K] : T2Space K := by
  letI : T1Space K := by
    constructor
    intro x
    apply isOpen_compl_iff.mp
    rw [isOpen_iff_mem_nhds]
    intro y hy
    let e := chartAt E y
    have hs : y ∈ e.source := mem_chart_source E y
    by_cases hx : x ∈ e.source
    · have hn : e y ≠ e x := fun h => hy (e.injOn hs hx h)
      have ht : ({e x} : Set E)ᶜ ∈ 𝓝 (e y) :=
        isClosed_singleton.isOpen_compl.mem_nhds hn
      filter_upwards [(e.continuousAt hs) ht] with z hz
      intro he
      change z = x at he
      exact hz (congrArg e he)
    · filter_upwards [e.open_source.mem_nhds hs] with z hz
      intro he
      change z = x at he
      exact hx (he ▸ hz)
  infer_instance

/-- For a compact real Lie group, the center and the commutator ideal
are complementary Lie ideals. The latter has negative definite Killing
form, and its complexification is semisimple with the indicated compact
real form. No connectedness hypothesis is needed. -/
theorem compactDerivedKillingForm
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (K : Type*) [Group K] [TopologicalSpace K] [ChartedSpace E K]
    [LieGroup 𝓘(ℝ, E) ∞ K] [CompactSpace K] :
    letI := chartLieRing E K
    letI := chartLieAlgebra E K
    let m := commutatorIdeal E
    IsCompl (center ℝ E) m ∧
      (∀ x : m, x ≠ 0 → killingForm ℝ m x x < 0) ∧
      CompactTensorRealForm m := by
  letI : IsTopologicalGroup K := by
    have a : ContMDiff ((𝓘(ℝ, E)).prod (𝓘(ℝ, E))) 𝓘(ℝ, E) ∞
        (fun p : K × K => p.1) := contMDiff_fst
    have b : ContMDiff ((𝓘(ℝ, E)).prod (𝓘(ℝ, E))) 𝓘(ℝ, E) ∞
        (fun p : K × K => p.2) := contMDiff_snd
    have i : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (fun g : K => g) := contMDiff_id
    exact { continuous_mul := (a.mul b).continuous
            continuous_inv := i.inv.continuous }
  letI : T2Space K := chartHausdorff E K
  obtain ⟨B, hsym, hpos, hinv⟩ :=
    averagedForm (chartAdjoint E K) (chartAdjointContinuous E K)
  have hcoord (t x y : E) :
      B (adjointCoord ℝ E K t x) (adjointCoord ℝ E K t y) = B x y :=
    hinv ((chartAt E (1 : K)).symm t) x y
  have hsk := infinitesimalInvariance (adjointCoord ℝ E K) (tangentBracket ℝ E K)
    (unitCoord E K) (chartAdjointIdentity E K) (chartAdjointDerivative E K) B hcoord
  letI := chartLieRing E K
  letI := chartLieAlgebra E K
  have hlie : ∀ x y z : E, B ⁅x, y⁆ z + B y ⁅x, z⁆ = 0 := hsk
  obtain ⟨hsplit, hneg⟩ := orthogonalCommutator B hsym hpos hlie
  exact ⟨hsplit, hneg, compactTensorRealForm_of_negative (commutatorIdeal E) hneg⟩

end

end ComplexFiberBundle.Algebra.LieGroups
