import NonlinearBKNMorphism.Geometry.Mabuchi.NormalizedHolomorphicVariationPotential
import NonlinearBKNMorphism.Geometry.KahlerFibrations.SmoothCovectorDual

noncomputable section
open Filter MeasureTheory Metric Set
open scoped ContDiff Manifold Topology InnerProductSpace
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.KahlerFibrations.ComponentPrimitives
open ComplexFiberBundle.Geometry.KahlerFibrations.WeakPrimitive.Distributional
namespace ComplexFiberBundle.Geometry.Mabuchi.HolomorphicVariation.Exact

open ComplexFiberBundle.Geometry.Mabuchi.LocalPoisson

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y] [MeasurableSpace Y]
variable {A : Forms n Y}

set_option maxHeartbeats 2400000
/-- The vector field dual to a primitive need not preserve the
complex structure. The only type condition is on the exterior derivative. -/
structure Datum (A : Forms n Y) where
  field : poissonFields n Y
  regular : ∀ (c : Patch n Y) z, z ∈ c.dom → ContDiffAt ℝ ∞ (field.val c) z
  type : ∀ (c : Patch n Y) z, z ∈ c.dom → ∀ a b,
    exteriorOne (fun x => A c x (field.val c x)) z (Complex.I • a) (Complex.I • b) =
      exteriorOne (fun x => A c x (field.val c x)) z a b

def insertion (A : Forms n Y) (V : Datum A) (c : Patch n Y)
    (z : Coord n) : Coord n →L[ℝ] ℝ := A c z (V.field.val c z)

lemma smoothInsertion (hA : Kahler A) (V : Datum A) (c : Patch n Y)
    (z : Coord n) (hz : z ∈ c.dom) : ContDiffAt ℝ ∞ (insertion A V c) z :=
  ((hA.1 c).1.contDiffAt (c.openDom.mem_nhds hz)).clm_apply (V.regular c z hz)

variable [BorelSpace Y] [IsManifold 𝓘(ℂ, Coord n) ∞ Y] [CompactSpace Y] [T2Space Y]

def residual (hA : Kahler A) (V : Datum A) (u : Scalar n Y) :
    poissonFields n Y := (2 : ℝ) • V.field - poissonGrad hA u

lemma residual_pair (hA : Kahler A) (V : Datum A) (u : Scalar n Y)
    (c : Patch n Y) (z : Coord n) (hz : z ∈ c.dom) (a : Coord n) :
    A c z ((residual hA V u).val c z) a =
      2 * insertion A V c z a + fderiv ℝ (u.val ∘ c.param) z (Complex.I • a) := by
  have hg := (kahlerGradientIn_spec ((hA.1 c).2.2 z hz).2.2.1
    (fderiv ℝ (u.val ∘ c.param) z)).2 (Complex.I • a)
  rw [smul_smul,Complex.I_mul_I,neg_one_smul,map_neg] at hg
  change A c z ((2 : ℝ) • V.field.val c z - (poissonGrad hA u).val c z) a =
    2 * A c z (V.field.val c z) a + _
  rw [poissonGrad_in_patch hA u c z hz,map_sub,map_smul,sub_apply,
    smul_apply,smul_eq_mul,← hg,sub_eq_add_neg]
  rfl

/-- The weak Poisson construction at gradient level.  Projection does
    not refer to scalar means, so it also works on disconnected Y. -/
lemma residual_approximation (hA : Kahler A) (V : Datum A) :
    ∃ u : ℕ → Scalar n Y,
      CauchySeq (fun i => poissonTestGrad hA (u i)) ∧
      (∀ φ : Scalar n Y, Tendsto
        (fun i => poissonFieldPair A (residual hA V (u i)) (poissonGrad hA φ))
          atTop (𝓝 0)) := by
  let S := LinearMap.range (poissonTestGrad hA)
  let K := S.topologicalClosure
  have hclosed : IsClosed (K : Set (PoissonL2 hA)) := isClosed_closure
  letI : CompleteSpace K := hclosed.completeSpace_coe
  let w := poissonL2In hA ((2 : ℝ) • V.field)
  let v := K.starProjection w
  have hv : v ∈ closure (S : Set (PoissonL2 hA)) := (K.orthogonalProjectionOnto w).property
  obtain ⟨s,hs,ht⟩ := mem_closure_iff_seq_limit.mp hv
  have hu (i : ℕ) : ∃ u : Scalar n Y, poissonTestGrad hA u = s i := hs i
  choose u hu using hu
  have hseq : (fun i => poissonTestGrad hA (u i)) = s := funext hu
  refine ⟨u, ?_, ?_⟩
  · rw [hseq]
    exact ht.cauchySeq
  intro φ
  have hp : poissonTestGrad hA φ ∈ K := subset_closure (show poissonTestGrad hA φ ∈ S from ⟨φ,rfl⟩)
  have horth : ⟪w-v,poissonTestGrad hA φ⟫_ℝ = 0 := by
    rw [real_inner_comm]
    exact K.sub_starProjection_mem_orthogonal w _ hp
  have ht' : Tendsto (fun i => ⟪w - s i,poissonTestGrad hA φ⟫_ℝ) atTop
      (𝓝 ⟪w-v,poissonTestGrad hA φ⟫_ℝ) :=
    (tendsto_const_nhds.sub ht).inner tendsto_const_nhds
  rw [horth] at ht'
  apply ht'.congr'
  apply Eventually.of_forall
  intro i
  dsimp only
  rw [← poissonL2In_inner hA,residual,map_sub,← hu i]
  rfl

def defect (A : Forms n Y) (V : Datum A) (u : Scalar n Y)
    (c : Patch n Y) (z : Coord n) : Coord n →L[ℝ] ℝ :=
  (2 : ℝ) • insertion A V c z + rotateCovector n (fderiv ℝ (u.val ∘ c.param) z)

lemma defect_pair (hA : Kahler A) (V : Datum A) (u : Scalar n Y)
    (c : Patch n Y) (z : Coord n) (hz : z ∈ c.dom) :
    defect A V u c z = A c z ((residual hA V u).val c z) :=
  ContinuousLinearMap.ext (fun a => (residual_pair hA V u c z hz a).symm)

lemma defect_exterior (hA : Kahler A) (V : Datum A) (u : Scalar n Y)
    (c : Patch n Y) (z : Coord n) (hz : z ∈ c.dom) (a b : Coord n) :
    exteriorOne (defect A V u c) z a b =
      2 * (exteriorOne (insertion A V c) z a b - ddc u.val c z a b) := by
  have hs : ContDiffAt ℝ ∞ (fderiv ℝ (u.val ∘ c.param)) z :=
    (u.property.2 c z hz).fderiv_right (by simp)
  have ha := ((smoothInsertion hA V c z hz).differentiableAt (by simp)).hasFDerivAt
  have hb := (rotateCovector n).hasFDerivAt.comp z
    (hs.differentiableAt (by simp)).hasFDerivAt
  have hd := ((ha.const_smul (2 : ℝ)).add hb).fderiv
  have he (p q : Coord n) : fderiv ℝ (defect A V u c) z p q =
      2 * fderiv ℝ (insertion A V c) z p q +
      fderiv ℝ (fderiv ℝ (u.val ∘ c.param)) z p (Complex.I • q) :=
    DFunLike.congr_fun (DFunLike.congr_fun hd p) q
  change exteriorOne (defect A V u c) z a b =
    2 * (exteriorOne (insertion A V c) z a b - ddc u.val c z a b)
  unfold exteriorOne ddc
  rw [he,he]
  ring

lemma defect_type (hA : Kahler A) (V : Datum A) (u : Scalar n Y)
    (c : Patch n Y) (z : Coord n) (hz : z ∈ c.dom) (a b : Coord n) :
    exteriorOne (defect A V u c) z (Complex.I • a) (Complex.I • b) =
      exteriorOne (defect A V u c) z a b := by
  rw [defect_exterior hA V u c z hz, defect_exterior hA V u c z hz,
    show exteriorOne (insertion A V c) z (Complex.I • a) (Complex.I • b) =
      exteriorOne (insertion A V c) z a b from V.type c z hz a b]
  have hu : ContDiffAt ℝ ∞ (u.val ∘ c.param) z := u.property.2 c z hz
  have hs := hu.isSymmSndFDerivAt (by simp)
  unfold ddc
  simp only [smul_smul,Complex.I_mul_I,neg_one_smul,map_neg,
    hs (Complex.I • b) a, hs (Complex.I • a) b]
  ring

/-- Smooth exact real (1,1) errors for which the trace vanishes in the
    weak limit.  The approximants to the primitive are Cauchy in L². -/
theorem weakPotentialApproximation (hA : Kahler A) (V : Datum A) :
    ∃ u : ℕ → Scalar n Y, CauchySeq (fun i => poissonTestGrad hA (u i)) ∧
      CauchySeq (fun i => poissonL2In hA (residual hA V (u i))) ∧
      (∀ φ : Scalar n Y, Tendsto
        (fun i => poissonFieldPair A (residual hA V (u i)) (poissonGrad hA φ))
          atTop (𝓝 0)) ∧
      ∀ i (c : Patch n Y) z, z ∈ c.dom →
        defect A V (u i) c z = A c z ((residual hA V (u i)).val c z) ∧
        ∀ a b : Coord n,
          exteriorOne (defect A V (u i) c) z a b =
            2 * (exteriorOne (insertion A V c) z a b - ddc (u i).val c z a b) ∧
          exteriorOne (defect A V (u i) c) z (Complex.I • a) (Complex.I • b) =
            exteriorOne (defect A V (u i) c) z a b := by
  obtain ⟨u,hc,ht⟩ := residual_approximation hA V
  refine ⟨u,hc,?_,ht,?_⟩
  · obtain ⟨w,hw⟩ := cauchySeq_tendsto_of_complete hc
    have hr : Tendsto (fun i => poissonL2In hA (residual hA V (u i))) atTop
        (𝓝 (poissonL2In hA ((2 : ℝ) • V.field) - w)) := by
      simp only [residual,map_sub]
      exact tendsto_const_nhds.sub hw
    exact hr.cauchySeq
  · intro i c z hz
    refine ⟨defect_pair hA V (u i) c z hz,?_⟩
    intro a b
    exact ⟨defect_exterior hA V (u i) c z hz a b, defect_type hA V (u i) c z hz a b⟩

private lemma zeroDerivative {ψ : Coord n → ℝ} {z : Coord n} (hz : z ∉ tsupport ψ)
    (a : Coord n) : fderiv ℝ ψ z a = 0 := by
  have he : ψ =ᶠ[𝓝 z] (fun _ => (0 : ℝ)) := by
    filter_upwards [(isClosed_tsupport ψ).isOpen_compl.mem_nhds hz] with w hw
    exact image_eq_zero_of_notMem_tsupport hw
  rw [he.fderiv_eq]
  simp

lemma smooth_defect (hA : Kahler A) (V : Datum A)
    (u : Scalar n Y) (c : Patch n Y) {z : Coord n} (hz : z ∈ c.dom) :
    ContDiffAt ℝ ∞ (defect A V u c) z := by
  have hdu : ContDiffAt ℝ ∞ (fderiv ℝ (u.val ∘ c.param)) z :=
    (u.property.2 c z hz).fderiv_right (by simp)
  have hv : ContDiffAt ℝ ∞ (fun x => (2 : ℝ) • insertion A V c x) z :=
    (contDiffAt_const (c := (2 : ℝ))).smul (smoothInsertion hA V c z hz)
  exact hv.add ((rotateCovector n).contDiff.contDiffAt.comp z hdu)

lemma weak_defect_formula (hA : Kahler A) (V : Datum A)
    (u : Scalar n Y) (c : Patch n Y) {ψ : Coord n → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hk : HasCompactSupport ψ) (hs : tsupport ψ ⊆ c.dom) (a b : Coord n) :
    weakExterior (contractField A (residual hA V u) c) a b ψ =
      ∫ z, ψ z * (2 * (exteriorOne (insertion A V c) z a b - ddc u.val c z a b)) ∂chartLebesgue n := by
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
    rw [defect_exterior hA V u c z (hs hz)]
  · simp [image_eq_zero_of_notMem_tsupport hz]

lemma weak_defect_type (hA : Kahler A) (V : Datum A)
    (u : Scalar n Y) (c : Patch n Y) {ψ : Coord n → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hk : HasCompactSupport ψ) (hs : tsupport ψ ⊆ c.dom) (a b : Coord n) :
    weakExterior (contractField A (residual hA V u) c) (Complex.I • a) (Complex.I • b) ψ =
      weakExterior (contractField A (residual hA V u) c) a b ψ := by
  rw [weak_defect_formula hA V u c hψ hk hs, weak_defect_formula hA V u c hψ hk hs]
  apply integral_congr_ae
  refine ae_of_all _ fun z => ?_
  change ψ z * (2 * (exteriorOne (insertion A V c) z (Complex.I • a) (Complex.I • b) -
    ddc u.val c z (Complex.I • a) (Complex.I • b))) =
    ψ z * (2 * (exteriorOne (insertion A V c) z a b - ddc u.val c z a b))
  by_cases hz : z ∈ tsupport ψ
  · have h := defect_type hA V u c z (hs hz) a b
    rw [defect_exterior hA V u c z (hs hz), defect_exterior hA V u c z (hs hz)] at h
    exact congrArg (fun t => ψ z * t) h
  · simp [image_eq_zero_of_notMem_tsupport hz]

/-- Recover L²_loc coefficients of the limiting error form directly from
    the smooth Hilbert-space approximants. Their exterior derivatives converge
    distributionally, with type (1,1) preserved in the limit. -/
theorem distributionalDefect (hA : Kahler A) (V : Datum A) :
    ∃ u : ℕ → Scalar n Y, ∃ β : Patch n Y → Coord n → Coord n →L[ℝ] ℝ,
      CauchySeq (fun i => poissonTestGrad hA (u i)) ∧
      Realizes A (fun i => residual hA V (u i)) β ∧
      (∀ φ : Scalar n Y, Tendsto
        (fun i => poissonFieldPair A (residual hA V (u i)) (poissonGrad hA φ))
          atTop (𝓝 0)) ∧
      ∀ (c : Patch n Y) (ψ : Coord n → ℝ), ContDiff ℝ ∞ ψ →
        HasCompactSupport ψ → tsupport ψ ⊆ c.dom → ∀ a b : Coord n,
          weakExterior (β c) (Complex.I • a) (Complex.I • b) ψ = weakExterior (β c) a b ψ ∧
          Tendsto (fun i => ∫ z, ψ z * (2 * (exteriorOne (insertion A V c) z a b -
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

omit [BorelSpace Y] [IsManifold 𝓘(ℂ, Coord n) ∞ Y] [CompactSpace Y] [T2Space Y] in
private lemma inverse_apply_self (B : Bilinear n) (hb : B.IsInvertible) (x : Coord n) :
    ContinuousLinearMap.inverse B (B x) = x := by
  rcases hb with ⟨e, rfl⟩
  rw [ContinuousLinearMap.inverse_equiv]
  exact e.symm_apply_apply x

theorem smooth_residual_on
    (hA : Kahler A) (V : Datum A) (u : Scalar n Y)
    (c : Patch n Y) : ContDiffOn ℝ ∞ ((residual hA V u).val c) c.dom := by
  intro z hz
  have hi : ContDiffAt ℝ ∞ ContinuousLinearMap.inverse (A c z) :=
    (kahler_invertible hA c hz).contDiffAt_map_inverse
  have hp := (hi.comp z ((hA.1 c).1.contDiffAt (c.openDom.mem_nhds hz))).clm_apply
    (smooth_defect hA V u c hz)
  apply ContDiffAt.contDiffWithinAt
  apply hp.congr_of_eventuallyEq
  filter_upwards [c.openDom.mem_nhds hz] with x hx
  rw [Function.comp_apply,defect_pair hA V u c x hx,inverse_apply_self _ (kahler_invertible hA c hx)]

/-- The same chart test, extended by zero after division by the volume
density, works for all the smooth residuals.  Only one global test may
be used when taking the weak limit. -/
theorem primitive_residual_pair (hA : Kahler A) (V : Datum A)
    (c : Patch n Y) (ψ : Coord n → ℝ) (hψ : Test c ψ)
    (m : ℕ) (v w : Fin m → Coord n) (φ : Fin m → Coord n → ℝ)
    (hφ : ∀ k, Test c (φ k))
    (htr : ∀ z ∈ c.dom, ∀ e, Adapted (A c z) e → ∀ B : Bilinear n, (∀ a, B a a = 0) →
      (∑ k, φ k z * B (v k) (w k)) = ψ z * ∑ i, B (e i) (Complex.I • e i)) :
    ∃ f : Scalar n Y, (∀ z ∈ c.dom, f.val (c.param z) = ψ z / symplecticDensity (A c z)) ∧
      (∀ y ∉ c.param '' c.dom, f.val y = 0) ∧
      ∀ u : Scalar n Y, poissonFieldPair A (residual hA V u) (poissonGrad hA f) =
        -(∑ k, ext (contractField A (residual hA V u) c) (v k) (w k) (φ k)) := by
  obtain ⟨f,hc,hout,hf⟩ := poisson_test_transport hA c hψ
  obtain ⟨e,_,he⟩ := smoothAdaptedChartFrame hA c
  let ρ : Coord n → ℝ := fun z => symplecticDensity (A c z)
  let η : Coord n → ℝ := fun z => ψ z / ρ z
  have hη : Test c η := density_test hA c hψ
  refine ⟨f,hc,hout,?_⟩
  intro u
  let W := residual hA V u
  have hW : ContDiffOn ℝ ∞ (W.val c) c.dom := smooth_residual_on hA V u c
  have hw (x : Coord n) (hx : x ∈ tsupport η) :
      ContDiffAt ℝ ∞ (fun y => ρ y • W.val c y) x :=
    (smooth_density_at hA c (hη.2.2 hx)).smul
      (hW.contDiffAt (c.openDom.mem_nhds (hη.2.2 hx)))
  have hα : ContDiffOn ℝ ∞ (contractField A W c) c.dom :=
    (hA.1 c).1.clm_apply hW
  rw [hf W, local_primitive_ibp hη.1 hη.2.1 hw,
    ext_sum_of_trace_test A c ψ hψ m v w φ hφ htr (contractField A W c) hα e he]
  congr 1
  apply integral_congr_ae
  refine ae_of_all _ fun z => ?_
  by_cases hz : z ∈ c.dom
  · have hp : ρ z ≠ 0 := (density_pos_at hA c hz).ne'
    dsimp only [η, ρ]
    rw [divergence_density (hA.1 c) c.openDom hW hz (he z hz),
      ← mul_assoc, div_mul_cancel₀ _ hp]
    rfl
  · have h0 : ψ z = 0 :=
      image_eq_zero_of_notMem_tsupport (fun h => hz (hψ.2.2 h))
    simp [η,h0]

/-- Primitive vanishing for the distributional limit. In particular the chartwise
limit only needs local L² convergence and global orthogonality against
fixed smooth tests. This supplies the trace hypothesis for `WeakExactPrimitiveVanishing`. -/
theorem primitive_of_realizes (hA : Kahler A) (V : Datum A)
    {u : ℕ → Scalar n Y} {β : OneForm n Y}
    (hr : Realizes A (fun i => residual hA V (u i)) β)
    (hweak : ∀ f : Scalar n Y, Tendsto
      (fun i => poissonFieldPair A (residual hA V (u i)) (poissonGrad hA f)) atTop (𝓝 0)) :
    Primitive A β := by
  intro c ψ hψ m v w φ hφ htr
  obtain ⟨f,_,_,hf⟩ := primitive_residual_pair hA V c ψ hψ m v w φ hφ htr
  apply tendsto_nhds_unique (ext_sum_convergence hA hr c m v w φ hφ)
  have h := (hweak f).neg
  rw [neg_zero] at h
  apply h.congr'
  refine Eventually.of_forall fun i => ?_
  simp only [hf, neg_neg]


end ComplexFiberBundle.Geometry.Mabuchi.HolomorphicVariation.Exact
end
