import ComplexFiberBundle.Geometry.Twisting.RelativeTwistingMap
import ComplexFiberBundle.Geometry.KahlerFibrations.FiberwiseRiemannianMetric
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Calculus.ContDiff.Operations

/- Li–Sheng, arXiv:2602.13838v3, Definition 6.3, line 2266.
   The two coefficients in the twisted Simpson mechanism act on the
   actual vertical tangent fibers. We use the equivalent real description
   of complex linearity from Definition 6.2. Both lengths in the operator
   norm quotient are computed using the given Riemannian metric. -/

namespace ComplexFiberBundle.Geometry.Twisting

open scoped Manifold ContDiff
open NzLean.ComplexGeometry.Lemma22
open NzLean.VariationNonabelianHodgeStructure.Definition62
open NzLean.RelativelyKahlerFibrations.Definition41

set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2700000

universe u

section NormQuotient

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The metric length ratio of an endomorphism. At zero the quotient
    is zero, which does not change its supremum. -/
noncomputable def metricNormRatio (G : W →ₗ[ℝ] W →ₗ[ℝ] ℝ)
    (L : W →L[ℝ] W) (v : W) : ℝ :=
  Real.sqrt (G (L v) (L v)) / Real.sqrt (G v v)

private theorem metricLength_smul (G : W →ₗ[ℝ] W →ₗ[ℝ] ℝ)
    {c : ℝ} (hc : 0 < c) (v : W) :
    Real.sqrt (G (c • v) (c • v)) = c * Real.sqrt (G v v) := by
  have h : G (c • v) (c • v) = c ^ 2 * G v v := by
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, sq, mul_assoc]
  rw [h, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le]

private theorem metricNormRatio_smul (G : W →ₗ[ℝ] W →ₗ[ℝ] ℝ)
    (L : W →L[ℝ] W) {c : ℝ} (hc : 0 < c) (v : W) :
    metricNormRatio G L (c • v) = metricNormRatio G L v := by
  unfold metricNormRatio
  rw [map_smul L, metricLength_smul G hc, metricLength_smul G hc,
    mul_div_mul_left _ _ hc.ne']

private theorem metricLength_continuous [FiniteDimensional ℝ W]
    (G : W →ₗ[ℝ] W →ₗ[ℝ] ℝ) :
    Continuous (fun v : W => Real.sqrt (G v v)) := by
  let b : W →ₗ[ℝ] (W →L[ℝ] ℝ) :=
    { toFun := fun v => ⟨G v, (G v).continuous_of_finiteDimensional⟩
      map_add' := by
        intro v w
        apply ContinuousLinearMap.ext
        intro t
        change G (v + w) t = G v t + G w t
        rw [map_add G, LinearMap.add_apply]
      map_smul' := by
        intro c v
        apply ContinuousLinearMap.ext
        intro t
        change G (c • v) t = c • G v t
        rw [map_smul G, LinearMap.smul_apply] }
  have h : Continuous (fun v : W => b v v) :=
    b.continuous_of_finiteDimensional.clm_apply continuous_id
  exact Real.continuous_sqrt.comp h

/-- Compactness of the ambient unit sphere bounds the homogeneous
    quotient. The value of the quotient itself uses only G. -/
private theorem metricNormRatio_bddAbove [FiniteDimensional ℝ W]
    (G : W →ₗ[ℝ] W →ₗ[ℝ] ℝ) (L : W →L[ℝ] W)
    (hG : ∀ v : W, v ≠ 0 → 0 < G v v) :
    BddAbove (Set.range (metricNormRatio G L)) := by
  have hd := metricLength_continuous G
  have hn : Continuous (fun v : W => Real.sqrt (G (L v) (L v))) :=
    hd.comp L.continuous
  have hden : ∀ v ∈ Metric.sphere (0 : W) 1, Real.sqrt (G v v) ≠ 0 := by
    intro v hv
    have hne : v ≠ 0 := by
      intro hv0
      rw [Metric.mem_sphere, dist_zero_right, hv0, norm_zero] at hv
      exact zero_ne_one hv
    exact (Real.sqrt_pos.mpr (hG v hne)).ne'
  have hs : ContinuousOn (metricNormRatio G L) (Metric.sphere (0 : W) 1) :=
    hn.continuousOn.div hd.continuousOn hden
  obtain ⟨M, hM⟩ :=
    ((isCompact_sphere (0 : W) 1).image_of_continuousOn hs).bddAbove
  refine ⟨max 0 M, ?_⟩
  rintro _ ⟨v, rfl⟩
  by_cases hv : v = 0
  · subst v
    have hz : metricNormRatio G L 0 = 0 := by
      simp only [metricNormRatio, map_zero, LinearMap.zero_apply,
        Real.sqrt_zero, zero_div]
    exact hz.le.trans (le_max_left _ _)
  · have hn' : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have hi : 0 < ‖v‖⁻¹ := inv_pos.mpr hn'
    have hu : ‖v‖⁻¹ • v ∈ Metric.sphere (0 : W) 1 := by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos hi, inv_mul_cancel₀ hn'.ne']
    have hb : metricNormRatio G L (‖v‖⁻¹ • v) ≤ M :=
      hM (Set.mem_image_of_mem (metricNormRatio G L) hu)
    rw [metricNormRatio_smul G L hi] at hb
    exact hb.trans (le_max_right _ _)

private theorem positive_of_metricNormRatio_isLUB
    (G : W →ₗ[ℝ] W →ₗ[ℝ] ℝ) (L : W →L[ℝ] W)
    (hG : ∀ v : W, v ≠ 0 → 0 < G v v) (hL : L ≠ 0)
    {r : ℝ} (hr : IsLUB (Set.range (metricNormRatio G L)) r) :
    0 < r := by
  obtain ⟨v, hv⟩ : ∃ v : W, L v ≠ 0 := by
    by_contra h
    apply hL
    apply ContinuousLinearMap.ext
    intro v
    change L v = 0
    by_contra hv
    exact h ⟨v, hv⟩
  have hv0 : v ≠ 0 := by
    intro h
    subst v
    exact hv (map_zero L)
  have hp : 0 < metricNormRatio G L v :=
    div_pos (Real.sqrt_pos.mpr (hG (L v) hv))
      (Real.sqrt_pos.mpr (hG v hv0))
  have hle : metricNormRatio G L v ≤ r := hr.1 ⟨v, rfl⟩
  exact lt_of_lt_of_le hp hle

private noncomputable def scaledSymm (b : W ≃L[ℝ] W)
    (a : ℝ) (ha : a ≠ 0) : W ≃L[ℝ] W where
  toFun := fun v => a • b.symm v
  invFun := fun v => a⁻¹ • b v
  map_add' := by
    intro v w
    change a • b.symm (v + w) = a • b.symm v + a • b.symm w
    rw [map_add, smul_add]
  map_smul' := by
    intro c v
    change a • b.symm (c • v) = c • (a • b.symm v)
    rw [map_smul, smul_comm a c]
  left_inv := by
    intro v
    change a⁻¹ • b (a • b.symm v) = v
    rw [map_smul b, ContinuousLinearEquiv.apply_symm_apply,
      smul_smul, inv_mul_cancel₀ ha, one_smul]
  right_inv := by
    intro v
    change a • b.symm (a⁻¹ • b v) = v
    rw [map_smul b.symm, ContinuousLinearEquiv.symm_apply_apply,
      smul_smul, mul_inv_cancel₀ ha, one_smul]
  continuous_toFun :=
    (show Continuous (fun _ : W => a) from continuous_const).smul b.symm.continuous
  continuous_invFun :=
    (show Continuous (fun _ : W => a⁻¹) from continuous_const).smul b.continuous

end NormQuotient

variable {E F V X S Y : Type u}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V]
  [TopologicalSpace X] [ChartedSpace E X]
  [TopologicalSpace S] [ChartedSpace F S]
  [TopologicalSpace Y] [ChartedSpace V Y]
  [IsScalarTower ℝ ℂ F] [IsScalarTower ℝ ℂ V]
  [IsManifold 𝓘(ℝ,E) ∞ X] [IsManifold 𝓘(ℂ,F) ∞ S]
  [IsManifold 𝓘(ℝ,F) ∞ S] [IsManifold 𝓘(ℝ,V) ∞ Y]

variable (q : SmoothFamily E F V X S Y)

/-- The parametrization criterion of SmoothVerticalMap restricted to
    parameters whose base point lies in U. -/
def SmoothVerticalMapOn (U : Set X)
    (L : ∀ x : X, vertical E F q.f x → vertical E F q.f x) : Prop :=
  ∀ (P : Type u) [NormedAddCommGroup P] [NormedSpace ℝ P]
      (f : P → X) (v : ∀ t : P, vertical E F q.f (f t)) (p : P),
    f p ∈ U →
    ContMDiffAt 𝓘(ℝ,P) 𝓘(ℝ,E) ∞ f p →
    ContMDiffAt 𝓘(ℝ,P) 𝓘(ℝ,E) ∞
      (fun t => realD 𝓘(ℝ,E) 𝓘(ℝ,E)
        (fun x : X => chartAt E (f p) x) (f t) (v t).val) p →
    ContMDiffAt 𝓘(ℝ,P) 𝓘(ℝ,E) ∞
      (fun t => realD 𝓘(ℝ,E) 𝓘(ℝ,E)
        (fun x : X => chartAt E (f p) x) (f t) (L (f t) (v t)).val) p

variable {q}

private theorem smooth_scalar_twist {U : Set X} {r : X → ℝ}
    (hU : IsOpen U) (hr : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ r U)
    (a : ℝ → ℝ) (ha : ∀ x : X, ContDiffAt ℝ ∞ a (r x))
    {L : ∀ x : X, vertical E F q.f x → vertical E F q.f x}
    (hL : SmoothVerticalMap q L) :
    SmoothVerticalMapOn q U (fun x v => a (r x) • L x v) := by
  intro P _ _ f v p hp hf hv
  let D : P → (E →L[ℝ] E) := fun t =>
    realD 𝓘(ℝ,E) 𝓘(ℝ,E) (fun x : X => chartAt E (f p) x) (f t)
  have hrf : ContMDiffAt 𝓘(ℝ,P) 𝓘(ℝ,ℝ) ∞ (r ∘ f) p :=
    (hr.contMDiffAt (hU.mem_nhds hp)).comp p hf
  have hs : ContDiffAt ℝ ∞ (fun t => a (r (f t))) p :=
    (ha (f p)).comp p (contMDiffAt_iff_contDiffAt.mp hrf)
  have hLv : ContMDiffAt 𝓘(ℝ,P) 𝓘(ℝ,E) ∞
      (fun t => D t (L (f t) (v t)).val) p := hL P f v p hf hv
  change ContMDiffAt 𝓘(ℝ,P) 𝓘(ℝ,E) ∞
    (fun t => D t (a (r (f t)) • (L (f t) (v t)).val)) p
  simp only [map_smul]
  exact contMDiffAt_iff_contDiffAt.mpr
    (hs.smul (contMDiffAt_iff_contDiffAt.mp hLv))

/-- The specified maps are the forward and inverse maps of real
    continuous linear equivalences respecting the complex scalar actions
    determined by the two vertical complex structures. -/
def InverseComplexLinearMaps (A B : FiberwiseComplexStructure q)
    (T R : ∀ x : X, vertical E F q.f x → vertical E F q.f x) : Prop :=
  ∃ e : ∀ x : X, vertical E F q.f x ≃L[ℝ] vertical E F q.f x,
    (∀ (x : X) (v : vertical E F q.f x), e x v = T x v) ∧
    (∀ (x : X) (v : vertical E F q.f x), (e x).symm v = R x v) ∧
    (∀ (x : X) (z : ℂ) (v : vertical E F q.f x),
      e x (z.re • v + z.im • A.J x v) =
        z.re • e x v + z.im • B.J x (e x v)) ∧
    (∀ (x : X) (z : ℂ) (v : vertical E F q.f x),
      (e x).symm (z.re • v + z.im • B.J x v) =
        z.re • (e x).symm v + z.im • A.J x ((e x).symm v))

private theorem scaled_inverse_pair {A B : FiberwiseComplexStructure q}
    (β : RelativeTwistingMap A B) (a : X → ℝ) (ha : ∀ x : X, a x ≠ 0) :
    InverseComplexLinearMaps B A
      (fun x v => a x • (β.toReal x).symm v)
      (fun x v => (a x)⁻¹ • β.toReal x v) := by
  let e : ∀ x : X, vertical E F q.f x ≃L[ℝ] vertical E F q.f x :=
    fun x => scaledSymm (β.toReal x) (a x) (ha x)
  refine ⟨e, fun _ _ => rfl, fun _ _ => rfl, ?_, ?_⟩
  · apply (intertwining_iff_complex_linearity B A e).mp
    intro x v
    have hi : (β.toReal x).symm (B.J x v) =
        A.J x ((β.toReal x).symm v) := by
      apply (β.toReal x).injective
      rw [ContinuousLinearEquiv.apply_symm_apply, β.intertwines x,
        ContinuousLinearEquiv.apply_symm_apply]
    change a x • (β.toReal x).symm (B.J x v) =
      A.J x (a x • (β.toReal x).symm v)
    rw [hi, map_smul (A.J x)]
  · apply (intertwining_iff_complex_linearity A B (fun x => (e x).symm)).mp
    intro x v
    change (a x)⁻¹ • β.toReal x (A.J x v) =
      B.J x ((a x)⁻¹ • β.toReal x v)
    rw [β.intertwines x v, map_smul (B.J x)]

variable {hproj : IsSmoothBundleProjection
  (E := E) (B := F) (V := V) (Y := Y) q.f}

/-- The difference of the two complex structures is evaluated on the
    common real vertical tangent space with the metric of Definition 4.1. -/
noncomputable def twistingNormRatio
    (g : FiberwiseRiemannianMetric (E := E) (B := F) (V := V) (Y := Y) q.f hproj)
    (A B : FiberwiseComplexStructure q) (x : X) (v : vertical E F q.f x) : ℝ :=
  metricNormRatio (W := ↥(vertical E F q.f x)) (g.g x) (A.J x - B.J x) v

/-- The pointwise operator norm with respect to g. -/
noncomputable def twistingRadius
    (g : FiberwiseRiemannianMetric (E := E) (B := F) (V := V) (Y := Y) q.f hproj)
    (A B : FiberwiseComplexStructure q) (x : X) : ℝ :=
  sSup (Set.range (twistingNormRatio g A B x))

/-- The assertion for any real-valued operator norm specified by its
    least-upper-bound property. No dimension condition is needed here. -/
theorem scaledTwistingOfOperatorNorm {A B : FiberwiseComplexStructure q}
    (g : FiberwiseRiemannianMetric (E := E) (B := F) (V := V) (Y := Y) q.f hproj)
    (hJ : ∀ x : X, A.J x - B.J x ≠ 0) (β : RelativeTwistingMap A B)
    (r : X → ℝ)
    (hnorm : ∀ x : X, IsLUB (Set.range (twistingNormRatio g A B x)) (r x)) :
    (∀ x : X, 0 < r x) ∧
    InverseComplexLinearMaps B A
      (fun x v => (2 * r x) • (β.toReal x).symm v)
      (fun x v => (2 * r x)⁻¹ • β.toReal x v) ∧
    ∀ U : Set X, IsOpen U → ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ r U →
      SmoothVerticalMapOn q U (fun x v => (2 * r x) • (β.toReal x).symm v) ∧
      SmoothVerticalMapOn q U (fun x v => (2 * r x)⁻¹ • β.toReal x v) := by
  have hp : ∀ x : X, 0 < r x := by
    intro x
    exact positive_of_metricNormRatio_isLUB (W := ↥(vertical E F q.f x))
      (g.g x) (A.J x - B.J x) (g.positive x) (hJ x) (hnorm x)
  have hne : ∀ x : X, 2 * r x ≠ 0 :=
    fun x => mul_ne_zero two_ne_zero (hp x).ne'
  refine ⟨hp, scaled_inverse_pair β (fun x => 2 * r x) hne, ?_⟩
  intro U hU hr
  have hd : ∀ x : X, ContDiffAt ℝ ∞ (fun t : ℝ => 2 * t) (r x) := by
    intro x
    have hc : ContDiffAt ℝ ∞ (fun _ : ℝ => (2 : ℝ)) (r x) := contDiffAt_const
    have hi : ContDiffAt ℝ ∞ (fun t : ℝ => t) (r x) := contDiffAt_id
    exact hc.mul hi
  constructor
  · exact smooth_scalar_twist hU hr (fun t => 2 * t) hd β.smoothInverse
  · exact smooth_scalar_twist hU hr (fun t => (2 * t)⁻¹)
      (fun x => (hd x).inv (hne x)) β.smooth

/-- Definition 6.3, the scaled twisting isomorphism. For the ordinary
    finite-dimensional manifold fibers, the identification in the
    integrability data transfers finite dimensionality to ker df.
    Consequently the metric operator norm exists as a real supremum.
    Smoothness of the scaled maps is asserted on every open smooth
    locus of that norm. -/
theorem scaledTwistingIsomorphism [FiniteDimensional ℝ V]
    {A B : FiberwiseComplexStructure q}
    (g : FiberwiseRiemannianMetric (E := E) (B := F) (V := V) (Y := Y) q.f hproj)
    (hJ : ∀ x : X, A.J x - B.J x ≠ 0) (β : RelativeTwistingMap A B) :
    let r := twistingRadius g A B
    (∀ x : X, IsLUB (Set.range (twistingNormRatio g A B x)) (r x)) ∧
    (∀ x : X, 0 < r x) ∧
    InverseComplexLinearMaps B A
      (fun x v => (2 * r x) • (β.toReal x).symm v)
      (fun x v => (2 * r x)⁻¹ • β.toReal x v) ∧
    ∀ U : Set X, IsOpen U → ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ r U →
      SmoothVerticalMapOn q U (fun x v => (2 * r x) • (β.toReal x).symm v) ∧
      SmoothVerticalMapOn q U (fun x v => (2 * r x)⁻¹ • β.toReal x v) := by
  have hnorm : ∀ x : X,
      IsLUB (Set.range (twistingNormRatio g A B x)) (twistingRadius g A B x) := by
    intro x
    obtain ⟨c, hc⟩ := A.integrable (q.f x)
    obtain ⟨_, _, hd⟩ := hc
    obtain ⟨d, _, _⟩ := hd ⟨x, rfl⟩
    letI : FiniteDimensional ℝ (vertical E F q.f x) :=
      FiniteDimensional.of_injective d.symm.toLinearEquiv.toLinearMap d.symm.injective
    have hb : BddAbove (Set.range (twistingNormRatio g A B x)) :=
      metricNormRatio_bddAbove (W := ↥(vertical E F q.f x))
        (g.g x) (A.J x - B.J x) (g.positive x)
    have hn : (Set.range (twistingNormRatio g A B x)).Nonempty :=
      ⟨twistingNormRatio g A B x 0, 0, rfl⟩
    exact isLUB_csSup hn hb
  exact ⟨hnorm, scaledTwistingOfOperatorNorm g hJ β (twistingRadius g A B) hnorm⟩

end ComplexFiberBundle.Geometry.Twisting
