import NonlinearBKNMorphism.Algebra.LieTheory.RealFormDifferentialExtension
import NonlinearBKNMorphism.Algebra.LieTheory.CompactOrbitSeparation
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

noncomputable section

open Filter Topology ChartedSpace
open scoped Manifold ContDiff
open NzLean.Algebra.RealFormDifferentialExtension

namespace ComplexFiberBundle.Analysis.HarmonicMaps.CompactRealFormMetricDescent

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2400000

/- Li–Sheng, arXiv:2602.13838v3, §5, near line 1986.
   For the averaging construction on the compact real form, we first
   establish the representation law and continuity of the actual
   differential of conjugation in the identity chart. -/

variable (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
  {K : Type*} [Group K] [TopologicalSpace K] [ChartedSpace X K]

/-- The adjoint action in real tangent coordinates at the identity. -/
def realAd (k : K) : X →L[ℝ] X :=
  fderiv ℝ (coordMap X X (fun y : K => k * y * k⁻¹)) (unitCoord X K)

private theorem realAd_one :
    realAd X (1 : K) = ContinuousLinearMap.id ℝ X := by
  let e := chartAt X (1 : K)
  let u := unitCoord X K
  have hu : u ∈ e.target := e.map_source (mem_chart_source X (1 : K))
  have h : HasFDerivAt (coordMap X X (fun y : K => 1 * y * (1 : K)⁻¹))
      (ContinuousLinearMap.id ℝ X) u := by
    apply (hasFDerivAt_id (𝕜 := ℝ) u).congr_of_eventuallyEq
    filter_upwards [e.open_target.mem_nhds hu] with z hz
    change e (1 * e.symm z * (1 : K)⁻¹) = z
    rw [one_mul, inv_one, mul_one, e.right_inv hz]
  exact h.fderiv

variable [LieGroup 𝓘(ℝ,X) ∞ K]

private theorem conjugation_smooth (k : K) :
    ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,X) ∞ (fun y : K => k * y * k⁻¹) := by
  have a : ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,X) ∞ (fun _ : K => k) := contMDiff_const
  have b : ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,X) ∞ (fun y : K => y) := contMDiff_id
  exact (a.mul b).mul a.inv

private theorem realAd_hasFDerivAt (k : K) :
    HasFDerivAt (coordMap X X (fun y : K => k * y * k⁻¹))
      (realAd X k) (unitCoord X K) := by
  have h := conjugation_smooth X k (1 : K)
  rw [contMDiffAt_iff] at h
  have d := h.2.contDiffAt (by
    refine Filter.mem_of_superset Filter.univ_mem ?_
    intro z _
    exact ⟨z,rfl⟩)
  change ContDiffAt ℝ ∞ (fun z : X => chartAt X (k * 1 * k⁻¹)
    (k * (chartAt X (1 : K)).symm z * k⁻¹)) (unitCoord X K) at d
  rw [mul_one, mul_inv_cancel] at d
  exact (d.differentiableAt (by decide)).hasFDerivAt

/-- Differentiating composition of conjugations gives the order of
multiplication required for the right Haar substitution. -/
theorem realAd_mul (a b : K) :
    realAd X (a * b) = (realAd X a).comp (realAd X b) := by
  let e := chartAt X (1 : K)
  let u := unitCoord X K
  let f := fun k : K => coordMap X X (fun y : K => k * y * k⁻¹)
  have h₁ : (1 : K) ∈ e.source := mem_chart_source X (1 : K)
  have hu : e.symm u = 1 := e.left_inv h₁
  have hb : f b u = u := by
    change e (b * e.symm u * b⁻¹) = e (1 : K)
    rw [hu, mul_one, mul_inv_cancel]
  have ha : HasFDerivAt (f a) (realAd X a) (f b u) := by
    rw [hb]
    exact realAd_hasFDerivAt X a
  have hc : ContinuousAt (fun z : X => b * e.symm z * b⁻¹) u :=
    (conjugation_smooth X b).continuous.continuousAt.comp
      (e.symm.continuousAt (e.map_source h₁))
  have ht : Tendsto (fun z : X => b * e.symm z * b⁻¹) (𝓝 u) (𝓝 (1 : K)) := by
    have t := hc.tendsto
    change Tendsto _ _ (𝓝 (b * e.symm u * b⁻¹)) at t
    rw [hu, mul_one, mul_inv_cancel] at t
    exact t
  have he : f (a * b) =ᶠ[𝓝 u] f a ∘ f b := by
    filter_upwards [ht.eventually (e.open_source.mem_nhds h₁)] with z hz
    change e (a * b * e.symm z * (a * b)⁻¹) =
      e (a * e.symm (e (b * e.symm z * b⁻¹)) * a⁻¹)
    rw [e.left_inv hz, mul_inv_rev]
    simp only [mul_assoc]
  have hd : HasFDerivAt (f b) (realAd X b) u := realAd_hasFDerivAt X b
  exact ((ha.comp u hd).congr_of_eventuallyEq he).fderiv

/-- In particular, conjugation preserves nonzero tangent vectors. -/
theorem realAd_injective (k : K) : Function.Injective (realAd X k) := by
  have h := realAd_mul X k⁻¹ k
  rw [inv_mul_cancel, realAd_one] at h
  have hl : Function.LeftInverse (realAd X k⁻¹) (realAd X k) := by
    intro x
    exact congrArg (fun A : X →L[ℝ] X => A x) h.symm
  exact hl.injective

/-- Joint smoothness of conjugation implies continuity of its partial
real differential at the identity, including on disconnected groups. -/
theorem realAd_continuous : Continuous (fun k : K => realAd X k) := by
  apply continuous_iff_continuousAt.mpr
  intro k
  let e := chartAt X k
  let u := unitCoord X K
  let F := fun t : X => coordMap X X
    (fun y : K => e.symm t * y * (e.symm t)⁻¹)
  have a : ContMDiff ((𝓘(ℝ,X)).prod (𝓘(ℝ,X))) 𝓘(ℝ,X) ∞
      (fun p : K × K => p.1) := contMDiff_fst
  have b : ContMDiff ((𝓘(ℝ,X)).prod (𝓘(ℝ,X))) 𝓘(ℝ,X) ∞
      (fun p : K × K => p.2) := contMDiff_snd
  have h : ContMDiff ((𝓘(ℝ,X)).prod (𝓘(ℝ,X))) 𝓘(ℝ,X) ∞
      (fun p : K × K => p.1 * p.2 * p.1⁻¹) := (a.mul b).mul a.inv
  have h₀ := h (k,(1 : K))
  rw [contMDiffAt_iff] at h₀
  have d := h₀.2.contDiffAt (by
    refine Filter.mem_of_superset Filter.univ_mem ?_
    intro z _
    exact ⟨⟨z.1,z.2⟩,rfl⟩)
  change ContDiffAt ℝ ∞
    (fun z : X × X => chartAt X (k * 1 * k⁻¹)
      (e.symm z.1 * (chartAt X (1 : K)).symm z.2 * (e.symm z.1)⁻¹))
    (e k,u) at d
  rw [mul_one, mul_inv_cancel] at d
  have dj : ContDiffAt ℝ ∞ (Function.uncurry F) (e k,u) := d
  have hd : ContDiffAt ℝ ∞ (fun t : X => fderiv ℝ (F t) u) (e k) := by
    apply ContDiffAt.fderiv (f := F) (g := fun _ : X => u)
    · exact dj
    · apply contDiffAt_const
    · decide
  have hk : k ∈ e.source := mem_chart_source X k
  have ht : Tendsto (fun y : K => realAd X (e.symm (e y))) (𝓝 k)
      (𝓝 (realAd X (e.symm (e k)))) :=
    hd.continuousAt.tendsto.comp (e.continuousAt hk).tendsto
  rw [e.left_inv hk] at ht
  apply ht.congr'
  filter_upwards [e.open_source.mem_nhds hk] with y hy
  exact congrArg (fun z : K => realAd X z) (e.left_inv hy)

section Averaging

open MeasureTheory

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V]

/-- Symmetry supplies linearity in the second argument. Finite dimension
then supplies continuity in both arguments. -/
private theorem bundleForm (f : V → V → ℝ)
    (hs : ∀ x y, f x y = f y x)
    (ha : ∀ x y z, f (x + y) z = f x z + f y z)
    (hm : ∀ (r : ℝ) x y, f (r • x) y = r • f x y) :
    ∃ B : V →L[ℝ] V →L[ℝ] ℝ, ∀ x y, B x y = f x y := by
  let R (x : V) : V →ₗ[ℝ] ℝ :=
    { toFun := f x
      map_add' := by
        intro y z
        change f x (y + z) = f x y + f x z
        rw [hs x (y + z), ha, hs y x, hs z x]
      map_smul' := by
        intro r y
        change f x (r • y) = r • f x y
        rw [hs x (r • y), hm, hs y x] }
  let L : V →ₗ[ℝ] (V →L[ℝ] ℝ) :=
    { toFun := fun x => (R x).toContinuousLinearMap
      map_add' := by
        intro x y
        apply ContinuousLinearMap.ext
        intro z
        exact ha x y z
      map_smul' := by
        intro r x
        apply ContinuousLinearMap.ext
        intro y
        exact hm r x y }
  exact ⟨L.toContinuousLinearMap, fun _ _ => rfl⟩

/-- Li–Sheng, §5, near line 1986. Average an arbitrary positive
symmetric real bilinear form by the adjoint action. The representation
law puts the change of variable on the right. Strict positivity uses
the full support of the diagonal integrand for each nonzero vector. -/
theorem exists_averagedForm [FiniteDimensional ℝ X]
    [CompactSpace K] [IsTopologicalGroup K]
    [MeasurableSpace K] [BorelSpace K]
    (μ : Measure K) [IsProbabilityMeasure μ] [μ.IsMulRightInvariant]
    (b₀ : X →ₗ[ℝ] X →ₗ[ℝ] ℝ)
    (hs₀ : ∀ x y, b₀ x y = b₀ y x)
    (hp₀ : ∀ x : X, x ≠ 0 → 0 < b₀ x x) :
    ∃ b : X →L[ℝ] X →L[ℝ] ℝ,
      (∀ x y, b x y = ∫ k : K, b₀ (realAd X k x) (realAd X k y) ∂μ) ∧
      (∀ x y, b x y = b y x) ∧
      (∀ x : X, x ≠ 0 → 0 < b x x) ∧
      (∀ (u : K) (x y : X), b (realAd X u x) (realAd X u y) = b x y) := by
  obtain ⟨B,hB⟩ := bundleForm (fun x y : X => b₀ x y) hs₀
    (fun x y z => congrArg (fun L : X →ₗ[ℝ] ℝ => L z) (map_add b₀ x y))
    (fun r x y => congrArg (fun L : X →ₗ[ℝ] ℝ => L y) (map_smul b₀ r x))
  let F := fun (x y : X) (k : K) => B (realAd X k x) (realAd X k y)
  let f := fun x y : X => ∫ k : K, F x y k ∂μ
  have hc (x : X) : Continuous (fun k : K => realAd X k x) :=
    (realAd_continuous X (K := K)).clm_apply continuous_const
  have hF (x y : X) : Continuous (F x y) :=
    (B.continuous.comp (hc x)).clm_apply (hc y)
  have hi (x y : X) : Integrable (F x y) μ :=
    (hF x y).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hs (x y : X) : f x y = f y x := by
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun k => by
      unfold F
      rw [hB, hB, hs₀]
  have ha (x y z : X) : f (x + y) z = f x z + f y z := by
    unfold f
    rw [← integral_add (hi x z) (hi y z)]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun k => by
      simp only [F, map_add, ContinuousLinearMap.add_apply]
  have hm (r : ℝ) (x y : X) : f (r • x) y = r • f x y := by
    unfold f
    rw [← integral_smul]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun k => by
      simp only [F, map_smul, ContinuousLinearMap.smul_apply]
  obtain ⟨b,hb⟩ := bundleForm f hs ha hm
  refine ⟨b,?_,?_,?_,?_⟩
  · intro x y
    rw [hb]
    simp only [f, F, hB]
  · intro x y
    rw [hb, hb, hs]
  · intro x hx
    have hp (k : K) : 0 < F x x k := by
      unfold F
      rw [hB]
      apply hp₀
      intro hz
      apply hx
      apply realAd_injective X k
      rw [hz, map_zero]
    rw [hb]
    apply (integral_pos_iff_support_of_nonneg (fun k => (hp k).le) (hi x x)).mpr
    have hfull : Function.support (F x x) = Set.univ :=
      Set.eq_univ_of_forall fun k => ne_of_gt (hp k)
    rw [hfull, measure_univ]
    exact one_pos
  · intro u x y
    rw [hb, hb]
    have he : F (realAd X u x) (realAd X u y) = fun k : K => F x y (k * u) := by
      funext k
      simp only [F, realAd_mul, ContinuousLinearMap.comp_apply]
    unfold f
    rw [he]
    exact integral_mul_right_eq_self (μ := μ) (F x y) u

end Averaging

end ComplexFiberBundle.Analysis.HarmonicMaps.CompactRealFormMetricDescent

end


noncomputable section

open Filter Topology ChartedSpace
open scoped Manifold ContDiff
open NzLean.Algebra.RealFormDifferentialExtension

namespace ComplexFiberBundle.Analysis.HarmonicMaps.CompactRealFormMetricDescent

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2400000

/- Li–Sheng, §5, near line 1986. The frame is computed by
   differentiating y ↦ π(g y) in the identity chart. The following
   calculation compares the frames of two representatives of a coset. -/

private theorem smoothInCharts (𝕜 : Type*) [NontriviallyNormedField 𝕜]
    (D F : Type*) [NormedAddCommGroup D] [NormedSpace 𝕜 D]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace D M] [ChartedSpace F N] (f : M → N) (x : M)
    (hf : ContMDiffAt 𝓘(𝕜,D) 𝓘(𝕜,F) ∞ f x) :
    ContDiffAt 𝕜 ∞ (fun z : D => chartAt F (f x) (f ((chartAt D x).symm z)))
      (chartAt D x x) := by
  rw [contMDiffAt_iff] at hf
  exact hf.2.contDiffAt (by
    refine Filter.mem_of_superset Filter.univ_mem ?_
    intro z _
    exact ⟨z,rfl⟩)

private theorem coordAtOne (D F : Type*) [TopologicalSpace D] [TopologicalSpace F]
    {M N : Type*} [Group M] [Group N] [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace D M] [ChartedSpace F N] (f : M → N) (h : f 1 = 1) :
    coordMap D F f (unitCoord D M) = unitCoord F N := by
  have he : (chartAt D (1 : M)).symm (unitCoord D M) = 1 :=
    (chartAt D (1 : M)).left_inv (mem_chart_source D (1 : M))
  unfold coordMap
  rw [he,h]
  rfl

private theorem coordCancel (D F : Type*) [TopologicalSpace D] [TopologicalSpace F]
    {M N : Type*} [Group M] [Group N] [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace D M] [ChartedSpace F N] (f : M → N)
    (hf : Continuous f) (h : f 1 = 1) :
    ∀ᶠ z in 𝓝 (unitCoord D M), (chartAt F (1 : N)).symm (coordMap D F f z) =
      f ((chartAt D (1 : M)).symm z) := by
  let e := chartAt D (1 : M)
  have hm : (1 : M) ∈ e.source := mem_chart_source D (1 : M)
  have he : e.symm (unitCoord D M) = 1 := e.left_inv hm
  have hc : ContinuousAt e.symm (unitCoord D M) := e.symm.continuousAt (e.map_source hm)
  have ht : Tendsto (fun z => f (e.symm z)) (𝓝 (unitCoord D M)) (𝓝 (1 : N)) := by
    have t := (hf.tendsto (e.symm (unitCoord D M))).comp hc.tendsto
    rw [he,h] at t
    exact t
  filter_upwards [ht.eventually ((chartAt F (1 : N)).open_source.mem_nhds
    (mem_chart_source F (1 : N)))] with z hz
  exact (chartAt F (1 : N)).left_inv hz

variable (X E : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace E G]
  [LieGroup 𝓘(ℂ,E) ∞ G]

private theorem complexConjugation (g : G) :
    ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ (fun y : G => g * y * g⁻¹) := by
  have a : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ (fun _ : G => g) := contMDiff_const
  have b : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ (fun y : G => y) := contMDiff_id
  exact (a.mul b).mul a.inv

private theorem realLeftTranslation (g : G) :
    ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (fun y : G => g * y) := by
  have a : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ (fun _ : G => g) := contMDiff_const
  have b : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ (fun y : G => y) := contMDiff_id
  have h := a.mul b
  intro y
  apply contMDiffAt_iff.mpr
  refine ⟨(h y).continuousAt,?_⟩
  exact ((smoothInCharts ℂ E E (fun z : G => g * z) y (h y)).restrict_scalars ℝ).contDiffWithinAt

variable (S : Subgroup G) [ChartedSpace X S] [LieGroup 𝓘(ℝ,X) ∞ S]

/-- Differentiating conjugation and inclusion in either order gives
identical real maps. The ambient adjoint differential is complex linear. -/
theorem adjoint_inclusion
    (hi : ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,E) ∞ S.subtype) (u : S) :
    ∃ D : E →L[ℂ] E,
      HasFDerivAt (coordMap E E (fun y : G => (u : G) * y * (u : G)⁻¹)) D
        (unitCoord E G) ∧
      ∀ x : X, D (differential X E S.subtype x) =
        differential X E S.subtype (realAd X u x) := by
  let a := fun y : S => u * y * u⁻¹
  let c := fun y : G => (u : G) * y * (u : G)⁻¹
  let t := unitCoord X S
  let j := differential X E S.subtype
  let D := fderiv ℂ (coordMap E E c) (unitCoord E G)
  have ha : a 1 = 1 := by simp only [a,mul_one,mul_inv_cancel]
  have hc : c 1 = 1 := by simp only [c,mul_one,mul_inv_cancel]
  have hd : HasFDerivAt (coordMap E E c) D (unitCoord E G) := by
    have h := smoothInCharts ℂ E E c 1 (complexConjugation E (u : G) 1)
    rw [hc] at h
    exact (h.differentiableAt (by decide)).hasFDerivAt
  have hj : HasFDerivAt (coordMap X E S.subtype) j t := by
    have h := smoothInCharts ℝ X E S.subtype 1 (hi 1)
    rw [map_one] at h
    exact (h.differentiableAt (by decide)).hasFDerivAt
  have hd' : HasFDerivAt (coordMap E E c) D (coordMap X E S.subtype t) := by
    rw [show coordMap X E S.subtype t = unitCoord E G from
      coordAtOne X E S.subtype (map_one S.subtype)]
    exact hd
  have hj' : HasFDerivAt (coordMap X E S.subtype) j (coordMap X X a t) := by
    rw [show coordMap X X a t = t from coordAtOne X X a ha]
    exact hj
  have he : (coordMap E E c ∘ coordMap X E S.subtype) =ᶠ[𝓝 t]
      (coordMap X E S.subtype ∘ coordMap X X a) := by
    filter_upwards [coordCancel X E S.subtype hi.continuous (map_one S.subtype),
      coordCancel X X a (conjugation_smooth X u).continuous ha] with z hz hy
    change chartAt E (1 : G) (c ((chartAt E (1 : G)).symm
      (coordMap X E S.subtype z))) = chartAt E (1 : G)
      (S.subtype ((chartAt X (1 : S)).symm (coordMap X X a z)))
    rw [hz,hy]
    rfl
  have hl := (hd'.restrictScalars ℝ).comp t hj
  have hr := hj'.comp t (realAd_hasFDerivAt X u)
  have eq := hl.unique (hr.congr_of_eventuallyEq he)
  refine ⟨D,hd,?_⟩
  intro x
  exact congrArg (fun L : X →L[ℝ] E => L x) eq

variable (W : Type*) [NormedAddCommGroup W] [NormedSpace ℝ W]
  [ChartedSpace W (G ⧸ S)]

/-- The orbit map based at g, in the source identity chart and the
preferred quotient chart at gS. -/
def orbitCoord (g : G) (z : E) : W :=
  chartAt W (QuotientGroup.mk g : G ⧸ S)
    (QuotientGroup.mk (g * (chartAt E (1 : G)).symm z) : G ⧸ S)

/-- In quotient tangent coordinates this is d(L_g ∘ π)₁ applied to
the imaginary part of the differential of the subgroup inclusion. -/
def quotientFrame (g : G) : X →L[ℝ] W :=
  (fderiv ℝ (orbitCoord E S W g) (unitCoord E G)).comp
    (((Complex.I • ContinuousLinearMap.id ℂ E).restrictScalars ℝ).comp
      (differential X E S.subtype))

private theorem orbitCoord_smooth
    (hπ : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,W) ∞ (QuotientGroup.mk : G → G ⧸ S)) (g : G) :
    ContDiffAt ℝ ∞ (orbitCoord E S W g) (unitCoord E G) := by
  have h := smoothInCharts ℝ E W (fun y : G => (QuotientGroup.mk (g * y) : G ⧸ S))
    1 ((hπ.comp (realLeftTranslation E g)) 1)
  rw [mul_one] at h
  exact h

private theorem coset_mul (g : G) (u : S) :
    (QuotientGroup.mk (g * (u : G)) : G ⧸ S) = QuotientGroup.mk g := by
  symm
  rw [QuotientGroup.eq,inv_mul_cancel_left]
  exact u.property

/-- The change of representative g ↦ gu changes the frame by Ad_u.
This holds on the entire compact subgroup, including all components. -/
theorem quotientFrame_mul
    (hi : ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,E) ∞ S.subtype)
    (hπ : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,W) ∞ (QuotientGroup.mk : G → G ⧸ S))
    (g : G) (u : S) (x : X) :
    quotientFrame X E S W (g * (u : G)) x =
      quotientFrame X E S W g (realAd X u x) := by
  let c := fun y : G => (u : G) * y * (u : G)⁻¹
  let t := unitCoord E G
  let j := differential X E S.subtype
  have hc : c 1 = 1 := by simp only [c,mul_one,mul_inv_cancel]
  obtain ⟨D,hD,hj⟩ := adjoint_inclusion X E S hi u
  have he : orbitCoord E S W (g * (u : G)) =ᶠ[𝓝 t]
      (orbitCoord E S W g ∘ coordMap E E c) := by
    filter_upwards [coordCancel E E c (complexConjugation E (u : G)).continuous hc]
      with z hz
    simp only [Function.comp_apply,orbitCoord,coset_mul S g u]
    rw [hz]
    have hm (y : G) : g * c y = (g * (u : G) * y) * ((u⁻¹ : S) : G) := by
      change g * ((u : G) * y * (u : G)⁻¹) = g * (u : G) * y * (u : G)⁻¹
      simp only [mul_assoc]
    rw [hm,coset_mul S _ u⁻¹]
  have hf : HasFDerivAt (orbitCoord E S W g)
      (fderiv ℝ (orbitCoord E S W g) t) (coordMap E E c t) := by
    rw [show coordMap E E c t = t from coordAtOne E E c hc]
    exact ((orbitCoord_smooth E S W hπ g).differentiableAt (by decide)).hasFDerivAt
  have hd := ((hf.comp t (hD.restrictScalars ℝ)).congr_of_eventuallyEq he).fderiv
  change fderiv ℝ (orbitCoord E S W (g * (u : G))) t (Complex.I • j x) =
    fderiv ℝ (orbitCoord E S W g) t (Complex.I • j (realAd X u x))
  rw [hd]
  change fderiv ℝ (orbitCoord E S W g) t (D (Complex.I • j x)) = _
  rw [map_smul,show D (j x) = j (realAd X u x) from hj x]

end ComplexFiberBundle.Analysis.HarmonicMaps.CompactRealFormMetricDescent

end


noncomputable section

open Filter Topology ChartedSpace
open scoped Manifold ContDiff
open NzLean.Algebra.RealFormDifferentialExtension

namespace ComplexFiberBundle.Analysis.HarmonicMaps.CompactRealFormMetricDescent

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2400000

/- Li–Sheng, arXiv:2602.13838v3, §5, near line 1986.
   Compute the differential of the quotient action in tangent charts.
   Local sections give smoothness of left translations, and the chain
   rule transports the frame at the identity coset to every coset. -/

section ChartDifferentials

variable (D F H : Type*) [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  {M N P : Type*} [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace P]
  [ChartedSpace D M] [ChartedSpace F N] [ChartedSpace H P]

/-- The real tangent map in the preferred charts at the two points. -/
def chartDifferential (f : M → N) (x : M) : D →L[ℝ] F :=
  fderiv ℝ (fun z : D => chartAt F (f x) (f ((chartAt D x).symm z)))
    (chartAt D x x)

private theorem chartDifferential_comp (f : M → N) (g : N → P) (x : M)
    (hf : ContMDiffAt 𝓘(ℝ,D) 𝓘(ℝ,F) ∞ f x)
    (hg : ContMDiffAt 𝓘(ℝ,F) 𝓘(ℝ,H) ∞ g (f x)) :
    chartDifferential D H (g ∘ f) x =
      (chartDifferential F H g (f x)).comp (chartDifferential D F f x) := by
  let d := chartAt D x
  let e := chartAt F (f x)
  let p := chartAt H (g (f x))
  let A := fun z : D => e (f (d.symm z))
  let B := fun z : F => p (g (e.symm z))
  have hx : x ∈ d.source := mem_chart_source D x
  have hy : f x ∈ e.source := mem_chart_source F (f x)
  have hA : HasFDerivAt A (chartDifferential D F f x) (d x) :=
    ((smoothInCharts ℝ D F f x hf).differentiableAt (by decide)).hasFDerivAt
  have hAx : A (d x) = e (f x) := by
    unfold A
    rw [d.left_inv hx]
  have hB : HasFDerivAt B (chartDifferential F H g (f x)) (A (d x)) := by
    rw [hAx]
    exact ((smoothInCharts ℝ F H g (f x) hg).differentiableAt (by decide)).hasFDerivAt
  have ht : Tendsto (fun z : D => f (d.symm z)) (𝓝 (d x)) (𝓝 (f x)) := by
    have t := (hf.continuousAt.tendsto)
    have s := (d.symm.continuousAt (d.map_source hx)).tendsto
    rw [d.left_inv hx] at s
    exact t.comp s
  have he : (fun z : D => p (g (f (d.symm z)))) =ᶠ[𝓝 (d x)] B ∘ A := by
    filter_upwards [ht.eventually (e.open_source.mem_nhds hy)] with z hz
    change p (g (f (d.symm z))) = p (g (e.symm (e (f (d.symm z)))))
    rw [e.left_inv hz]
  exact ((hB.comp (d x) hA).congr_of_eventuallyEq he).fderiv

private theorem chartDifferential_id (x : M) :
    chartDifferential D D (id : M → M) x = ContinuousLinearMap.id ℝ D := by
  let d := chartAt D x
  have hx : x ∈ d.source := mem_chart_source D x
  have hd : HasFDerivAt (fun z : D => d (d.symm z))
      (ContinuousLinearMap.id ℝ D) (d x) := by
    apply (hasFDerivAt_id (𝕜 := ℝ) (d x)).congr_of_eventuallyEq
    filter_upwards [d.open_target.mem_nhds (d.map_source hx)] with z hz
    exact d.right_inv hz
  exact hd.fderiv

end ChartDifferentials

variable (X E : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace E G]
  [LieGroup 𝓘(ℂ,E) ∞ G]
  (S : Subgroup G) [ChartedSpace X S]
  (W : Type*) [NormedAddCommGroup W] [NormedSpace ℝ W]
  [ChartedSpace W (G ⧸ S)]

/-- Local smooth right inverses of the actual coset projection. -/
def SmoothQuotientSections : Prop :=
  ∀ q : G ⧸ S, ∃ s : G ⧸ S → G,
    ContMDiffAt 𝓘(ℝ,W) 𝓘(ℝ,E) ∞ s q ∧
    ∀ᶠ z in 𝓝 q, (QuotientGroup.mk (s z) : G ⧸ S) = z

theorem quotientLeft_smooth
    (hπ : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,W) ∞ (QuotientGroup.mk : G → G ⧸ S))
    (hs : SmoothQuotientSections E S W) (a : G) :
    ContMDiff 𝓘(ℝ,W) 𝓘(ℝ,W) ∞ (fun q : G ⧸ S => a • q) := by
  intro q
  obtain ⟨s,hd,he⟩ := hs q
  have h := ((hπ.comp (realLeftTranslation E a)) (s q)).comp q hd
  apply h.congr_of_eventuallyEq
  filter_upwards [he] with y hy
  exact congrArg (fun z : G ⧸ S => a • z) hy.symm

/-- The inverse translation supplies the inverse tangent map. -/
theorem quotientLeft_bijective
    (hπ : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,W) ∞ (QuotientGroup.mk : G → G ⧸ S))
    (hs : SmoothQuotientSections E S W) (a : G) (q : G ⧸ S) :
    Function.Bijective (chartDifferential W W (fun z : G ⧸ S => a • z) q) := by
  let L := fun (b : G) (z : G ⧸ S) => b • z
  have hL (b : G) : ContMDiff 𝓘(ℝ,W) 𝓘(ℝ,W) ∞ (L b) :=
    quotientLeft_smooth E S W hπ hs b
  have hinv (b : G) (z : G ⧸ S) :
      Function.LeftInverse (chartDifferential W W (L b⁻¹) (b • z))
        (chartDifferential W W (L b) z) := by
    have hc := chartDifferential_comp W W W (L b) (L b⁻¹) z
      (hL b z) (hL b⁻¹ (L b z))
    have he : L b⁻¹ ∘ L b = id := funext fun y => inv_smul_smul b y
    rw [he,chartDifferential_id] at hc
    intro v
    exact congrArg (fun A : W →L[ℝ] W => A v) hc.symm
  refine ⟨(hinv a q).injective,?_⟩
  have hr := hinv a⁻¹ (a • q)
  rw [inv_inv,inv_smul_smul] at hr
  exact hr.surjective

private theorem quotientFrame_chart (g : G) (x : X) :
    quotientFrame X E S W g x =
      chartDifferential E W (fun y : G => (QuotientGroup.mk (g * y) : G ⧸ S))
        1 (Complex.I • differential X E S.subtype x) := by
  unfold chartDifferential
  simp only [mul_one] <;> rfl

/-- The actual tangent action carries J_g to J_(ag). -/
theorem quotientFrame_translate
    (hπ : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,W) ∞ (QuotientGroup.mk : G → G ⧸ S))
    (hs : SmoothQuotientSections E S W) (a g : G) (x : X) :
    chartDifferential W W (fun q : G ⧸ S => a • q) (QuotientGroup.mk g)
      (quotientFrame X E S W g x) = quotientFrame X E S W (a * g) x := by
  let f := fun y : G => (QuotientGroup.mk (g * y) : G ⧸ S)
  let L := fun q : G ⧸ S => a • q
  have hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,W) ∞ f := hπ.comp (realLeftTranslation E g)
  have hL : ContMDiff 𝓘(ℝ,W) 𝓘(ℝ,W) ∞ L := quotientLeft_smooth E S W hπ hs a
  have hd := chartDifferential_comp E W W f L 1 (hf 1) (hL (f 1))
  have he : L ∘ f = fun y : G => (QuotientGroup.mk (a * g * y) : G ⧸ S) := by
    funext y
    change (QuotientGroup.mk (a * (g * y)) : G ⧸ S) = QuotientGroup.mk (a * g * y)
    rw [mul_assoc]
  have h₁ : f 1 = QuotientGroup.mk g := by
    unfold f
    rw [mul_one]
  rw [he,h₁] at hd
  rw [quotientFrame_chart,quotientFrame_chart,hd] <;> rfl

/-- The frame is an isomorphism everywhere once it is an isomorphism at
   the identity coset. This reduction uses no connectedness assumption. -/
theorem quotientFrame_bijective_of_base
    (hπ : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,W) ∞ (QuotientGroup.mk : G → G ⧸ S))
    (hs : SmoothQuotientSections E S W)
    (h₁ : Function.Bijective (quotientFrame X E S W (1 : G))) (g : G) :
    Function.Bijective (quotientFrame X E S W g) := by
  let T := chartDifferential W W (fun q : G ⧸ S => g • q)
    (QuotientGroup.mk (1 : G))
  have hT : Function.Bijective T :=
    quotientLeft_bijective E S W hπ hs g (QuotientGroup.mk (1 : G))
  have he : ⇑(quotientFrame X E S W g) = T ∘ quotientFrame X E S W (1 : G) := by
    funext x
    have h := quotientFrame_translate X E S W hπ hs g 1 x
    rw [mul_one] at h
    exact h.symm
  rw [he]
  exact hT.comp h₁

/- Li–Sheng, §5, near line 1986. The real splitting gives a local
   coordinate system in which the subgroup has zero second coordinate.
   This proves the required tangent-space assertion directly, including
   when the subgroup has dimension zero. -/

variable [FiniteDimensional ℝ X]

private theorem tangent_of_subgroup_germ
    (hi : ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,E) ∞ S.subtype)
    (hsplit : Function.Bijective (fun z : X × X =>
      differential X E S.subtype z.1 + Complex.I • differential X E S.subtype z.2))
    (f : E → G) (h₁ : f (unitCoord E G) = 1)
    (hc : ContinuousAt f (unitCoord E G))
    (hm : ∀ᶠ z in 𝓝 (unitCoord E G), f z ∈ S)
    (D : E →L[ℝ] E)
    (hd : HasFDerivAt (fun z => chartAt E (1 : G) (f z)) D (unitCoord E G))
    (v : E) : ∃ x : X, differential X E S.subtype x = D v := by
  classical
  letI := FiniteDimensional.complete ℝ X
  let j := differential X E S.subtype
  let J := ((Complex.I • ContinuousLinearMap.id ℂ E).restrictScalars ℝ).comp j
  let A := ContinuousLinearMap.fst ℝ X X
  let B := ContinuousLinearMap.snd ℝ X X
  let L := j.comp A + J.comp B
  let T : (X × X) ≃L[ℝ] E :=
    (LinearEquiv.ofBijective L.toLinearMap hsplit).toContinuousLinearEquiv
  let p : X × X := (unitCoord X S,0)
  let t := unitCoord E G
  let F := fun z : X × X => coordMap X E S.subtype z.1 + J z.2
  have hi' : ContDiffAt ℝ ∞ (coordMap X E S.subtype) (unitCoord X S) := by
    have h := smoothInCharts ℝ X E S.subtype 1 (hi 1)
    rw [map_one] at h
    exact h
  have hj : HasFDerivAt (coordMap X E S.subtype) j (unitCoord X S) :=
    (hi'.differentiableAt (by decide)).hasFDerivAt
  have hF : ContDiffAt ℝ ∞ F p :=
    (hi'.comp p A.contDiff.contDiffAt).add (J.comp B).contDiff.contDiffAt
  have hD : HasFDerivAt F (T : (X × X) →L[ℝ] E) p := by
    have hjp : HasFDerivAt (coordMap X E S.subtype) j (A p) := hj
    have ha : HasFDerivAt (coordMap X E S.subtype ∘ A) (j.comp A) p :=
      hjp.comp p A.hasFDerivAt
    have hb : HasFDerivAt (J.comp B) (J.comp B) p := (J.comp B).hasFDerivAt
    have hsum := ha.add hb
    exact hsum
  have h0 : F p = t := by
    change coordMap X E S.subtype (unitCoord X S) + J 0 = unitCoord E G
    rw [map_zero,add_zero,coordAtOne X E S.subtype (map_one S.subtype)]
  have ht := hF.hasStrictFDerivAt hD (by decide)
  let R := ht.localInverse F T p
  have hR : HasFDerivAt R (T.symm : E →L[ℝ] (X × X)) t := by
    have h := ht.to_localInverse.hasFDerivAt
    rw [h0] at h
    exact h
  let k : E → S := fun z => if h : f z ∈ S then ⟨f z,h⟩ else 1
  have hk : ∀ᶠ z in 𝓝 t, (k z : G) = f z := by
    filter_upwards [hm] with z hz
    simp only [k,dif_pos hz]
  have hk₁ : Tendsto k (𝓝 t) (𝓝 (1 : S)) := by
    apply tendsto_subtype_rng.mpr
    have h := hc.tendsto
    rw [h₁] at h
    apply h.congr'
    filter_upwards [hk] with z hz
    exact hz.symm
  let e := chartAt X (1 : S)
  have he : (1 : S) ∈ e.source := mem_chart_source X (1 : S)
  have hkp : Tendsto (fun z => (e (k z),(0 : X))) (𝓝 t) (𝓝 p) :=
    ((e.continuousAt he).tendsto.comp hk₁).prodMk_nhds tendsto_const_nhds
  have hleft : ∀ᶠ z in 𝓝 p, R (F z) = z := ht.eventually_left_inverse
  have hzero : (fun _ : E => (0 : X)) =ᶠ[𝓝 t]
      (fun z => B (R (chartAt E (1 : G) (f z)))) := by
    filter_upwards [hk,hk₁.eventually (e.open_source.mem_nhds he),
      hkp.eventually hleft] with z hz hz' hl
    have hval : F (e (k z),0) = chartAt E (1 : G) (f z) := by
      change chartAt E (1 : G) (S.subtype (e.symm (e (k z)))) + J 0 = _
      rw [map_zero,add_zero,e.left_inv hz']
      exact congrArg (chartAt E (1 : G)) hz
    rw [← hval,hl]
    rfl
  have hR' : HasFDerivAt R (T.symm : E →L[ℝ] (X × X))
      (chartAt E (1 : G) (f t)) := by
    rw [show f t = 1 from h₁]
    exact hR
  have hcomp := B.hasFDerivAt.comp t (hR'.comp t hd)
  have huniq := (hcomp.congr_of_eventuallyEq hzero).unique
    (hasFDerivAt_const (𝕜 := ℝ) (0 : X) t)
  have hz : (T.symm (D v)).2 = 0 :=
    congrArg (fun M : E →L[ℝ] X => M v) huniq
  refine ⟨(T.symm (D v)).1,?_⟩
  have hv := T.apply_symm_apply (D v)
  change j (T.symm (D v)).1 + J (T.symm (D v)).2 = D v at hv
  rw [hz,map_zero,add_zero] at hv
  exact hv

/-- A smooth map fixing the identity and preserving the coset of each
point has the identity differential modulo the subgroup tangent space.
We only need the assertion on the kernel of its differential. -/
private theorem vertical_of_coset_correction [IsTopologicalGroup G]
    (hi : ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,E) ∞ S.subtype)
    (hsplit : Function.Bijective (fun z : X × X =>
      differential X E S.subtype z.1 + Complex.I • differential X E S.subtype z.2))
    (F : G → G) (h₁ : F 1 = 1)
    (hF : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ F 1)
    (he : ∀ᶠ y in 𝓝 (1 : G), (QuotientGroup.mk (F y) : G ⧸ S) = QuotientGroup.mk y)
    (v : E) (hv : chartDifferential E E F 1 v = 0) :
    ∃ x : X, differential X E S.subtype x = v := by
  let e := chartAt E (1 : G)
  let t := unitCoord E G
  let D := chartDifferential E E F 1
  let C := fun z : E × E => e ((e.symm z.1)⁻¹ * e.symm z.2)
  let H := fderiv ℝ C (t,t)
  have hmem : (1 : G) ∈ e.source := mem_chart_source E (1 : G)
  have het : e.symm t = 1 := e.left_inv hmem
  have hlim : Tendsto e.symm (𝓝 t) (𝓝 (1 : G)) := by
    have h := (e.symm.continuousAt (e.map_source hmem)).tendsto
    rw [e.left_inv hmem] at h
    exact h
  have hflim : Tendsto (fun z => F (e.symm z)) (𝓝 t) (𝓝 (1 : G)) := by
    have h := hF.continuousAt.tendsto
    rw [h₁] at h
    exact h.comp hlim
  have hC : HasFDerivAt C H (t,t) := by
    have a : ContMDiff ((𝓘(ℂ,E)).prod (𝓘(ℂ,E))) 𝓘(ℂ,E) ∞
        (fun p : G × G => p.1) := contMDiff_fst
    have b : ContMDiff ((𝓘(ℂ,E)).prod (𝓘(ℂ,E))) 𝓘(ℂ,E) ∞
        (fun p : G × G => p.2) := contMDiff_snd
    have h := (a.inv.mul b) ((1 : G),(1 : G))
    rw [contMDiffAt_iff] at h
    have d := h.2.contDiffAt (by
      refine Filter.mem_of_superset Filter.univ_mem ?_
      intro z _
      exact ⟨⟨z.1,z.2⟩,rfl⟩)
    change ContDiffAt ℂ ∞ (fun z : E × E => chartAt E ((1 : G)⁻¹ * 1)
      ((e.symm z.1)⁻¹ * e.symm z.2)) (t,t) at d
    rw [inv_one,one_mul] at d
    exact ((d.restrict_scalars ℝ).differentiableAt (by decide)).hasFDerivAt
  have hD : HasFDerivAt (coordMap E E F) D t := by
    have h := smoothInCharts ℝ E E F 1 hF
    rw [h₁] at h
    unfold D chartDifferential
    rw [h₁]
    exact (h.differentiableAt (by decide)).hasFDerivAt
  have hbase : HasFDerivAt (id : E → E)
      (H.comp ((0 : E →L[ℝ] E).prod (ContinuousLinearMap.id ℝ E))) t := by
    have hconst : HasFDerivAt (fun _ : E => t) (0 : E →L[ℝ] E) t :=
      hasFDerivAt_const _ _
    apply (hC.comp t (hconst.prodMk (hasFDerivAt_id (𝕜 := ℝ) t))).congr_of_eventuallyEq
    filter_upwards [e.open_target.mem_nhds (e.map_source hmem)] with z hz
    change z = e ((e.symm t)⁻¹ * e.symm z)
    rw [het,inv_one,one_mul,e.right_inv hz]
  have hHv : H (0,v) = v := congrArg (fun A : E →L[ℝ] E => A v)
    (hbase.unique (hasFDerivAt_id (𝕜 := ℝ) t))
  let f := fun z : E => (F (e.symm z))⁻¹ * e.symm z
  have hf₁ : f t = 1 := by
    unfold f
    rw [het,h₁,inv_mul_cancel]
  have hfc : ContinuousAt f t := by
    change Tendsto f (𝓝 t) (𝓝 (f t))
    rw [hf₁]
    have h := hflim.inv.mul hlim
    rw [inv_one,one_mul] at h
    exact h
  have hfm : ∀ᶠ z in 𝓝 t, f z ∈ S := by
    filter_upwards [hlim.eventually he] with z hz
    exact QuotientGroup.eq.mp hz
  let P := fun z : E => (coordMap E E F z,z)
  have hP : HasFDerivAt P (D.prod (ContinuousLinearMap.id ℝ E)) t :=
    hD.prodMk (hasFDerivAt_id (𝕜 := ℝ) t)
  have hC' : HasFDerivAt C H (P t) := by
    unfold P
    rw [show coordMap E E F t = t from coordAtOne E E F h₁]
    exact hC
  have hfd : HasFDerivAt (fun z => e (f z))
      (H.comp (D.prod (ContinuousLinearMap.id ℝ E))) t := by
    apply (hC'.comp t hP).congr_of_eventuallyEq
    filter_upwards [hflim.eventually (e.open_source.mem_nhds hmem)] with z hz
    change e ((F (e.symm z))⁻¹ * e.symm z) =
      e ((e.symm (e (F (e.symm z))))⁻¹ * e.symm z)
    rw [e.left_inv hz]
  obtain ⟨x,hx⟩ := tangent_of_subgroup_germ X E S hi hsplit f hf₁ hfc hfm _ hfd v
  refine ⟨x,?_⟩
  change differential X E S.subtype x = H (D v,v) at hx
  rw [show D v = 0 from hv,hHv] at hx
  exact hx

/-- The real splitting and smooth quotient sections imply bijectivity
of every frame. The kernel of the projection is derived using the
section correction, without a dimension assumption on the quotient. -/
theorem quotientFrame_bijective [IsTopologicalGroup G]
    (hi : ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,E) ∞ S.subtype)
    (hsplit : Function.Bijective (fun z : X × X =>
      differential X E S.subtype z.1 + Complex.I • differential X E S.subtype z.2))
    (hπ : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,W) ∞ (QuotientGroup.mk : G → G ⧸ S))
    (hs : SmoothQuotientSections E S W) (g : G) :
    Function.Bijective (quotientFrame X E S W g) := by
  apply quotientFrame_bijective_of_base X E S W hπ hs _ g
  let π := (QuotientGroup.mk : G → G ⧸ S)
  let o := π 1
  let D := chartDifferential E W π 1
  let j := differential X E S.subtype
  obtain ⟨s,hd,he⟩ := hs o
  have ha : (s o)⁻¹ ∈ S := by
    have h : π (s o) = π 1 := he.self_of_nhds
    have h' := QuotientGroup.eq.mp h
    rw [mul_one] at h'
    exact h'
  let u : S := ⟨(s o)⁻¹,ha⟩
  let r := fun q : G ⧸ S => s q * (u : G)
  have hr₁ : r o = 1 := mul_inv_cancel (s o)
  have hre : ∀ᶠ q in 𝓝 o, π (r q) = q := by
    filter_upwards [he] with q hq
    exact (coset_mul S (s q) u).trans hq
  have hr : ContMDiffAt 𝓘(ℝ,W) 𝓘(ℝ,E) ∞ r o := by
    have a : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ (fun y : G => y) := contMDiff_id
    have b : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ (fun _ : G => (u : G)) := contMDiff_const
    have h := (a.mul b) (s o)
    have h' : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (fun y : G => y * (u : G)) (s o) := by
      apply contMDiffAt_iff.mpr
      refine ⟨h.continuousAt,?_⟩
      exact ((smoothInCharts ℂ E E (fun y : G => y * (u : G)) (s o) h).restrict_scalars ℝ).contDiffWithinAt
    exact h'.comp o hd
  have hsur : Function.Surjective D := by
    have hc := chartDifferential_comp W E W r π o hr (hπ (r o))
    have hid : chartDifferential W W (π ∘ r) o = ContinuousLinearMap.id ℝ W := by
      let c := chartAt W o
      have hm : o ∈ c.source := mem_chart_source W o
      have ht : Tendsto c.symm (𝓝 (c o)) (𝓝 o) := by
        have h := (c.symm.continuousAt (c.map_source hm)).tendsto
        rw [c.left_inv hm] at h
        exact h
      have hd' : HasFDerivAt (fun z => c (π (r (c.symm z))))
          (ContinuousLinearMap.id ℝ W) (c o) := by
        apply (hasFDerivAt_id (𝕜 := ℝ) (c o)).congr_of_eventuallyEq
        filter_upwards [ht.eventually hre,c.open_target.mem_nhds (c.map_source hm)] with z hz hz'
        change c (π (r (c.symm z))) = z
        rw [hz,c.right_inv hz']
      unfold chartDifferential
      rw [show (π ∘ r) o = o from hre.self_of_nhds]
      exact hd'.fderiv
    rw [hid,hr₁] at hc
    intro w
    exact ⟨chartDifferential W E r o w,congrArg (fun A : W →L[ℝ] W => A w) hc.symm⟩
  have hkill (x : X) : D (j x) = 0 := by
    have hc := chartDifferential_comp X E W S.subtype π 1 (hi 1) (hπ (S.subtype 1))
    have heq : π ∘ S.subtype = fun _ : S => o := by
      funext k
      change π (k : G) = π 1
      have h := coset_mul S 1 k
      rw [one_mul] at h
      exact h
    have hz : chartDifferential X W (π ∘ S.subtype) 1 = 0 := by
      rw [heq]
      exact (hasFDerivAt_const (𝕜 := ℝ) (chartAt W o o) (unitCoord X S)).fderiv
    rw [hz,map_one] at hc
    have hj : chartDifferential X E S.subtype 1 = j := by
      unfold chartDifferential
      rw [map_one]
      rfl
    rw [hj] at hc
    exact congrArg (fun A : X →L[ℝ] W => A x) hc.symm
  have hker (v : E) (hv : D v = 0) : ∃ x : X, j x = v := by
    have hf : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (r ∘ π) 1 := hr.comp 1 (hπ 1)
    have he' : ∀ᶠ y in 𝓝 (1 : G), π ((r ∘ π) y) = π y :=
      (hπ.continuous.tendsto 1).eventually hre
    apply vertical_of_coset_correction X E S hi hsplit (r ∘ π) hr₁ hf he' v
    rw [chartDifferential_comp E W E π r 1 (hπ 1) hr]
    change chartDifferential W E r o (D v) = 0
    rw [hv,map_zero]
  have hJ (x : X) : quotientFrame X E S W (1 : G) x = D (Complex.I • j x) := by
    rw [quotientFrame_chart]
    simp only [one_mul] <;> rfl
  have hzero (x : X) (hx : quotientFrame X E S W (1 : G) x = 0) : x = 0 := by
    rw [hJ] at hx
    obtain ⟨y,hy⟩ := hker _ hx
    have hp : (y,(0 : X)) = (0,x) := by
      apply hsplit.1
      change j y + Complex.I • j 0 = j 0 + Complex.I • j x
      rw [map_zero,smul_zero,add_zero,zero_add,hy]
    exact congrArg Prod.snd hp.symm
  constructor
  · intro x y hxy
    apply sub_eq_zero.mp
    apply hzero
    rw [map_sub,hxy,sub_self]
  · intro w
    obtain ⟨v,hv⟩ := hsur w
    obtain ⟨⟨x,y⟩,hxy⟩ := hsplit.2 v
    change j x + Complex.I • j y = v at hxy
    refine ⟨y,?_⟩
    rw [hJ,← hv,← hxy,map_add,hkill,zero_add]

end ComplexFiberBundle.Analysis.HarmonicMaps.CompactRealFormMetricDescent

end


noncomputable section

open Filter Topology ChartedSpace IsManifold
open scoped Manifold ContDiff
open NzLean.Algebra.RealFormDifferentialExtension

namespace ComplexFiberBundle.Analysis.HarmonicMaps.CompactRealFormMetricDescent

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2400000

/- Li–Sheng, §5, near line 1986. Express the moving frame associated
   to a local section in one fixed quotient chart. Its smoothness follows
   by taking a partial derivative of the smooth orbit map. -/

variable (X E : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace E G]
  [LieGroup 𝓘(ℂ,E) ∞ G]

private theorem realMul_smooth :
    ContMDiff ((𝓘(ℝ,E)).prod (𝓘(ℝ,E))) 𝓘(ℝ,E) ∞
      (fun p : G × G => p.1 * p.2) := by
  have a : ContMDiff ((𝓘(ℂ,E)).prod (𝓘(ℂ,E))) 𝓘(ℂ,E) ∞
      (fun p : G × G => p.1) := contMDiff_fst
  have b : ContMDiff ((𝓘(ℂ,E)).prod (𝓘(ℂ,E))) 𝓘(ℂ,E) ∞
      (fun p : G × G => p.2) := contMDiff_snd
  intro p
  have h := (a.mul b) p
  apply contMDiffAt_iff.mpr
  refine ⟨h.continuousAt,?_⟩
  rw [contMDiffAt_iff] at h
  have d := h.2.contDiffAt (by
    refine Filter.mem_of_superset Filter.univ_mem ?_
    intro z _
    exact ⟨⟨z.1,z.2⟩,rfl⟩)
  exact (d.restrict_scalars ℝ).contDiffWithinAt

variable (S : Subgroup G) [ChartedSpace X S]
  (W : Type*) [NormedAddCommGroup W] [NormedSpace ℝ W]
  [ChartedSpace W (G ⧸ S)]

private theorem sectionOrbit_smooth
    (hπ : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,W) ∞ (QuotientGroup.mk : G → G ⧸ S))
    (q : G ⧸ S) (s : G ⧸ S → G)
    (hd : ContMDiffAt 𝓘(ℝ,W) 𝓘(ℝ,E) ∞ s q)
    (he : (QuotientGroup.mk (s q) : G ⧸ S) = q) :
    ContDiffAt ℝ ∞ (fun z : W × E => chartAt W q
      (QuotientGroup.mk (s ((chartAt W q).symm z.1) *
        (chartAt E (1 : G)).symm z.2) : G ⧸ S))
      (chartAt W q q,unitCoord E G) := by
  have a : ContMDiff ((𝓘(ℝ,W)).prod (𝓘(ℝ,E))) 𝓘(ℝ,W) ∞
      (fun p : (G ⧸ S) × G => p.1) := contMDiff_fst
  have b : ContMDiff ((𝓘(ℝ,W)).prod (𝓘(ℝ,E))) 𝓘(ℝ,E) ∞
      (fun p : (G ⧸ S) × G => p.2) := contMDiff_snd
  have hp : ContMDiffAt ((𝓘(ℝ,W)).prod (𝓘(ℝ,E)))
      ((𝓘(ℝ,E)).prod (𝓘(ℝ,E))) ∞
      (fun p : (G ⧸ S) × G => (s p.1,p.2)) (q,1) :=
    (hd.comp (q,(1 : G)) (a (q,1))).prodMk (b (q,1))
  have hm : ContMDiffAt ((𝓘(ℝ,W)).prod (𝓘(ℝ,E))) 𝓘(ℝ,E) ∞
      (fun p : (G ⧸ S) × G => s p.1 * p.2) (q,1) :=
    (realMul_smooth E (s q,1)).comp (q,(1 : G)) hp
  have h : ContMDiffAt ((𝓘(ℝ,W)).prod (𝓘(ℝ,E))) 𝓘(ℝ,W) ∞
      (fun p : (G ⧸ S) × G => (QuotientGroup.mk (s p.1 * p.2) : G ⧸ S))
      (q,1) := (hπ (s q * 1)).comp (q,(1 : G)) hm
  rw [contMDiffAt_iff] at h
  have d := h.2.contDiffAt (by
    refine Filter.mem_of_superset Filter.univ_mem ?_
    intro z _
    exact ⟨⟨z.1,z.2⟩,rfl⟩)
  change ContDiffAt ℝ ∞ (fun z : W × E =>
    chartAt W (QuotientGroup.mk (s q * 1) : G ⧸ S)
      (QuotientGroup.mk (s ((chartAt W q).symm z.1) *
        (chartAt E (1 : G)).symm z.2) : G ⧸ S))
      (chartAt W q q,unitCoord E G) at d
  rw [mul_one,he] at d
  exact d

/-- In the fixed chart at q, the columns of the frame J associated to
   a smooth local section vary smoothly. The chart differential converts
   the preferred tangent coordinates at each nearby point into this
   single chart, so no regularity of the choice of preferred charts is used. -/
theorem quotientFrame_in_chart [IsManifold 𝓘(ℝ,W) ∞ (G ⧸ S)]
    (hπ : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,W) ∞ (QuotientGroup.mk : G → G ⧸ S))
    (q : G ⧸ S) (s : G ⧸ S → G)
    (hd : ContMDiffAt 𝓘(ℝ,W) 𝓘(ℝ,E) ∞ s q)
    (he : ∀ᶠ p in 𝓝 q, (QuotientGroup.mk (s p) : G ⧸ S) = p) :
    let c := chartAt W q
    ContDiffAt ℝ ∞ (fun z : W =>
      (chartDifferential W W (fun p : G ⧸ S => c p) (c.symm z)).comp
        (quotientFrame X E S W (s (c.symm z)))) (c q) := by
  let c := chartAt W q
  let π := (QuotientGroup.mk : G → G ⧸ S)
  let r := fun z : W => s (c.symm z)
  let t := unitCoord E G
  let F := fun (z : W) (y : E) => c (π (r z * (chartAt E (1 : G)).symm y))
  let J := ((Complex.I • ContinuousLinearMap.id ℂ E).restrictScalars ℝ).comp
    (differential X E S.subtype)
  have hF : ContDiffAt ℝ ∞ (Function.uncurry F) (c q,t) :=
    sectionOrbit_smooth E S W hπ q s hd he.self_of_nhds
  have hD : ContDiffAt ℝ ∞ (fun z : W => fderiv ℝ (F z) t) (c q) := by
    apply ContDiffAt.fderiv (f := F) (g := fun _ : W => t)
    · exact hF
    · apply contDiffAt_const
    · decide
  have hJ : ContDiffAt ℝ ∞ (fun _ : W => J) (c q) := contDiffAt_const
  have hframe : ContDiffAt ℝ ∞ (fun z : W => (fderiv ℝ (F z) t).comp J) (c q) :=
    hD.clm_comp hJ
  have hq : q ∈ c.source := mem_chart_source W q
  have ht : Tendsto c.symm (𝓝 (c q)) (𝓝 q) := by
    have h := (c.symm.continuousAt (c.map_source hq)).tendsto
    rw [c.left_inv hq] at h
    exact h
  have hc : ContMDiffOn 𝓘(ℝ,W) 𝓘(ℝ,W) ∞ c c.source := contMDiffOn_chart
  apply hframe.congr_of_eventuallyEq
  filter_upwards [ht.eventually he,ht.eventually (c.open_source.mem_nhds hq)] with z hz hm
  have hr : π (r z) = c.symm z := hz
  let f := fun y : G => π (r z * y)
  have hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,W) ∞ f := hπ.comp (realLeftTranslation E (r z))
  have h₁ : f 1 = c.symm z := by
    unfold f
    rw [mul_one,hr]
  have hcz : ContMDiffAt 𝓘(ℝ,W) 𝓘(ℝ,W) ∞ (fun p : G ⧸ S => c p) (f 1) := by
    rw [h₁]
    exact hc.contMDiffAt (c.open_source.mem_nhds hm)
  have hcomp := chartDifferential_comp E W W f (fun p : G ⧸ S => c p) 1 (hf 1) hcz
  rw [h₁] at hcomp
  apply ContinuousLinearMap.ext
  intro x
  change chartDifferential W W (fun p : G ⧸ S => c p) (c.symm z)
    (quotientFrame X E S W (r z) x) = fderiv ℝ (F z) t (J x)
  rw [quotientFrame_chart]
  exact congrArg (fun L : E →L[ℝ] W => L (J x)) hcomp.symm

end ComplexFiberBundle.Analysis.HarmonicMaps.CompactRealFormMetricDescent

end


noncomputable section

open Filter Topology ChartedSpace IsManifold MeasureTheory
open scoped Manifold ContDiff
open NzLean.Algebra.RealFormDifferentialExtension

namespace ComplexFiberBundle.Analysis.HarmonicMaps.CompactRealFormMetricDescent

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2400000

/- Li–Sheng, arXiv:2602.13838v3, §5, near line 1986.
   A tangent vector at p is represented in the preferred chart at p.
   To test smoothness of the metric we pull it back by the inverse of
   one fixed chart. This gives the usual smooth metric coefficients. -/

section MetricCoordinates

variable (W : Type*) [NormedAddCommGroup W] [NormedSpace ℝ W]
  {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace W M] [ChartedSpace W N]

/-- A smooth positive definite symmetric tensor in tangent coordinates.
The last condition tests its coefficients on constant coordinate vectors
in each chart, using the tangent map of the inverse chart. -/
def IsSmoothRiemannianMetric (h : M → W →L[ℝ] W →L[ℝ] ℝ) : Prop :=
  (∀ (p : M) (v w : W), h p v w = h p w v) ∧
  (∀ (p : M) (v : W), v ≠ 0 → 0 < h p v v) ∧
  ∀ p : M, let c := chartAt W p
    ∀ v w : W, ContDiffAt ℝ ∞ (fun z : W =>
      h (c.symm z)
        (chartDifferential W W (fun y : W => c.symm y) z v)
        (chartDifferential W W (fun y : W => c.symm y) z w)) (c p)

private theorem differential_leftInverse (f : M → N) (g : N → M) (p : M)
    (hf : ContMDiffAt 𝓘(ℝ,W) 𝓘(ℝ,W) ∞ f p)
    (hg : ContMDiffAt 𝓘(ℝ,W) 𝓘(ℝ,W) ∞ g (f p))
    (he : ∀ᶠ y in 𝓝 p, g (f y) = y) :
    Function.LeftInverse (chartDifferential W W g (f p))
      (chartDifferential W W f p) := by
  let c := chartAt W p
  have hp : p ∈ c.source := mem_chart_source W p
  have ht : Tendsto c.symm (𝓝 (c p)) (𝓝 p) := by
    have h := (c.symm.continuousAt (c.map_source hp)).tendsto
    rw [c.left_inv hp] at h
    exact h
  have hd : HasFDerivAt (fun z => c (g (f (c.symm z))))
      (ContinuousLinearMap.id ℝ W) (c p) := by
    apply (hasFDerivAt_id (𝕜 := ℝ) (c p)).congr_of_eventuallyEq
    filter_upwards [ht.eventually he,c.open_target.mem_nhds (c.map_source hp)] with z hz hz'
    change c (g (f (c.symm z))) = z
    rw [hz,c.right_inv hz']
  have hid : chartDifferential W W (g ∘ f) p = ContinuousLinearMap.id ℝ W := by
    unfold chartDifferential
    rw [show (g ∘ f) p = p from he.self_of_nhds]
    exact hd.fderiv
  have hc := chartDifferential_comp W W W f g p hf hg
  rw [hid] at hc
  intro v
  exact congrArg (fun A : W →L[ℝ] W => A v) hc.symm

private theorem chart_tangent_maps [IsManifold 𝓘(ℝ,W) ∞ M]
    (p : M) (z : W) (hz : z ∈ (chartAt W p).target) :
    let c := chartAt W p
    let T := chartDifferential W W (fun y : M => c y) (c.symm z)
    let U := chartDifferential W W (fun y : W => c.symm y) z
    Function.Bijective T ∧ Function.LeftInverse U T := by
  let c := chartAt W p
  have hm : c.symm z ∈ c.source := c.map_target hz
  have hc : ContMDiffOn 𝓘(ℝ,W) 𝓘(ℝ,W) ∞ c c.source := contMDiffOn_chart
  have hu : ContMDiffOn 𝓘(ℝ,W) 𝓘(ℝ,W) ∞ c.symm c.target := contMDiffOn_chart_symm
  have hC := hc.contMDiffAt (c.open_source.mem_nhds hm)
  have hU := hu.contMDiffAt (c.open_target.mem_nhds hz)
  have hU' : ContMDiffAt 𝓘(ℝ,W) 𝓘(ℝ,W) ∞ (fun y : W => c.symm y)
      (c (c.symm z)) := by
    rw [c.right_inv hz]
    exact hU
  have hl := differential_leftInverse W (fun y : M => c y)
    (fun y : W => c.symm y) (c.symm z) hC hU' (by
      filter_upwards [c.open_source.mem_nhds hm] with y hy
      exact c.left_inv hy)
  rw [c.right_inv hz] at hl
  have hr := differential_leftInverse W (fun y : W => c.symm y)
    (fun y : M => c y) z hU hC (by
      filter_upwards [c.open_target.mem_nhds hz] with y hy
      exact c.right_inv hy)
  exact ⟨⟨hl.injective,hr.surjective⟩,hl⟩

private theorem invertible_of_bijective
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] (A : X →L[ℝ] W) (hA : Function.Bijective A) :
    A.IsInvertible := by
  exact ⟨(LinearEquiv.ofBijective A.toLinearMap hA).toContinuousLinearEquiv,rfl⟩

private theorem apply_inverse_of_invertible
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (A : X →L[ℝ] W) (hA : A.IsInvertible) (v : W) :
    A (A.inverse v) = v := by
  rcases hA with ⟨e,rfl⟩
  rw [ContinuousLinearMap.inverse_equiv]
  exact e.apply_symm_apply v

end MetricCoordinates

variable (X E : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace E G]
  [LieGroup 𝓘(ℂ,E) ∞ G]
  (S : Subgroup G) [ChartedSpace X S]
  (W : Type*) [NormedAddCommGroup W] [NormedSpace ℝ W]
  [ChartedSpace W (G ⧸ S)]

/-- The frame written exactly as the translated differential of the
quotient projection at the identity. -/
def translatedFrame (g : G) : X →L[ℝ] W :=
  (chartDifferential W W (fun q : G ⧸ S => g • q)
    (QuotientGroup.mk (1 : G))).comp
      ((chartDifferential E W (QuotientGroup.mk : G → G ⧸ S) 1).comp
        (((Complex.I • ContinuousLinearMap.id ℂ E).restrictScalars ℝ).comp
          (differential X E S.subtype)))

theorem quotientFrame_eq_translatedFrame
    (hπ : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,W) ∞ (QuotientGroup.mk : G → G ⧸ S))
    (hs : SmoothQuotientSections E S W) (g : G) :
    quotientFrame X E S W g = translatedFrame X E S W g := by
  let π := (QuotientGroup.mk : G → G ⧸ S)
  let L := fun q : G ⧸ S => g • q
  have hL : ContMDiff 𝓘(ℝ,W) 𝓘(ℝ,W) ∞ L := quotientLeft_smooth E S W hπ hs g
  have hc := chartDifferential_comp E W W π L 1 (hπ 1) (hL (π 1))
  apply ContinuousLinearMap.ext
  intro x
  rw [quotientFrame_chart]
  exact congrArg (fun D : E →L[ℝ] W => D (Complex.I • differential X E S.subtype x)) hc

variable [FiniteDimensional ℝ X]

/-- Descend the transported form through the actual coset projection.
The adjoint change of frame removes dependence on the representative. -/
private theorem descend_form [LieGroup 𝓘(ℝ,X) ∞ S]
    (hi : ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,E) ∞ S.subtype)
    (hπ : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,W) ∞ (QuotientGroup.mk : G → G ⧸ S))
    (hs : SmoothQuotientSections E S W)
    (hJ : ∀ g : G, Function.Bijective (quotientFrame X E S W g))
    (b : X →L[ℝ] X →L[ℝ] ℝ)
    (hb : ∀ (u : S) (x y : X), b (realAd X u x) (realAd X u y) = b x y) :
    ∃ h : (G ⧸ S) → W →L[ℝ] W →L[ℝ] ℝ,
      ∀ (g : G) (x y : X), h (QuotientGroup.mk g)
        (quotientFrame X E S W g x) (quotientFrame X E S W g y) = b x y := by
  classical
  have ex (q : G ⧸ S) : ∃ B : W →L[ℝ] W →L[ℝ] ℝ,
      ∀ g : G, (QuotientGroup.mk g : G ⧸ S) = q → ∀ x y : X,
        B (quotientFrame X E S W g x) (quotientFrame X E S W g y) = b x y := by
    obtain ⟨s,_,he⟩ := hs q
    let a := s q
    have ha : (QuotientGroup.mk a : G ⧸ S) = q := he.self_of_nhds
    let T : X ≃L[ℝ] W :=
      (LinearEquiv.ofBijective (quotientFrame X E S W a).toLinearMap
        (hJ a)).toContinuousLinearEquiv
    let R := T.symm.toContinuousLinearMap
    let B := ((ContinuousLinearMap.compL ℝ W X ℝ).flip R).comp (b.comp R)
    refine ⟨B,?_⟩
    intro g hg x y
    let u : S := ⟨a⁻¹ * g,QuotientGroup.eq.mp (ha.trans hg.symm)⟩
    have hu : a * (u : G) = g := mul_inv_cancel_left a g
    rw [← hu,quotientFrame_mul X E S W hi hπ,quotientFrame_mul X E S W hi hπ]
    change b (T.symm (T (realAd X u x))) (T.symm (T (realAd X u y))) = b x y
    rw [T.symm_apply_apply,T.symm_apply_apply,hb]
  refine ⟨fun q => Classical.choose (ex q),?_⟩
  intro g x y
  exact Classical.choose_spec (ex (QuotientGroup.mk g)) g rfl x y

/-- In a fixed quotient chart the frame matrix has smooth inverse.
The metric coefficients are obtained by evaluating the fixed form b on
this inverse applied to the coordinate vectors. -/
private theorem descended_coefficients [IsManifold 𝓘(ℝ,W) ∞ (G ⧸ S)]
    (hπ : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,W) ∞ (QuotientGroup.mk : G → G ⧸ S))
    (hs : SmoothQuotientSections E S W)
    (hJ : ∀ g : G, Function.Bijective (quotientFrame X E S W g))
    (b : X →L[ℝ] X →L[ℝ] ℝ)
    (h : (G ⧸ S) → W →L[ℝ] W →L[ℝ] ℝ)
    (hh : ∀ (g : G) (x y : X), h (QuotientGroup.mk g)
      (quotientFrame X E S W g x) (quotientFrame X E S W g y) = b x y)
    (q : G ⧸ S) (v w : W) :
    let c := chartAt W q
    ContDiffAt ℝ ∞ (fun z : W => h (c.symm z)
      (chartDifferential W W (fun y : W => c.symm y) z v)
      (chartDifferential W W (fun y : W => c.symm y) z w)) (c q) := by
  letI := FiniteDimensional.complete ℝ X
  obtain ⟨s,hd,he⟩ := hs q
  let c := chartAt W q
  let T := fun z : W => chartDifferential W W (fun p : G ⧸ S => c p) (c.symm z)
  let U := fun z : W => chartDifferential W W (fun y : W => c.symm y) z
  let J := fun z : W => quotientFrame X E S W (s (c.symm z))
  let A := fun z : W => (T z).comp (J z)
  have hq : q ∈ c.source := mem_chart_source W q
  have hA : ContDiffAt ℝ ∞ A (c q) := quotientFrame_in_chart X E S W hπ q s hd he
  have hinv (z : W) (hz : z ∈ c.target) : (A z).IsInvertible := by
    apply invertible_of_bijective W
    exact (chart_tangent_maps W q z hz).1.comp (hJ (s (c.symm z)))
  have hi : ContDiffAt ℝ ∞ (fun z : W => (A z).inverse) (c q) :=
    (hinv (c q) (c.map_source hq)).contDiffAt_map_inverse.comp (c q) hA
  have hv (u : W) : ContDiffAt ℝ ∞ (fun z : W => (A z).inverse u) (c q) :=
    hi.clm_apply contDiffAt_const
  have hb : ContDiffAt ℝ ∞ (fun _ : W => b) (c q) := contDiffAt_const
  have hcoef : ContDiffAt ℝ ∞
      (fun z : W => b ((A z).inverse v) ((A z).inverse w)) (c q) :=
    (hb.clm_apply (hv v)).clm_apply (hv w)
  have ht : Tendsto c.symm (𝓝 (c q)) (𝓝 q) := by
    have h' := (c.symm.continuousAt (c.map_source hq)).tendsto
    rw [c.left_inv hq] at h'
    exact h'
  apply hcoef.congr_of_eventuallyEq
  filter_upwards [c.open_target.mem_nhds (c.map_source hq),ht.eventually he] with z hz hez
  have hU (u : W) : U z u = J z ((A z).inverse u) := by
    have hl := (chart_tangent_maps W q z hz).2 (J z ((A z).inverse u))
    change U z (A z ((A z).inverse u)) = J z ((A z).inverse u) at hl
    rw [apply_inverse_of_invertible W (A z) (hinv z hz) u] at hl
    exact hl
  change h (c.symm z) (U z v) (U z w) = b ((A z).inverse v) ((A z).inverse w)
  rw [hU v,hU w]
  have hval := hh (s (c.symm z)) ((A z).inverse v) ((A z).inverse w)
  rw [hez] at hval
  exact hval

/-- Li–Sheng, §5, near line 1986, metric construction for the homogeneous
space in the proof of the invariant Hadamard metric assertion.

The smooth quotient projection is expressed in its local-section
formulation: the coset map is smooth and admits smooth local lifts of
the identity. The real-form splitting is expressed using the actual
differential of the subgroup inclusion. The measure is normalized right
Haar measure. No connectedness of the compact subgroup is required.

The resulting metric is unique with the prescribed averaged values,
including when the real form has dimension zero. -/
theorem existsUnique_invariantMetric
    [IsTopologicalGroup G] [LieGroup 𝓘(ℝ,X) ∞ S] [CompactSpace S]
    [MeasurableSpace S] [BorelSpace S]
    [IsManifold 𝓘(ℝ,W) ∞ (G ⧸ S)]
    (hi : ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,E) ∞ S.subtype)
    (hsplit : Function.Bijective (fun z : X × X =>
      differential X E S.subtype z.1 + Complex.I • differential X E S.subtype z.2))
    (hπ : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,W) ∞ (QuotientGroup.mk : G → G ⧸ S))
    (hs : SmoothQuotientSections E S W)
    (μ : Measure S) [IsProbabilityMeasure μ] [μ.IsMulRightInvariant]
    (b₀ : X →ₗ[ℝ] X →ₗ[ℝ] ℝ)
    (hs₀ : ∀ x y, b₀ x y = b₀ y x)
    (hp₀ : ∀ x : X, x ≠ 0 → 0 < b₀ x x) :
    ∃! h : (G ⧸ S) → W →L[ℝ] W →L[ℝ] ℝ,
      IsSmoothRiemannianMetric W h ∧
      (∀ (a : G) (q : G ⧸ S) (v w : W),
        h (a • q)
          (chartDifferential W W (fun p : G ⧸ S => a • p) q v)
          (chartDifferential W W (fun p : G ⧸ S => a • p) q w) = h q v w) ∧
      (∀ (g : G) (x y : X), h (QuotientGroup.mk g)
        (translatedFrame X E S W g x) (translatedFrame X E S W g y) =
          ∫ k : S, b₀ (realAd X k x) (realAd X k y) ∂μ) := by
  obtain ⟨b,havg,hsym,hpos,had⟩ := exists_averagedForm X μ b₀ hs₀ hp₀
  have hJ : ∀ g : G, Function.Bijective (quotientFrame X E S W g) :=
    quotientFrame_bijective X E S W hi hsplit hπ hs
  obtain ⟨h,hh⟩ := descend_form X E S W hi hπ hs hJ b had
  have reps (q : G ⧸ S) : ∃ g : G, (QuotientGroup.mk g : G ⧸ S) = q := by
    obtain ⟨s,_,he⟩ := hs q
    exact ⟨s q,he.self_of_nhds⟩
  have hval (g : G) (x y : X) : h (QuotientGroup.mk g)
      (translatedFrame X E S W g x) (translatedFrame X E S W g y) =
        ∫ k : S, b₀ (realAd X k x) (realAd X k y) ∂μ := by
    rw [← quotientFrame_eq_translatedFrame X E S W hπ hs g,hh,havg]
  refine ⟨h,⟨⟨?_,?_,?_⟩,?_,hval⟩,?_⟩
  · intro q v w
    obtain ⟨g,rfl⟩ := reps q
    obtain ⟨x,rfl⟩ := (hJ g).2 v
    obtain ⟨y,rfl⟩ := (hJ g).2 w
    rw [hh,hh,hsym]
  · intro q v hv
    obtain ⟨g,rfl⟩ := reps q
    obtain ⟨x,rfl⟩ := (hJ g).2 v
    rw [hh]
    apply hpos
    intro hx
    apply hv
    rw [hx,map_zero]
  · intro q c v w
    exact descended_coefficients X E S W hπ hs hJ b h hh q v w
  · intro a q v w
    obtain ⟨g,rfl⟩ := reps q
    obtain ⟨x,rfl⟩ := (hJ g).2 v
    obtain ⟨y,rfl⟩ := (hJ g).2 w
    have he : a • (QuotientGroup.mk g : G ⧸ S) = QuotientGroup.mk (a * g) := rfl
    rw [quotientFrame_translate X E S W hπ hs,
      quotientFrame_translate X E S W hπ hs,he,hh,hh]
  · intro h' hh'
    funext q
    apply ContinuousLinearMap.ext
    intro v
    apply ContinuousLinearMap.ext
    intro w
    obtain ⟨g,rfl⟩ := reps q
    have hj : Function.Bijective (translatedFrame X E S W g) := by
      rw [← quotientFrame_eq_translatedFrame X E S W hπ hs g]
      exact hJ g
    obtain ⟨x,rfl⟩ := hj.2 v
    obtain ⟨y,rfl⟩ := hj.2 w
    exact (hh'.2.2 g x y).trans (hval g x y).symm

end ComplexFiberBundle.Analysis.HarmonicMaps.CompactRealFormMetricDescent

end