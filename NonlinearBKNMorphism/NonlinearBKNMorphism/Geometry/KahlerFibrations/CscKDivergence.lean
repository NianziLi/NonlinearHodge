import NonlinearBKNMorphism.Geometry.KahlerFibrations.CscKRealCoordinates
import NonlinearBKNMorphism.Geometry.KahlerFibrations.WeakPrimitiveAtlasApproximation
import NonlinearBKNMorphism.Geometry.Mabuchi.PoissonTestTransport
import NonlinearBKNMorphism.Geometry.Mabuchi.PrimitiveLocalIBP
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

noncomputable section
open Filter MeasureTheory Set
open scoped ContDiff Manifold Topology
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.KahlerFibrations.ComponentPrimitives
open ComplexFiberBundle.Geometry.KahlerFibrations.WeakPrimitive
open ComplexFiberBundle.Geometry.KahlerFibrations.WeakPrimitive.Distributional
open ComplexFiberBundle.Geometry.Mabuchi
open ComplexFiberBundle.Geometry.Mabuchi.HolomorphicVariation

namespace ComplexFiberBundle.Geometry.KahlerFibrations.CscK

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
    [MeasurableSpace Y] {om : Forms n Y}


/-- In coordinates, the divergence numerator is an ordinary Euclidean divergence. -/
private def densityDiv (A : Coord n → Bilinear n) (W : Coord n → Coord n)
    (z : Coord n) : ℝ :=
  rTrace (fderiv ℝ (fun x => symplecticDensity (A x) • W x) z)

private theorem densityDiv_eq (ho : Kahler om) {c : Patch n Y} {W : Coord n → Coord n}
    (hw : ContDiffOn ℝ ∞ W c.dom) {x : Coord n} (hx : x ∈ c.dom) :
    densityDiv (om c) W x = symplecticDensity (om c x) * wdiv (om c) W x := by
  let ρ := fun z => symplecticDensity (om c z)
  have hp : ρ x ≠ 0 := (density_pos_at ho c hx).ne'
  have hρ : DifferentiableAt ℝ ρ x := (smooth_density_at ho c hx).differentiableAt (by simp)
  have hW := (hw.contDiffAt (c.openDom.mem_nhds hx)).differentiableAt (by simp)
  have hlog : fderiv ℝ (logDens (om c)) x = (ρ x)⁻¹ • fderiv ℝ ρ x :=
    ((Real.hasDerivAt_log hp).comp_hasFDerivAt x hρ.hasFDerivAt).fderiv
  have he : (∑ i, (fderiv ℝ ρ x (realFrame n i)) * (realFrame n).coord i (W x)) =
      fderiv ℝ ρ x (W x) := by
    have h := congrArg (fderiv ℝ ρ x) ((realFrame n).sum_repr (W x))
    simpa only [map_sum,map_smul,smul_eq_mul,Module.Basis.coord_apply,mul_comm] using h
  change rTrace (fderiv ℝ (fun z => ρ z • W z) x) = ρ x * wdiv (om c) W x
  rw [fderiv_fun_smul hρ hW,wdiv,hlog]
  simp only [rTrace, add_apply,smul_apply,
    ContinuousLinearMap.smulRight_apply,map_add,map_smul,smul_eq_mul,Finset.sum_add_distrib,
    ← Finset.mul_sum]
  rw [he,mul_add,← mul_assoc (ρ x) (ρ x)⁻¹, mul_inv_cancel₀ hp,one_mul]

private theorem densityDiv_continuous (ho : Kahler om) {c : Patch n Y} {W : Coord n → Coord n}
    (hw : ContDiffOn ℝ ∞ W c.dom) : ContinuousOn (densityDiv (om c) W) c.dom := by
  unfold densityDiv rTrace
  apply continuousOn_finsetSum
  intro i _ z hz
  apply ContinuousAt.continuousWithinAt
  have h : ContDiffAt ℝ ∞ (fun x => symplecticDensity (om c x) • W x) z :=
    (smooth_density_at ho c hz).smul (hw.contDiffAt (c.openDom.mem_nhds hz))
  exact ((realFrame n).coord i).continuous_of_finiteDimensional.continuousAt.comp
    ((h.continuousAt_fderiv (by simp)).clm_apply continuousAt_const)

variable [BorelSpace Y] [IsManifold 𝓘(ℂ,Coord n) ∞ Y] [CompactSpace Y] [T2Space Y]

/-- Integration of dφ(W) against the global Kähler volume. -/
private def currentTest (ho : Kahler om) (W : poissonFields n Y) : Scalar n Y →ₗ[ℝ] ℝ where
  toFun φ := poissonFieldPair om (poissonGrad ho φ) W
  map_add' φ ψ := by rw [map_add,poissonFieldPair_add_left ho]
  map_smul' a φ := by rw [map_smul,poissonFieldPair_smul_left ho]; rfl

private theorem currentTest_patch (ho : Kahler om) (W : poissonFields n Y)
    (hw : ∀ c, ContDiffOn ℝ ∞ (W.val c) c.dom)
    (c : Patch n Y) {f : Coord n → ℝ} (hf : Test c f) :
    ∃ φ : Scalar n Y,
      (∀ z ∈ c.dom, φ.val (c.param z) = f z) ∧
      (∀ y ∉ c.param '' c.dom, φ.val y = 0) ∧
      currentTest ho W φ = -(∫ z, f z * densityDiv (om c) (W.val c) z ∂chartLebesgue n) := by
  obtain ⟨φ,he,h0⟩ := scalar_of_test c hf
  refine ⟨φ,he,fun y hy => (h0 y hy).eq_of_nhds,?_⟩
  let g := poissonMetric om (poissonGrad ho φ).val W.val
  have hg : Continuous g :=
    continuous_poissonMetric ho (poissonGrad ho φ).property.1 W.property.1
      (poissonGrad ho φ).property.2.1 W.property.2.1
  have hg' (d : Patch n Y) (z : Coord n) (hz : z ∈ d.dom) :
      g (d.param z) = fderiv ℝ (φ.val ∘ d.param) z (W.val d z) := by
    unfold g
    rw [poissonMetric_in_patch ho (poissonGrad ho φ).property.1 W.property.1 d z hz,
      poissonGrad_in_patch ho φ d z hz]
    exact (kahlerGradientIn_spec ((ho.1 d).2.2 z hz).2.2.1 _).2 _
  have hg0 (y : Y) (hy : y ∉ c.param '' c.dom) : g y = 0 := by
    obtain ⟨d,z,hz,rfl⟩ := patch_cover (n := n) y
    have hz0 : φ.val ∘ d.param =ᶠ[𝓝 z] 0 :=
      (h0 _ hy).comp_tendsto (d.hol z hz).continuousAt.tendsto
    rw [hg' d z hz,hz0.fderiv_eq,fderiv_zero]
    rfl
  change (∫ y, g y ∂kahlerVolume om) = _
  rw [kahler_patch_integral ho c hg hg0]
  refine Eq.trans ?_ (local_primitive_ibp hf.1 hf.2.1
    (W := fun z => symplecticDensity (om c z) • W.val c z)
    fun z hz => (smooth_density_at ho c (hf.2.2 hz)).smul
      ((hw c).contDiffAt (c.openDom.mem_nhds (hf.2.2 hz))))
  have hout (z : Coord n) (hz : z ∉ c.dom) :
      fderiv ℝ f z (symplecticDensity (om c z) • W.val c z) = 0 := by
    rw [W.property.2.2 c z hz,smul_zero,map_zero]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hout]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem c.openDom.measurableSet] with z hz
  have he' : φ.val ∘ c.param =ᶠ[𝓝 z] f := by
    filter_upwards [c.openDom.mem_nhds hz] with w hw'
    exact he w hw'
  rw [hg' c z hz,he'.fderiv_eq,map_smul]


/-- The local inequalities apply to a finite partition of each nonnegative scalar. -/
private theorem currentTest_nonpos (ho : Kahler om) (W : poissonFields n Y)
    (hw : ∀ c, ContDiffOn ℝ ∞ (W.val c) c.dom)
    (hn : ∀ c, ∀ z ∈ c.dom, 0 ≤ densityDiv (om c) (W.val c) z)
    (φ : Scalar n Y) (hφ : ∀ y, 0 ≤ φ.val y) : currentTest ho W φ ≤ 0 := by
  classical
  obtain ⟨A⟩ := finiteAtlasPartition n Y
  have hl (p : A.points) : ∃ ψ : Scalar n Y,
      (∀ y, ψ.val y = A.weight p y * φ.val y) ∧ currentTest ho W ψ ≤ 0 := by
    let c := A.chart p
    let f := chartCut A p * (φ.val ∘ c.param)
    have hχ : Test c (chartCut A p) := A.local_spec p
    have ht : tsupport f ⊆ c.dom := tsupport_mul_subset_left.trans hχ.2.2
    have hf : Test c f := by
      refine ⟨contDiff_iff_contDiffAt.mpr ?_,hχ.2.1.mul_right,ht⟩
      intro z
      by_cases hz : z ∈ c.dom
      · exact hχ.1.contDiffAt.mul (φ.property.2 c z hz)
      · exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
          (notMem_tsupport_iff_eventuallyEq.mp (fun h => hz (ht h)))
    obtain ⟨ψ,he,h0,hi⟩ := currentTest_patch ho W hw c hf
    have hψ (y : Y) : ψ.val y = A.weight p y * φ.val y := by
      by_cases hy : y ∈ c.param '' c.dom
      · obtain ⟨z,hz,rfl⟩ := hy
        rw [he z hz]
        change c.dom.indicator (A.weight p ∘ c.param) z * _ = _
        rw [indicator_of_mem hz]
        rfl
      · rw [h0 y hy,A.supp p y hy,zero_mul]
    refine ⟨ψ,hψ,?_⟩
    rw [hi]
    apply neg_nonpos.mpr
    apply integral_nonneg
    intro z
    change 0 ≤ f z * densityDiv (om c) (W.val c) z
    by_cases hz : z ∈ c.dom
    · rw [← he z hz,hψ]
      exact mul_nonneg (mul_nonneg (A.nonneg _ _) (hφ _)) (hn _ _ hz)
    · rw [image_eq_zero_of_notMem_tsupport (fun h => hz (ht h)),zero_mul]
  choose ψ hψ hi using hl
  have he : φ = ∑ p, ψ p := by
    apply Subtype.ext
    funext y
    rw [Submodule.coe_sum, Finset.sum_apply]
    simp_rw [hψ]
    rw [← Finset.sum_mul,A.partition,one_mul]
  rw [he,map_sum]
  exact Finset.sum_nonpos fun p _ => hi p

private theorem currentTest_zero (ho : Kahler om) (W : poissonFields n Y)
    (hw : ∀ c, ContDiffOn ℝ ∞ (W.val c) c.dom)
    (hn : ∀ c, ∀ z ∈ c.dom, 0 ≤ densityDiv (om c) (W.val c) z)
    (φ : Scalar n Y) : currentTest ho W φ = 0 := by
  have hlow (ψ : Scalar n Y) : 0 ≤ currentTest ho W ψ := by
    obtain ⟨M,hM⟩ := isCompact_univ.bddAbove_image ψ.property.1.continuousOn
    let C : Scalar n Y := ⟨fun _ => M,continuous_const,fun _ _ _ => contDiffAt_const⟩
    have hc : currentTest ho W C = 0 := by
      change (∫ y, poissonMetric om (poissonGrad ho C).val W.val y ∂kahlerVolume om) = 0
      refine Eq.trans ?_ (integral_zero (μ := kahlerVolume om) Y ℝ)
      congr 1
      funext y
      obtain ⟨c,z,hz,rfl⟩ := patch_cover (n := n) y
      rw [poissonMetric_in_patch ho (poissonGrad ho C).property.1 W.property.1 c z hz,
        poissonGrad_in_patch ho C c z hz]
      refine ((kahlerGradientIn_spec ((ho.1 c).2.2 z hz).2.2.1
        (fderiv ℝ (C.val ∘ c.param) z)).2 (W.val c z)).trans ?_
      change fderiv ℝ (fun _ : Coord n => M) z (W.val c z) = 0
      rw [fderiv_fun_const]
      rfl
    have hh := currentTest_nonpos ho W hw hn (C - ψ)
      (fun y => sub_nonneg.mpr (hM ⟨y,mem_univ _,rfl⟩))
    rw [map_sub,hc,zero_sub] at hh
    exact neg_nonpos.mp hh
  have hu := hlow (-φ)
  rw [map_neg] at hu
  exact le_antisymm (neg_nonneg.mp hu) (hlow φ)

/-- On a compact Kähler manifold a smooth real vector field cannot have
strictly positive weighted divergence anywhere if it is nonnegative throughout.
The partition argument uses only the transformation law for the field. -/
theorem wdiv_zero_of_nonneg (ho : Kahler om)
    {W : Patch n Y → Coord n → Coord n} (hl : PoissonFieldLaw W)
    (hw : ∀ c, ContDiffOn ℝ ∞ (W c) c.dom)
    (hn : ∀ c, ∀ x ∈ c.dom, 0 ≤ wdiv (om c) (W c) x) :
    ∀ c, ∀ x ∈ c.dom, wdiv (om c) (W c) x = 0 := by
  let V := poissonFieldOf W hl (fun c => (hw c).continuousOn)
  have he (c : Patch n Y) (x : Coord n) (hx : x ∈ c.dom) :
      V.val c =ᶠ[𝓝 x] W c := by
    filter_upwards [c.openDom.mem_nhds hx] with z hz
    exact poissonFieldOf_apply W hl _ c z hz
  have hv (c : Patch n Y) : ContDiffOn ℝ ∞ (V.val c) c.dom := by
    intro x hx
    exact ((hw c).contDiffAt (c.openDom.mem_nhds hx)).congr_of_eventuallyEq
      (he c x hx) |>.contDiffWithinAt
  have ht (c : Patch n Y) (x : Coord n) (hx : x ∈ c.dom) :
      densityDiv (om c) (V.val c) x = symplecticDensity (om c x) * wdiv (om c) (W c) x := by
    rw [densityDiv_eq ho (hv c) hx]
    unfold wdiv
    rw [(he c x hx).fderiv_eq,(he c x hx).eq_of_nhds]
  have hp (c : Patch n Y) (x : Coord n) (hx : x ∈ c.dom) :
      0 ≤ densityDiv (om c) (V.val c) x := by
    rw [ht c x hx]
    exact mul_nonneg (density_pos_at ho c hx).le (hn c x hx)
  intro c x hx
  let D := densityDiv (om c) (V.val c)
  have hc : ContinuousOn D c.dom := densityDiv_continuous ho (hv c)
  have hi : LocallyIntegrableOn D c.dom (chartLebesgue n) :=
    hc.locallyIntegrableOn c.openDom.measurableSet
  have ha : ∀ᵐ z ∂chartLebesgue n, z ∈ c.dom → D z = 0 := by
    apply c.openDom.ae_eq_zero_of_integral_contDiff_smul_eq_zero hi
    intro ψ hψ hk hs
    obtain ⟨φ,_,_,htest⟩ := currentTest_patch ho V hv c (f := ψ) ⟨hψ,hk,hs⟩
    exact neg_eq_zero.mp (htest.symm.trans (currentTest_zero ho V hv hp φ))
  have hd : D =ᵐ[(chartLebesgue n).restrict c.dom] 0 := by
    rw [Filter.EventuallyEq,ae_restrict_iff' c.openDom.measurableSet]
    exact ha
  have hz : D x = 0 :=
    Measure.eqOn_open_of_ae_eq hd c.openDom hc continuousOn_const hx
  exact (mul_eq_zero.mp ((ht c x hx).symm.trans hz)).resolve_left (density_pos_at ho c hx).ne'

end ComplexFiberBundle.Geometry.KahlerFibrations.CscK
end
