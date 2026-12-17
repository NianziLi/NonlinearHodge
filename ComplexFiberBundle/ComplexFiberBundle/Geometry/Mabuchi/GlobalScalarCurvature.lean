import ComplexFiberBundle.Geometry.KahlerFibrations.CscKScalarVariation
import ComplexFiberBundle.Geometry.KahlerFibrations.CscKVariationDual
import ComplexFiberBundle.Geometry.Mabuchi.KahlerGradientInCharts

/-! The Kähler scalar is unchanged on overlaps. The derivative of the
weighted divergence of a holomorphic vector field and of its rotation
recovers the complex Hessian of the logarithmic density. -/

noncomputable section
open Filter Set
open scoped ContDiff Topology Manifold
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.Mabuchi
open ComplexFiberBundle.Geometry.Mabuchi.HolomorphicVariation
open ComplexFiberBundle.Geometry.Mabuchi.IntegralTransport
open ComplexFiberBundle.Geometry.KahlerFibrations.ComponentPrimitives
open ComplexFiberBundle.Geometry.KahlerFibrations.WeakPrimitive.Distributional
open NonlinearHodge.PaperGeometry.MultiComplexRegularity
namespace ComplexFiberBundle.Geometry.KahlerFibrations.CscK

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ}

namespace ScalarCurvature
variable {A : Coord n → Bilinear n} {W : Coord n → Coord n} {x : Coord n}

private theorem div_derivative (ha : ContDiffAt ℝ ∞ (logDens A) x)
    (hw : ContDiffAt ℝ ∞ W x) (v : Coord n) :
    fderiv ℝ (wdiv A W) x v =
      rTrace (fderiv ℝ (fderiv ℝ W) x v) +
        (fderiv ℝ (logDens A) x (fderiv ℝ W x v) +
         fderiv ℝ (fderiv ℝ (logDens A)) x v (W x)) := by
  have hd : ContDiffAt ℝ ∞ (fderiv ℝ W) x := hw.fderiv_right (by simp)
  have hl : ContDiffAt ℝ ∞ (fderiv ℝ (logDens A)) x := ha.fderiv_right (by simp)
  have ht := (trCLM n).hasFDerivAt.comp x (hd.differentiableAt (by simp)).hasFDerivAt
  have hp := (hl.differentiableAt (by simp)).hasFDerivAt.clm_apply
    (hw.differentiableAt (by simp)).hasFDerivAt
  have he : HasFDerivAt (wdiv A W) _ x := ht.add hp
  rw [he.fderiv]
  rfl

private theorem rotation_hessian (hw : ∀ᶠ y in 𝓝 x, DifferentiableAt ℂ W y) (v : Coord n) :
    fderiv ℝ (fderiv ℝ (J n ∘ W)) x v = fderiv ℝ (fderiv ℝ W) x (Complex.I • v) := by
  have he : fderiv ℝ (J n ∘ W) =ᶠ[𝓝 x] fun y => (J n).comp (fderiv ℝ W y) := by
    filter_upwards [hw] with y hy
    exact ((J n).hasFDerivAt.comp y (hy.restrictScalars ℝ).hasFDerivAt).fderiv
  have hd : ContDiffAt ℝ ∞ (fderiv ℝ W) x :=
    (contDiffAt_of_eventually_differentiableAt hw).fderiv_right (by simp)
  have ht := (hasFDerivAt_const (J n) x (𝕜 := ℝ)).clm_comp
    (hd.differentiableAt (by simp)).hasFDerivAt
  rw [he.fderiv_eq,ht.fderiv]
  apply ContinuousLinearMap.ext
  intro w
  simp [antiTransition_hess hw,J_apply]

/-- The holomorphic first and second derivatives of W cancel from the
difference of these two derivatives of weighted divergences. -/
theorem curvature_from_divergence (ha : ContDiffAt ℝ ∞ (logDens A) x)
    (hw : ∀ᶠ y in 𝓝 x, DifferentiableAt ℂ W y) (v : Coord n) :
    2 * curv (logDens A) x (W x) v =
      fderiv ℝ (wdiv A (J n ∘ W)) x v - fderiv ℝ (wdiv A W) x (Complex.I • v) := by
  have hs := contDiffAt_of_eventually_differentiableAt hw
  have hj : ContDiffAt ℝ ∞ (J n ∘ W) x := (J n).contDiff.contDiffAt.comp x hs
  have he := ((J n).hasFDerivAt.comp x (hs.differentiableAt (by simp)).hasFDerivAt).fderiv
  rw [div_derivative ha hj,div_derivative ha hs,rotation_hessian hw,he,
    antiTransition_linear hw.self_of_nhds,curv_apply,
    ha.isSymmSndFDerivAt (by simp) (Complex.I • v) (W x)]
  simp only [Function.comp_apply,ContinuousLinearMap.comp_apply,J_apply]
  ring

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y] [MeasurableSpace Y]
    {om : Forms n Y}
    {c d : Patch n Y} {g U V : Coord n → Coord n}

private theorem div_transport (ho : Kahler om) (hx : x ∈ c.dom) (hy : g x ∈ d.dom)
    (hg : DifferentiableAt ℂ g x) (he : ∀ᶠ z in 𝓝 x, c.param z = d.param (g z))
    (hu : ∀ᶠ z in 𝓝 x, DifferentiableAt ℂ U z)
    (hv : ∀ᶠ z in 𝓝 (g x), DifferentiableAt ℂ V z)
    (hr : ∀ᶠ z in 𝓝 x, fderiv ℝ g z (U z) = V (g z)) (a : Coord n) :
    fderiv ℝ (wdiv (om c) U) x a = fderiv ℝ (wdiv (om d) V) (g x) (fderiv ℝ g x a) := by
  have H : wdiv (om c) U =ᶠ[𝓝 x] wdiv (om d) V ∘ g := by
    filter_upwards [antiTransition_hol c d x g hx hy hg he,he.eventually_nhds,
      c.openDom.mem_nhds hx,hg.continuousAt (d.openDom.mem_nhds hy),
      hu.eventually_nhds,hg.continuousAt hv.eventually_nhds,hr.eventually_nhds]
      with z hz ez h1 h2 u v r
    exact wdiv_change ho c d z g h1 h2 hz ez (contDiffAt_of_eventually_differentiableAt u)
      (contDiffAt_of_eventually_differentiableAt v) r
  have hd := wdiv_smooth (density_log_smooth ho d hy) (contDiffAt_of_eventually_differentiableAt hv)
  rw [H.fderiv_eq,fderiv_comp x (hd.differentiableAt (by simp)) (hg.restrictScalars ℝ)]
  rfl

private theorem rotate_hol (hw : ∀ᶠ y in 𝓝 x, DifferentiableAt ℂ W y) :
    ∀ᶠ y in 𝓝 x, DifferentiableAt ℂ (J n ∘ W) y := by
  filter_upwards [hw] with y hy
  exact hy.const_smul Complex.I

private theorem curv_transport (ho : Kahler om) (hx : x ∈ c.dom) (hy : g x ∈ d.dom)
    (hg : DifferentiableAt ℂ g x) (he : ∀ᶠ z in 𝓝 x, c.param z = d.param (g z))
    (hu : ∀ᶠ z in 𝓝 x, DifferentiableAt ℂ U z)
    (hv : ∀ᶠ z in 𝓝 (g x), DifferentiableAt ℂ V z)
    (hr : ∀ᶠ z in 𝓝 x, fderiv ℝ g z (U z) = V (g z)) (a : Coord n) :
    curv (logDens (om c)) x (U x) a =
      curv (logDens (om d)) (g x) (V (g x)) (fderiv ℝ g x a) := by
  have hj : ∀ᶠ z in 𝓝 x, fderiv ℝ g z ((J n ∘ U) z) = (J n ∘ V) (g z) := by
    filter_upwards [antiTransition_hol c d x g hx hy hg he,hr] with z hz h
    simp only [Function.comp_apply,J_apply,antiTransition_linear hz,h]
  apply mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0)
  rw [curvature_from_divergence (density_log_smooth ho c hx) hu,
    curvature_from_divergence (density_log_smooth ho d hy) hv,
    div_transport ho hx hy hg he hu hv hr,
    div_transport ho hx hy hg he (rotate_hol hu) (rotate_hol hv) hj,antiTransition_linear hg]

/-- A holomorphic transition sends a locally constant vector field to
a holomorphic field. Use the inverse patch reader to express it on the target. -/
theorem log_density_curvature_change (ho : Kahler om) (hx : x ∈ c.dom) (hy : g x ∈ d.dom)
    (hg : DifferentiableAt ℂ g x) (he : ∀ᶠ z in 𝓝 x, c.param z = d.param (g z))
    (v w : Coord n) :
    curv (logDens (om c)) x v w =
      curv (logDens (om d)) (g x) (fderiv ℝ g x v) (fderiv ℝ g x w) := by
  let k := changeParam d c
  have hkg : ∀ᶠ z in 𝓝 x, k (g z) = z := by
    filter_upwards [c.openDom.mem_nhds hx,he] with z hz ez
    change reader c (d.param (g z)) = z
    rw [← ez]
    exact (Classical.choose_spec (patchInverse c)).1 z hz
  have hk : ∀ᶠ y in 𝓝 (g x), DifferentiableAt ℂ k y := by
    have hcx : d.param (g x) ∈ chartSet c := ⟨x,hx,he.self_of_nhds⟩
    filter_upwards [d.openDom.mem_nhds hy,
      (d.hol _ hy).continuousAt (c.openImage.mem_nhds hcx)] with y h1 h2
    exact mdifferentiableAt_iff_differentiableAt.mp
      ((readSpec c h2).2.2.comp y (d.hol _ h1))
  have hn := antiTransition_hol c d x g hx hy hg he
  have ht : Tendsto k (𝓝 (g x)) (𝓝 x) := by
    simpa only [hkg.self_of_nhds] using hk.self_of_nhds.continuousAt.tendsto
  let F := fun y => fderiv ℝ g (k y) v
  have hf : ∀ᶠ y in 𝓝 (g x), DifferentiableAt ℂ F y := by
    filter_upwards [hk,ht.eventually hn.eventually_nhds] with y hky hgy
    have hj : DifferentiableAt ℂ (fun z => fderiv ℝ g z v) (k y) := by
      have hs := contDiffAt_of_eventually_differentiableAt hgy
      refine (differentiableAt_fderiv_apply_of_real_smooth hgy hs v).congr_of_eventuallyEq ?_
      filter_upwards [hgy] with z hz
      rw [(hz.hasFDerivAt.restrictScalars ℝ).fderiv]
      rfl
    exact hj.comp y hky
  have hr : ∀ᶠ z in 𝓝 x, fderiv ℝ g z v = F (g z) :=
    hkg.mono fun z hz => by simp only [F,hz]
  rw [hr.self_of_nhds]
  exact curv_transport (U := fun _ => v) ho hx hy hg he
    (Eventually.of_forall fun _ => differentiableAt_const _) hf hr w

private theorem transfer_frame {A B : Bilinear n}
    (hpos : ∀ v, v ≠ 0 → 0 < A v (Complex.I • v))
    (D : EndR n) (hJ : ∀ v, D (Complex.I • v) = Complex.I • D v)
    (hA : ∀ v w, A v w = B (D v) (D w))
    {e : Fin n → Coord n} (he : Adapted A e) : Adapted B (D ∘ e) := by
  have hi : Function.Injective D.toLinearMap := by
    intro v w hvw
    change D v = D w at hvw
    by_contra hn
    have hh := hpos (v-w) (sub_ne_zero.mpr hn)
    rw [hA,map_sub,hvw,sub_self,map_zero] at hh
    exact (lt_irrefl (0 : ℝ)) hh
  have hs : Function.Surjective D.toLinearMap := LinearMap.injective_iff_surjective.mp hi
  refine ⟨fun i j => ?_,fun i j => ?_,fun t => ?_⟩
  · simpa only [hA,hJ,Function.comp_apply] using he.1 i j
  · simpa only [hA,Function.comp_apply] using he.2.1 i j
  · obtain ⟨v,hv⟩ := hs t
    change D v = t at hv
    obtain ⟨a,b,hv'⟩ := he.2.2 v
    refine ⟨a,b,?_⟩
    rw [← hv,hv',map_sum]
    simp only [map_add,map_smul,hJ,Function.comp_apply]

theorem change (ho : Kahler om) (hx : x ∈ c.dom) (hy : g x ∈ d.dom)
    (hg : DifferentiableAt ℂ g x) (he : ∀ᶠ z in 𝓝 x, c.param z = d.param (g z)) :
    scalar (om c) x = scalar (om d) (g x) := by
  obtain ⟨e,_,hf⟩ := smoothAdaptedChartFrame ho c
  have hm := transfer_frame ((ho.1 c).2.2 x hx).2.2.1 (fderiv ℝ g x)
    (antiTransition_linear hg) (ho.2 c d x g hx hy hg he) (hf x hx)
  have hdiag (p : Coord n → ℝ) (z v : Coord n) : curv p z v v = 0 := by
    rw [curv_apply,sub_self,zero_div]
  rw [scalar,scalar,traceA,traceA,
    contraction_formula ho c hx _ (hdiag _ _) (hf x hx),
    contraction_formula ho d hy _ (hdiag _ _) hm]
  apply congrArg Neg.neg
  refine Finset.sum_congr rfl fun i _ => ?_
  simpa only [antiTransition_linear hg,Function.comp_apply] using
    log_density_curvature_change ho hx hy hg he (e x i) (Complex.I • e x i)

end ScalarCurvature

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y] [MeasurableSpace Y]
    {om : Forms n Y}

theorem scalar_smooth_in_chart (ho : Kahler om) (c : Patch n Y)
    {x : Coord n} (hx : x ∈ c.dom) : ContDiffAt ℝ ∞ (scalar (om c)) x := by
  have hs := curv_smooth (density_log_smooth ho c hx)
  unfold scalar traceA
  apply ContDiffAt.neg
  exact ContDiffAt.sum fun ij _ => (contractionCoeff_smooth ho c ij hx).mul
    ((hs.clm_apply contDiffAt_const).clm_apply contDiffAt_const)

variable [BorelSpace Y] [IsManifold 𝓘(ℂ,Coord n) ∞ Y]

/-- Global scalar curvature with the normalization Λ_ω Ric(ω). -/
def globalScalar (om : Forms n Y) (y : Y) : ℝ :=
  let c := selectedChart n y
  scalar (om c) (reader c y)

theorem globalScalar_in_chart (ho : Kahler om) (c : Patch n Y)
    {x : Coord n} (hx : x ∈ c.dom) :
    globalScalar om (c.param x) = scalar (om c) x := by
  let d := selectedChart n (c.param x)
  have hy : c.param x ∈ chartSet d := selected_mem _
  obtain ⟨hgz,hg,he⟩ := transition_data c d hx hy
  exact (ScalarCurvature.change ho hx hgz hg he).symm

theorem globalScalar_continuous (ho : Kahler om) : Continuous (globalScalar om) := by
  apply continuous_iff_continuousAt.mpr
  intro y
  let c := selectedChart n y
  have hy : y ∈ chartSet c := selected_mem _
  have hr := readSpec c hy
  have h : ContinuousAt (scalar (om c) ∘ reader c) y :=
    (scalar_smooth_in_chart ho c hr.1).continuousAt.comp hr.2.2.continuousAt
  apply h.congr_of_eventuallyEq
  filter_upwards [c.openImage.mem_nhds hy] with z hz
  have H := readSpec c hz
  simpa only [Function.comp_apply,H.2.1] using globalScalar_in_chart ho c H.1

end ComplexFiberBundle.Geometry.KahlerFibrations.CscK
end
