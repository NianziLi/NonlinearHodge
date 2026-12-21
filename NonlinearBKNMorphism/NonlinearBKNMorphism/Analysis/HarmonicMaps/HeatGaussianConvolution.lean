import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatGaussianKernel
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

noncomputable section
open MeasureTheory Set Filter
open scoped ContDiff Topology
namespace ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parametrix

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- Gaussian evolution at time t of initial data f. -/
def evolve (f : E → F) (t : ℝ) (x : E) : F :=
  ∫ y : E, kernel t (x - y) • f y

set_option maxHeartbeats 2400000

/-- Push volume forward by the graph of the continuous initial datum.
On its compact support this replaces the nonsmooth factor f(y) by a
linear coordinate. Thus ordinary smooth parametric integration applies
without any differentiability requirement on f. -/
private theorem smooth_weighted_integral {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {f : E → F} (hf : Continuous f) (hc : HasCompactSupport f)
    (g : P → E → ℝ) {U : Set P} (hu : IsOpen U)
    (hg : ∀ p ∈ U, ∀ y, ContDiffAt ℝ ∞ g.uncurry (p,y)) {p : P} (hp : p ∈ U) :
    ContDiffAt ℝ ∞ (fun q => ∫ y, g q y • f y) p ∧
    ∀ v : P, fderiv ℝ (fun q => ∫ y, g q y • f y) p v =
      ∫ y, fderiv ℝ (fun q => g q y) p v • f y := by
  let : MeasurableSpace F := borel F
  let : BorelSpace F := ⟨rfl⟩
  let j : E → E × F := fun y => (y,f y)
  let μ := (volume : Measure E).map j
  let k := tsupport f ×ˢ range f
  have hj : Continuous j := continuous_id.prodMk hf
  have hk : IsCompact k := hc.isCompact.prod (hc.isCompact_range hf)
  have he : j ⁻¹' k = tsupport f := by
    ext y
    exact ⟨fun h => h.1,fun h => ⟨h,⟨y,rfl⟩⟩⟩
  have hm : μ k ≠ ⊤ := by
    rw [show μ = (volume : Measure E).map j from rfl,Measure.map_apply hj.measurable hk.measurableSet,he]
    exact hc.isCompact.measure_ne_top
  let G : P → E × F → F := fun q z => g q z.1 • z.2
  have hd : ContDiffOn ℝ ∞ G.uncurry (U ×ˢ (univ : Set (E × F))) := by
    rintro ⟨q,y,w⟩ ⟨hq,_⟩
    apply ContDiffAt.contDiffWithinAt
    have hv : ContDiffAt ℝ ∞ (fun z : P × E × F => (z.1,z.2.1)) (q,y,w) :=
      contDiffAt_fst.prodMk (contDiffAt_snd.fst)
    exact ((hg q hq y).comp (f:=fun z : P × E × F => (z.1,z.2.1)) (q,y,w) hv).smul contDiffAt_snd.snd
  have ha : ContDiffOn ℝ ∞ G.uncurry (U ×ˢ k) := hd.mono (prod_mono_right (subset_univ _))
  have hv (b : E × F → F) (hb : Continuous b) (hz : ∀ y, b (y,0) = 0) :
      (∫ z in k, b z ∂μ) = ∫ y, b (j y) := by
    rw [setIntegral_map hk.measurableSet hb.aestronglyMeasurable hj.measurable.aemeasurable,he]
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro y hy
    have h : f y = 0 := not_ne_iff.mp fun h => hy (subset_tsupport f h)
    change b (y,f y) = 0
    rw [h,hz]
  have eq : (fun q => ∫ y, g q y • f y) =ᶠ[𝓝 p] fun q => ∫ z in k, G q z ∂μ := by
    filter_upwards [hu.mem_nhds hp] with q hq
    exact (hv (G q) (continuousOn_univ.mp (hd.continuousOn.uncurry_left _ hq))
      (fun y => smul_zero _)).symm
  have hs : ContDiffOn ℝ ∞ (fun q => ∫ z in k, G q z ∂μ) U :=
    ContDiffOn.parametric_integral (f:=G) (n:=⊤) hu hk (Subset.rfl) ha hm
  refine ⟨(hs.contDiffAt (hu.mem_nhds hp)).congr_of_eventuallyEq eq,?_⟩
  intro v
  let DG := fun z : E × F => fderiv ℝ (fun q => G q z) p
  have hD : Continuous DG := by
    apply continuousOn_univ.mp
    have d : ContDiffOn ℝ (0+1) G.uncurry (U ×ˢ (univ : Set (E × F))) := hd.of_le (by simp)
    let A := fun a : P => fun z : E × F => fderiv ℝ (fun q => G q z) a
    have hA : ContinuousOn A.uncurry (U ×ˢ univ) := (d.fderiv_left hu (n:=0)).continuousOn
    exact hA.uncurry_left _ hp
  have hder := hasFDerivAt_integral_of_contDiffOn (f:=G) (μ:=μ) (𝕜:=ℝ)
    (hu.mem_nhds hp) hk hm (Subset.rfl) (ha.of_le (by simp))
  rw [(hder.congr_of_eventuallyEq eq).fderiv,ContinuousLinearMap.integral_apply
    (show Integrable DG (μ.restrict k) from hD.continuousOn.integrableOn_of_subset_isCompact hk
      hk.measurableSet Subset.rfl hm)]
  have hg' (y : E) : DifferentiableAt ℝ (fun q => g q y) p :=
    ((hg p hp y).differentiableAt (by simp)).comp (f:=fun q => (q,y)) p
      (differentiableAt_id.prodMk (differentiableAt_const y))
  have eval (y : E) (w : F) : DG (y,w) v = fderiv ℝ (fun q => g q y) p v • w :=
    DFunLike.congr_fun ((hg' y).hasFDerivAt.smul_const w).fderiv v
  have hzero (y : E) : DG (y,0) v = 0 := by rw [eval,smul_zero]
  change (∫ z in k, DG z v ∂μ) = _
  rw [hv _ (hD.clm_apply continuous_const) hzero]
  exact integral_congr_ae (Eventually.of_forall fun y => eval y (f y))

theorem evolve_smooth {f : E → F} (hf : Continuous f) (hc : HasCompactSupport f)
    {t : ℝ} (ht : 0 < t) (x : E) :
    ContDiffAt ℝ ∞ (fun p : E × ℝ => evolve f p.2 p.1) (x,t) := by
  let g := fun p : E × ℝ => fun y : E => kernel p.2 (p.1-y)
  have ho : IsOpen {p : E × ℝ | 0 < p.2} := isOpen_lt continuous_const continuous_snd
  have h : ∀ p ∈ {p : E × ℝ | 0 < p.2}, ∀ y, ContDiffAt ℝ ∞ g.uncurry (p,y) := by
    intro p hp y
    exact (kernel_smooth hp (p.1-y)).comp
      (f:=fun z : (E × ℝ) × E => (z.1.1 - z.2,z.1.2)) (p,y)
      ((contDiffAt_fst.fst.sub contDiffAt_snd).prodMk contDiffAt_fst.snd)
  exact (smooth_weighted_integral hf hc g ho h (show (x,t) ∈ {p : E × ℝ | 0 < p.2} from ht)).1

private theorem space_derivative {f : E → F} (hf : Continuous f) (hc : HasCompactSupport f)
    {φ : E → ℝ} (hs : ContDiff ℝ ∞ φ) (x v : E) :
    fderiv ℝ (fun q => ∫ y, φ (q-y) • f y) x v =
      ∫ y, fderiv ℝ φ (x-y) v • f y := by
  let g := fun q y : E => φ (q-y)
  have h : ∀ p ∈ (univ : Set E), ∀ y, ContDiffAt ℝ ∞ g.uncurry (p,y) :=
    fun p _ y => hs.contDiffAt.comp (p,y) (contDiffAt_fst.sub contDiffAt_snd)
  have e := (smooth_weighted_integral hf hc g isOpen_univ h (mem_univ x)).2 v
  refine e.trans (integral_congr_ae (Eventually.of_forall fun y => ?_))
  have d := ((hs.differentiable (by simp) (x-y)).hasFDerivAt.comp
    (f:=fun q : E => q-y) x ((hasFDerivAt_id x).sub_const y)).fderiv
  exact congrArg (fun z : ℝ => z • f y) (DFunLike.congr_fun d v)

omit [MeasurableSpace E] [BorelSpace E] in
private theorem smooth_kernel_space {t : ℝ} (ht : 0 < t) : ContDiff ℝ ∞ (kernel (E:=E) t) :=
  contDiff_iff_contDiffAt.mpr fun x =>
    (kernel_smooth ht x).comp (f:=fun q : E => (q,t)) x (contDiffAt_id.prodMk contDiffAt_const)

theorem evolve_fderiv {f : E → F} (hf : Continuous f) (hc : HasCompactSupport f)
    {t : ℝ} (ht : 0 < t) (x v : E) :
    fderiv ℝ (evolve f t) x v = ∫ y : E, (fderiv ℝ (kernel t) (x-y) v) • f y :=
  space_derivative hf hc (smooth_kernel_space ht) x v

private theorem eval_deriv {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {φ : P → Z} (hs : ContDiff ℝ ∞ φ) (x v w : P) :
    fderiv ℝ (fun z => fderiv ℝ φ z w) x v = fderiv ℝ (fderiv ℝ φ) x v w := by
  have h : ContDiff ℝ ∞ (fderiv ℝ φ) := hs.fderiv_right (by simp)
  have e := ((h.differentiable (by simp) x).hasFDerivAt.clm_apply
    (hasFDerivAt_const (𝕜:=ℝ) w x)).fderiv
  simp only [e,ContinuousLinearMap.comp_zero,zero_add,ContinuousLinearMap.flip_apply]

theorem evolve_hessian {f : E → F} (hf : Continuous f) (hc : HasCompactSupport f)
    {t : ℝ} (ht : 0 < t) (x v w : E) :
    fderiv ℝ (fderiv ℝ (evolve f t)) x v w =
      ∫ y : E, (fderiv ℝ (fderiv ℝ (kernel t)) (x-y) v w) • f y := by
  have he : ContDiff ℝ ∞ (evolve f t) := contDiff_iff_contDiffAt.mpr fun z =>
    (evolve_smooth hf hc ht z).comp (f:=fun q : E => (q,t)) z (contDiffAt_id.prodMk contDiffAt_const)
  have hk := smooth_kernel_space (E:=E) ht
  have hw : ContDiff ℝ ∞ (fun z => fderiv ℝ (kernel t) z w) :=
    (hk.fderiv_right (m:=∞) (by simp)).clm_apply contDiff_const
  rw [← eval_deriv he,show (fun z => fderiv ℝ (evolve f t) z w) =
    (fun z => ∫ y : E, (fderiv ℝ (kernel t) (z-y) w) • f y) from funext fun z =>
      evolve_fderiv hf hc ht z w]
  refine (space_derivative hf hc hw x v).trans (integral_congr_ae (Eventually.of_forall fun y => ?_))
  exact congrArg (fun z : ℝ => z • f y) (eval_deriv hk (x-y) v w)

/-- The heat equation for compactly supported continuous vector-valued
data, with the Euclidean trace computed in any orthonormal basis. -/
theorem evolve_heat {f : E → F} (hf : Continuous f) (hc : HasCompactSupport f)
    {t : ℝ} (ht : 0 < t) (x : E) {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ E) :
    HasDerivAt (fun s => evolve f s x)
      (∑ i, fderiv ℝ (fderiv ℝ (evolve f t)) x (e i) (e i)) t := by
  let g := fun s : ℝ => fun y : E => kernel s (x-y)
  have h : ∀ s ∈ Ioi (0:ℝ), ∀ y, ContDiffAt ℝ ∞ g.uncurry (s,y) := by
    intro s hs y
    exact (kernel_smooth hs (x-y)).comp (f:=fun z : ℝ × E => (x-z.2,z.1))
      (s,y) ((contDiffAt_const.sub contDiffAt_snd).prodMk contDiffAt_fst)
  obtain ⟨ha,hb⟩ := smooth_weighted_integral hf hc g isOpen_Ioi h (show t ∈ Ioi (0:ℝ) from ht)
  have ha' := (ha.differentiableAt (by simp)).hasFDerivAt.hasDerivAt
  rw [hb 1] at ha'
  let a := fun i : ι => fun y : E => fderiv ℝ (fderiv ℝ (kernel t)) (x-y) (e i) (e i)
  have hi (i : ι) : Integrable (fun y : E => a i y • f y) := by
    have hk : ContDiff ℝ ∞ (fderiv ℝ (fderiv ℝ (kernel (E:=E) t))) :=
      ((smooth_kernel_space ht).fderiv_right (m:=∞) (by simp)).fderiv_right (by simp)
    have hc' : Continuous (a i) :=
      ((hk.continuous.comp (continuous_const.sub continuous_id)).clm_apply continuous_const).clm_apply
        continuous_const
    exact (hc'.smul hf).integrable_of_hasCompactSupport hc.smul_left
  have eq : (∫ y : E, fderiv ℝ (fun q => g q y) t 1 • f y) =
      ∑ i, fderiv ℝ (fderiv ℝ (evolve f t)) x (e i) (e i) := by
    calc
      _ = ∫ y : E, ∑ i, a i y • f y := by
        apply integral_congr_ae
        filter_upwards with y
        have he : fderiv ℝ (fun q => g q y) t 1 = ∑ i, a i y :=
          ((kernel_heat ht (x-y) e).differentiableAt.hasFDerivAt.hasDerivAt).unique
            (kernel_heat ht (x-y) e)
        rw [he,Finset.sum_smul]
      _ = ∑ i, ∫ y : E, a i y • f y :=
        integral_finsetSum Finset.univ (f:=fun i y => a i y • f y) (fun i _ => hi i)
      _ = _ := Finset.sum_congr rfl fun i _ => (evolve_hessian hf hc ht x (e i) (e i)).symm
  rw [← eq]
  exact ha'

end ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parametrix
end
