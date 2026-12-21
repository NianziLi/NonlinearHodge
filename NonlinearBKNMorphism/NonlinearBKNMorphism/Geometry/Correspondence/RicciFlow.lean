import NonlinearBKNMorphism.Geometry.Correspondence.RicciGenerator
import NonlinearBKNMorphism.Geometry.Correspondence.RicciLogJac
import NonlinearBKNMorphism.Geometry.Correspondence.OrbitContraction

/-!
# Log volume of the complexified flow

Write a volume using the preferred frames on the manifold. In a chart
the ratio of its pullback to itself is the ratio of chart densities
times the squared modulus of the spatial Jacobian.
-/

noncomputable section
namespace NonlinearBKNMorphism.RicciGenerator

open NonlinearHodge.PaperGeometry NzLean.NonlinearHarmonicMetrics.Definition520
open Graphs.Suspension.PathCover ProjectiveMonodromy
open Filter
open scoped Manifold ContDiff Topology
open private param_chart_analytic from NonlinearBKNMorphism.Geometry.Correspondence.CompactChart

universe u
attribute [local instance] structureAction realModel realTower realManifold
set_option maxHeartbeats 700000

variable {K : KahlerBase.{u}} (L : ReductiveOfKahlerType K)
  (v : L.G.Lie) (k : L.Y.carrier → ℝ) (p : L.Y.carrier)

local notation "Y" => L.Y.carrier
local notation "V" => L.Y.model
local notation "J" => 𝓘(ℂ,V)
local notation "e" => chartAt V p

def coordinates (z : ℂ × V) : V := e (flow L v z.1 ((e).symm z.2))

def frame (x : V) : V →L[ℂ] V := mfderiv J J (e).symm x

def localDensity (x : V) := k ((e).symm x) + logJac (frame L p x)

def ratio (t : ℂ) (y : Y) :=
  k (flow L v t y) + logJac (SuspendedMetric.jac L.Y (flow L v t) y) - k y

def potential (y : Y) := deriv (fun t : ℝ => ratio L v k (t • Complex.I) y) 0

theorem flow_injective (t : ℂ) (y : Y) :
    Function.Injective (SuspendedMetric.jac L.Y (flow L v t) y) := by
  let a (s : ℂ) := flow L v s
  have ha (s : ℂ) : MDifferentiable J J (a s) := actionHol L _
  have h : a (-t) ∘ a t = id := by
    funext z
    change flow L v (-t) (flow L v t z) = z
    rw [← flow_add, neg_add_cancel,flow_zero]
  have hd := SuspendedMetric.jac_comp L.Y y (ha (-t) (a t y)) (ha t y)
  rw [h,SuspendedMetric.jac_id] at hd
  exact Function.LeftInverse.injective (g := SuspendedMetric.jac L.Y (a (-t)) (a t y))
    fun w => DFunLike.congr_fun hd.symm w


theorem frame_injective {x : L.Y.model} (hx : x ∈ (chartAt L.Y.model p).target) : Function.Injective (frame L p x) := by
  have hc := (mdifferentiable_chart (I := J) p).symm.mdifferentiableAt hx
  have hm := (mdifferentiable_chart (I := J) p).mdifferentiableAt ((e).map_target hx)
  have hg : e ∘ (e).symm =ᶠ[𝓝 x] id := by
    filter_upwards [(e).open_target.mem_nhds hx] with y hy using (e).right_inv hy
  have hd := mfderiv_comp x hm hc
  rw [hg.mfderiv_eq,mfderiv_id] at hd
  exact Function.LeftInverse.injective (g := mfderiv J J (e) ((e).symm x))
    fun w => DFunLike.congr_fun hd.symm w

theorem coordinates_zero {x : L.Y.model} (hx : x ∈ (chartAt L.Y.model p).target) : coordinates L v p (0,x) = x := by
  change (e) (flow L v 0 ((e).symm x)) = x
  rw [flow_zero,(e).right_inv hx]

theorem spatialDet_zero {x : L.Y.model} (hx : x ∈ (chartAt L.Y.model p).target) : spatialDet (coordinates L v p) (0,x) = 1 := by
  have h : (fun y => coordinates L v p (0,y)) =ᶠ[𝓝 x] id := by
    filter_upwards [(e).open_target.mem_nhds hx] with y hy using coordinates_zero L v p hy
  change LinearMap.det (fderiv ℂ (fun y => coordinates L v p (0,y)) x).toLinearMap = 1
  rw [h.fderiv_eq,fderiv_id]
  exact LinearMap.det_id

theorem coordinates_analytic {x : L.Y.model} (hx : x ∈ (chartAt L.Y.model p).target) : AnalyticAt ℂ (coordinates L v p) (0,x) := by
  let b : ℂ × V →L[ℂ] V × L.G.Lie := (ContinuousLinearMap.snd ℂ ℂ V).prod
    ((ContinuousLinearMap.fst ℂ ℂ V).smulRight v)
  have hy : L.act (L.G.param 1 (b (0,x)).2) ((e).symm x) ∈ (e).source := by
    change flow L v 0 ((e).symm x) ∈ (e).source
    rw [flow_zero]
    exact (e).map_target hx
  exact (param_chart_analytic L p 1 x _ hx hy).comp (f := b) (b.analyticAt (0,x))

theorem ratio_chart {x : L.Y.model} (hx : x ∈ (chartAt L.Y.model p).target) {t : ℂ} (ht : flow L v t ((e).symm x) ∈ (e).source) :
    ratio L v k t ((e).symm x) =
      localDensity L k p (coordinates L v p (t,x)) +
        Real.log (‖spatialDet (coordinates L v p) (t,x)‖ ^ 2) - localDensity L k p x := by
  let a := flow L v t
  let F := a ∘ (e).symm
  let b := (e) ∘ F
  have ha : MDifferentiable J J a := actionHol L _
  have hq := (mdifferentiable_chart (I := J) p).symm.mdifferentiableAt hx
  have hF : MDifferentiableAt J J F x := (ha _).comp _ hq
  have hb : MDifferentiableAt J J b x :=
    ((mdifferentiable_chart (I := J) p).mdifferentiableAt ht).comp x hF
  have hs : MDifferentiableAt J J (e).symm (b x) :=
    (mdifferentiable_chart (I := J) p).symm.mdifferentiableAt ((e).map_source ht)
  have he : (e).symm ∘ b =ᶠ[𝓝 x] F := by
    filter_upwards [hF.continuousAt.eventually ((e).open_source.eventually_mem ht)]
      with y hy using (e).left_inv hy
  have hd := he.mfderiv_eq (I := J) (I' := J)
  rw [mfderiv_comp x hs hb, mfderiv_eq_fderiv,
    show mfderiv J J F x = _ from mfderiv_comp x (ha _) hq] at hd
  have hj := logJac_square (flow_injective L v t ((e).symm x)) (frame_injective L p hx)
    (frame_injective L p ((e).map_source ht)) (D := fderiv ℂ b x) hd.symm
  change k (F x) + logJac (SuspendedMetric.jac L.Y a ((e).symm x)) - k ((e).symm x) =
    (k ((e).symm (b x)) + logJac (frame L p (b x))) + logJac (fderiv ℂ b x) -
      (k ((e).symm x) + logJac (frame L p x))
  rw [show (e).symm (b x) = F x from he.self_of_nhds]
  change logJac (SuspendedMetric.jac L.Y a ((e).symm x)) + logJac (frame L p x) =
    logJac (frame L p (b x)) + logJac (fderiv ℂ b x) at hj
  rw [add_assoc (k (F x)),← hj]
  ring

theorem ratio_deriv {x : L.Y.model} (hx : x ∈ (chartAt L.Y.model p).target) (hk : ContDiffAt ℝ ∞ (localDensity L k p) x) (d : ℂ) :
    HasDerivAt (fun t : ℝ => ratio L v k (t • d) ((e).symm x))
      (fderiv ℝ (localDensity L k p) x (d • field L v p x) +
        2 * (d * divergence (coordinates L v p) x).re) 0 := by
  have ha := coordinates_analytic L v p hx
  have hc : DifferentiableAt ℂ (fun t : ℂ => (t,x)) 0 :=
    differentiableAt_id.prodMk (differentiableAt_const _)
  have hF : HasDerivAt (fun t => coordinates L v p (t,x)) (field L v p x) 0 :=
    (ha.differentiableAt.comp 0 (g := coordinates L v p) hc).hasDerivAt
  have hg := (((spatialDet_smooth ha).differentiableAt (by simp)).comp 0 hc).hasDerivAt
  apply (deriv_variation (hk.differentiableAt (by simp)) hF
    (coordinates_zero L v p hx) hg (spatialDet_zero L v p hx) d).congr_of_eventuallyEq
  have hp : flow L v 0 ((e).symm x) ∈ (e).source := by
    rw [flow_zero]
    exact (e).map_target hx
  have ht : Tendsto (fun t : ℝ => t • d) (𝓝 0) (𝓝 (0 : ℂ)) := by
    have h : ContinuousAt (fun t : ℝ => t • d) 0 := continuousAt_id.smul continuousAt_const
    have h' : Tendsto (fun t : ℝ => t • d) (𝓝 0) (𝓝 ((0 : ℝ) • d)) := h
    rwa [zero_smul] at h'
  filter_upwards [ht.eventually ((flow_holomorphic L v ((e).symm x) 0).continuousAt.eventually
    ((e).open_source.eventually_mem hp))] with t h using ratio_chart L v k p hx h

theorem potential_chart {x : L.Y.model} (hx : x ∈ (chartAt L.Y.model p).target)
    (hk : ∀ z ∈ (e).target, ContDiffAt ℝ ∞ (localDensity L k p) z)
    (ht : ∀ (t : ℝ) (y : Y), ratio L v k (t : ℂ) y = 0) :
    ContDiffAt ℝ ∞ (potential L v k ∘ (e).symm) x ∧ ∀ a : V,
      fderiv ℝ (potential L v k ∘ (e).symm) x a =
        Subfibrations.levi (localDensity L k p) x ![field L v p x,a] := by
  let F := coordinates L v p
  let Z := field L v p
  let q := divergence F
  have hZ : ContDiffAt ℂ ∞ Z x := time_smooth (f := F)
    (coordinates_analytic L v p hx).contDiffAt
  have hq : ContDiffAt ℂ ∞ q x := time_smooth (spatialDet_smooth (coordinates_analytic L v p hx))
  have h₁ : ∀ᶠ y in 𝓝 x, fderiv ℝ (localDensity L k p) y (Z y) + 2 * (q y).re = 0 := by
    filter_upwards [(e).open_target.mem_nhds hx] with y hy
    have hd := ratio_deriv L v k p hy (hk y hy) 1
    have he : (fun t : ℝ => ratio L v k (t • (1 : ℂ)) ((e).symm y)) = fun _ => (0 : ℝ) := by
      funext t
      rw [Complex.real_smul,mul_one,ht]
    rw [he,one_smul,one_mul] at hd
    exact hd.unique (hasDerivAt_const 0 0)
  have h₂ : potential L v k ∘ (e).symm =ᶠ[𝓝 x] variation (localDensity L k p) Z q := by
    filter_upwards [(e).open_target.mem_nhds hx] with y hy
    have hd := (ratio_deriv L v k p hy (hk y hy) Complex.I).deriv
    rw [Complex.mul_re,Complex.I_re,Complex.I_im,zero_mul,one_mul,zero_sub,
      mul_neg,← sub_eq_add_neg] at hd
    exact hd
  refine ⟨(variation_smooth (hk x hx) (hZ.restrict_scalars ℝ)
    (hq.restrict_scalars ℝ)).congr_of_eventuallyEq h₂,fun a => ?_⟩
  rw [h₂.fderiv_eq]
  exact variation_deriv (hk x hx) (hZ.differentiableAt (by simp))
    (hq.differentiableAt (by simp)) h₁ a

end NonlinearBKNMorphism.RicciGenerator
