import NonlinearBKNMorphism.Geometry.Correspondence.FundamentalOrbit
import NonlinearBKNMorphism.Geometry.Correspondence.SuspendedKahler
import NonlinearBKNMorphism.Geometry.Correspondence.PullMomentPlane
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-!
# The Hamiltonian equation in the standard fiber charts

Write the holomorphic infinitesimal action in a fixed chart and pull
back the negative of the real Kähler form along the inverse chart.
The sign is the one required by the inverse-action convention for the
comoment. This gives the inputs for the linearization of a moment plane.
-/

noncomputable section

open NonlinearHodge.PaperGeometry NzLean.NonlinearHarmonicMetrics.Definition520
open NonlinearBKNMorphism.Coupling NonlinearBKNMorphism.Coupling.Global
open NonlinearBKNMorphism.Graphs.Suspension.PathCover
open Filter Set
open scoped Manifold ContDiff Topology

namespace NonlinearBKNMorphism.ProjectiveMonodromy

universe u

attribute [local instance] realModel realTower realManifold

variable {K : KahlerBase.{u}} (L : ReductiveOfKahlerType K)
local notation "V" => ComplexManifold.model (ReductiveOfKahlerType.Y L)
local notation "Y" => ComplexManifold.carrier (ReductiveOfKahlerType.Y L)
local notation "J" => 𝓘(ℂ,V)
local notation "RI" => 𝓘(ℝ,V)

variable (p : L.Y.carrier)

private theorem back_deriv {x : V} (hx : x ∈ (chartAt V p).target) (u : V) :
    D V V (chartAt V p).symm x u = fderiv ℂ (chartAt V ((chartAt V p).symm x) ∘ (chartAt V p).symm) x u := by
  have hr := (mdifferentiable_chart (I := RI) p).symm.mdifferentiableAt hx
  have hc := (mdifferentiable_chart (I := J) p).symm.mdifferentiableAt hx
  have hd : DifferentiableAt ℂ (chartAt V ((chartAt V p).symm x) ∘ (chartAt V p).symm) x :=
    mdifferentiableAt_iff_differentiableAt.mp
      (((mdifferentiable_chart (I := J) ((chartAt V p).symm x)).mdifferentiableAt
        (mem_chart_source _ _)).comp x hc)
  unfold D mfderiv
  rw [ite_eq_left hr]
  change fderivWithin ℝ (chartAt V ((chartAt V p).symm x) ∘ (chartAt V p).symm) (range (id : V → V)) x u = _
  rw [range_id,fderivWithin_univ]
  exact DFunLike.congr_fun (hd.hasFDerivAt.restrictScalars ℝ).fderiv _

private theorem back_center (u : V) : D V V (chartAt V p).symm ((chartAt V p) p) u = u := by
  have hp := mem_chart_source V p
  have ht := (chartAt V p).map_source hp
  have hg : (chartAt V p) ∘ (chartAt V p).symm =ᶠ[𝓝 ((chartAt V p) p)] id := by
    filter_upwards [(chartAt V p).open_target.mem_nhds ht] with x hx using (chartAt V p).right_inv hx
  rw [back_deriv L p ht,(chartAt V p).left_inv hp,hg.fderiv_eq,fderiv_id]
  rfl

set_option maxHeartbeats 600000 in
/-- The coordinate field at a moving point is the same tangent vector
when measured in that point's own preferred chart. -/
theorem back_field (v : L.G.Lie) {x : V} (hx : x ∈ (chartAt V p).target) :
    D V V (chartAt V p).symm x (field L v p x) =
      field L v ((chartAt V p).symm x) (chartAt V ((chartAt V p).symm x) ((chartAt V p).symm x)) := by
  let y := (chartAt V p).symm x
  let q := chartAt V y
  let c := fun t : ℂ => flow L v t y
  have hy : c 0 ∈ (chartAt V p).source := by
    unfold c
    rw [flow_zero]
    exact (chartAt V p).map_target hx
  have ht : HasDerivAt (fun t => (chartAt V p) (c t)) (field L v p x) 0 := by
    have h := flow_chart_deriv L v p y 0 hy
    rw [flow_zero,show (chartAt V p) y = x from (chartAt V p).right_inv hx] at h
    exact h
  have hd : HasFDerivAt (q ∘ (chartAt V p).symm) (fderiv ℂ (q ∘ (chartAt V p).symm) x) ((chartAt V p) (c 0)) := by
    have h : (chartAt V p) (c 0) = x := by
      unfold c
      rw [flow_zero]
      exact (chartAt V p).right_inv hx
    rw [h]
    exact (mdifferentiableAt_iff_differentiableAt.mp
      (((mdifferentiable_chart (I := J) y).mdifferentiableAt (mem_chart_source V y)).comp x
       ((mdifferentiable_chart (I := J) p).symm.mdifferentiableAt hx))).hasFDerivAt
  have hg : (fun t => q (c t)) =ᶠ[𝓝 (0 : ℂ)] (q ∘ (chartAt V p).symm) ∘ (fun t => (chartAt V p) (c t)) := by
    filter_upwards [(flow_holomorphic L v y 0).continuousAt.eventually
      ((chartAt V p).open_source.eventually_mem hy)] with t h
    exact congrArg q ((chartAt V p).left_inv h).symm
  have hp := ((hd.comp_hasDerivAt 0 ht).congr_of_eventuallyEq hg).deriv
  rw [back_deriv L p hx]
  change _ = field L v y (chartAt V y y)
  refine hp.symm.trans ?_
  rw [field,(chartAt V y).left_inv (mem_chart_source _ _)]

variable {form : SuspendedMetric.Tensor L.Y} (h : SuspendedMetric.Kahler L.Y form)

/-- Negative of the Kähler form, in a single holomorphic coordinate chart. -/
def momentChartForm (x : V) : V →L[ℝ] V →L[ℝ] ℝ :=
  -(LinearMap.toContinuousLinearMap (LinearMap.toContinuousLinearMap.toLinearMap.comp
    (Graphs.Hamiltonian.bilinear (plot h.asTwoForm (chartAt V p).symm x))))

theorem momentChartForm_apply (x u w : V) :
    momentChartForm L p h x u w = -(form.eval
      ((chartAt V p).symm x,D V V (chartAt V p).symm x u,D V V (chartAt V p).symm x w)).im := by
  change -(plot h.asTwoForm (chartAt V p).symm x ![u,w]) = _
  rw [plot_eval,h.form_apply]

theorem momentChartForm_smooth : ContDiffOn ℝ ∞ (momentChartForm L p h) (chartAt V p).target := by
  have hh := (mdifferentiable_chart (I := J) p).symm.1
  have ht := (h.plot_regular (chartAt V p).open_target (chartAt V p).symm hh).1
  apply contDiffOn_clm_apply.mpr
  intro u
  apply contDiffOn_clm_apply.mpr
  intro w
  exact (((ContinuousAlternatingMap.apply ℝ V ℝ ![u,w]).contDiff.comp_contDiffOn ht)).neg

private theorem center_apply (u w : V) :
    momentChartForm L p h ((chartAt V p) p) u w = -(form.eval (p,u,w)).im := by
  rw [momentChartForm_apply,back_center,back_center,(chartAt V p).left_inv (mem_chart_source _ _)]

theorem momentChartForm_nondegenerate (u : V) (hu : momentChartForm L p h ((chartAt V p) p) u = 0) :
    u = 0 := by
  by_contra hn
  have hd := DFunLike.congr_fun hu (Complex.I • u)
  rw [center_apply,h.smul] at hd
  have hz : (form.eval (p,u,u)).re = 0 := by simpa using hd
  exact (h.positive p u hn).ne hz.symm

theorem momentChartForm_I (u w : V) :
    momentChartForm L p h ((chartAt V p) p) (Complex.I • u) (Complex.I • w) =
      momentChartForm L p h ((chartAt V p) p) u w := by
  rw [center_apply,center_apply,h.smul,h.hermitian p (Complex.I • u),h.smul]
  simp [Complex.mul_re,Complex.mul_im]
  have hd := congrArg Complex.im (h.hermitian p u w).symm
  apply neg_eq_iff_eq_neg.mp
  simpa [Complex.star_def] using hd

theorem momentChartForm_equation (v : L.G.Lie) {f : Y → ℝ}
    (hf : ContMDiff RI 𝓘(ℝ,ℝ) ∞ f)
    (hf' : ∀ y (w : V), mfderiv RI 𝓘(ℝ,ℝ) f y w =
      -(form.eval (y,field L v y (chartAt V y y),w)).im)
    {x : V} (hx : x ∈ (chartAt V p).target) :
    fderiv ℝ (f ∘ (chartAt V p).symm) x = momentChartForm L p h x (field L v p x) := by
  have hb := (mdifferentiable_chart (I := RI) p).symm.mdifferentiableAt hx
  have hd := mfderiv_comp x (hf.mdifferentiable (by simp) _) hb
  rw [mfderiv_eq_fderiv] at hd
  apply ContinuousLinearMap.ext
  intro w
  refine (DFunLike.congr_fun hd w).trans ?_
  rw [momentChartForm_apply,back_field L p v hx]
  exact hf' _ _

theorem momentChartForm_data (v : L.G.Lie) {f : Y → ℝ}
    (hf : ContMDiff RI 𝓘(ℝ,ℝ) ∞ f)
    (hf' : ∀ y (w : V), mfderiv RI 𝓘(ℝ,ℝ) f y w =
      -(form.eval (y,field L v y (chartAt V y y),w)).im) :
    let e := chartAt V p
    let Ω := momentChartForm L p h
    ContDiffAt ℝ 2 (f ∘ e.symm) (e p) ∧
    DifferentiableAt ℝ Ω (e p) ∧
    (∀ᶠ x in 𝓝 (e p), fderiv ℝ (f ∘ e.symm) x = Ω x (field L v p x)) ∧
    (∀ u, Ω (e p) u = 0 → u = 0) ∧
    (∀ u w, Ω (e p) (Complex.I • u) (Complex.I • w) = Ω (e p) u w) := by
  let e := chartAt V p
  have hn := e.open_target.mem_nhds (e.map_source (mem_chart_source V p))
  have hb := (contMDiffOn_chart_symm (I := RI) (x := p) (n := ∞)).contMDiffAt hn
  refine ⟨(contMDiffAt_iff_contDiffAt.mp ((hf _).comp (e p) hb)).of_le (by simp),
    ((momentChartForm_smooth L p h).contDiffAt hn).differentiableAt (by simp),?_,
    momentChartForm_nondegenerate L p h,momentChartForm_I L p h⟩
  filter_upwards [hn] with x hx using momentChartForm_equation L p h v hf hf' hx

end NonlinearBKNMorphism.ProjectiveMonodromy

namespace NonlinearBKNMorphism.Graphs.Suspension.PathCover

universe u z
attribute [local instance] structureAction tensorAction realModel realTower realManifold
open NonlinearBKNMorphism.ProjectiveMonodromy

variable {K : KahlerBase.{u}} (L : ReductiveOfKahlerType K)
    (form : SuspendedMetric.Tensor L.Y)
    (H : PathCover K → L.G.Points ⧸ stabilizer L form)

@[instance_reducible] private def momentQuotient {G' : Type*} [Group G'] (K' : Subgroup G') :
    MulAction G' (G' ⧸ K') := inferInstance

local instance momentAction : MulAction L.G.Points (L.G.Points ⧸ stabilizer L form) :=
  momentQuotient _

local notation "M" => (Slot L.G.n → ℂ)
local notation "V" => ComplexManifold.model (ReductiveOfKahlerType.Y L)
local notation "Y" => ComplexManifold.carrier (ReductiveOfKahlerType.Y L)
local notation "K₀" => stabilizer L form

namespace ReductionData

variable {L form H} {eqv : ∀ γ : K.PiOne, ∀ p : PathCover K, H (γ • p) = L.ρ γ • H p}
    {Z : Type z} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [TopologicalSpace (stabilizer L form)] [ChartedSpace Z (stabilizer L form)]
    [FiniteDimensional ℝ Z] [LieGroup 𝓘(ℝ,Z) ∞ (stabilizer L form)] [CompactSpace (stabilizer L form)]
    (R : ReductionData L form H eqv (Z := Z))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace L.G.Points] [ChartedSpace E L.G.Points]
    [IsManifold 𝓘(ℂ,E) 1 L.G.Points]

include R in
/-- A single global Hamiltonian gives all the standard-chart data needed
for `pull_moment_plane`, for every point of the reference fiber. -/
theorem exists_moment_chart (h : SuspendedMetric.Kahler L.Y form)
    (hcoord : MDifferentiable 𝓘(ℂ,E) 𝓘(ℂ,M) L.G.coord)
    (hH : ContMDiff 𝓘(ℝ,Z) 𝓘(ℝ,E) ∞ (fun k : K₀ => k.val))
    (v : L.G.Lie) (hv : L.G.Tangent (metricStabilizer L.G L.Y L.action form) v.val) :
    ∃ f : Y → ℝ, ContMDiff 𝓘(ℝ,V) 𝓘(ℝ,ℝ) ∞ f ∧
      ∀ p : Y,
      let e := chartAt V p
      ∃ Ω : V → V →L[ℝ] V →L[ℝ] ℝ,
        ContDiffAt ℝ 2 (f ∘ e.symm) (e p) ∧
        DifferentiableAt ℝ Ω (e p) ∧
        (∀ᶠ x in 𝓝 (e p), fderiv ℝ (f ∘ e.symm) x = Ω x (field L v p x)) ∧
        (∀ u, Ω (e p) u = 0 → u = 0) ∧
        (∀ u w, Ω (e p) (Complex.I • u) (Complex.I • w) = Ω (e p) u w) := by
  obtain ⟨a,hf,heq⟩ := R.exists_hamiltonian hcoord hH v hv
  exact ⟨fun z => R.action.μ z a,hf,fun p =>
    ⟨momentChartForm L p h,momentChartForm_data L p h v hf heq⟩⟩

end ReductionData

end NonlinearBKNMorphism.Graphs.Suspension.PathCover
