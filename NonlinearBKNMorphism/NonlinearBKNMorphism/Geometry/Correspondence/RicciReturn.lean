import NonlinearBKNMorphism.Geometry.Correspondence.RicciHamiltonian

/-!
# Rigidity of an imaginary return

If real time preserves an Einstein metric of positive Ricci curvature,
the log volume potential decreases strictly along the imaginary flow
away from fixed points. Preservation of volume at imaginary time one
therefore forces the entire complex flow to be trivial.
-/

noncomputable section
open NonlinearHodge.PaperGeometry NzLean.NonlinearHarmonicMetrics.Definition520
open Filter Set
open scoped Manifold ContDiff Topology
universe u

namespace NonlinearBKNMorphism.RicciGenerator
open Graphs.Suspension.PathCover ProjectiveMonodromy

attribute [local instance] structureAction
set_option maxHeartbeats 500000

variable {K : KahlerBase.{u}} (L : ReductiveOfKahlerType K)
  (v : L.G.Lie) (k : L.Y.carrier → ℝ)

theorem ratio_add (s t : ℂ) (y : L.Y.carrier) :
    ratio L v k (s+t) y = ratio L v k s (flow L v t y) + ratio L v k t y := by
  have he : flow L v (s+t) = flow L v s ∘ flow L v t := funext fun _ => flow_add L v s t _
  have ha (r : ℂ) : MDifferentiable 𝓘(ℂ,L.Y.model) 𝓘(ℂ,L.Y.model) (flow L v r) :=
    actionHol L _
  unfold ratio
  rw [he,SuspendedMetric.jac_comp L.Y y (ha s _) (ha t y),
    logJac_comp (flow_injective L v s _) (flow_injective L v t y),Function.comp_apply]
  ring

theorem potential_period (hi : ∀ y, ratio L v k Complex.I y = 0) (y : L.Y.carrier) :
    potential L v k (flow L v Complex.I y) = potential L v k y := by
  unfold potential
  have h (w : ℂ) : ratio L v k w (flow L v Complex.I y) = ratio L v k w y := by
    have e := ratio_add L v k w Complex.I y
    rw [add_comm,ratio_add,hi,hi,zero_add,add_zero] at e
    exact e.symm
  simp_rw [h]

theorem periodic_deriv_zero {f : ℝ → ℝ} (hp : ∀ t, f (t+1) = f t)
    (hd : ∀ t, DifferentiableAt ℝ f t ∧ deriv f t ≤ 0) : deriv f 0 = 0 := by
  have hm : Antitone f := antitone_of_deriv_nonpos (fun t => (hd t).1) (fun t => (hd t).2)
  have hp' := hp (-1)
  rw [neg_add_cancel] at hp'
  have he : f =ᶠ[𝓝 0] fun _ => f 0 := by
    filter_upwards [Icc_mem_nhds (show (-1 : ℝ) < 0 by norm_num) zero_lt_one] with t ht
    exact le_antisymm ((hm ht.1).trans hp'.symm.le)
      ((by simpa using (hp 0).symm.le : f 0 ≤ f 1).trans (hm ht.2))
  rw [he.deriv_eq,deriv_const]

end NonlinearBKNMorphism.RicciGenerator

namespace NonlinearBKNMorphism.Graphs.Suspension.PathCover.RicciVolume

open ProjectiveMonodromy RicciGenerator HarmonicMetric.DetMetric Coupling.Global Subfibrations
open private back_center from NonlinearBKNMorphism.Geometry.Correspondence.MomentChart

attribute [local instance] structureAction tensorAction realModel realTower realManifold
set_option maxHeartbeats 1100000

variable {K : KahlerBase.{u}} (L : ReductiveOfKahlerType K)
  (g : SuspendedMetric.Tensor L.Y) (m : SuspendedMetric.Kahler L.Y g)
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  (b : E ≃ₗ[ℂ] L.Y.model)
  (v : L.G.Lie)

local notation "Y" => L.Y.carrier
local notation "V" => L.Y.model
local notation "J" => 𝓘(ℂ,V)
local notation "U" => potential L v (logVolume L g b)

include m in
theorem ratio_zero_of_isometry {t : ℂ} (ht : L.G.param 1 (t • v) ∈ stabilizer L g)
    (y : Y) : ratio L v (logVolume L g b) t y = 0 := by
  have h : L.G.param 1 (t • v) ∈ metricStabilizer L.G L.Y L.action g := by
    rw [← sameStabilizer]
    exact ht
  unfold ratio
  rw [← (logVolume_pull L g m b _ (flow_injective L v t y)).1]
  apply sub_eq_zero.mpr
  apply congrArg (Real.log ∘ weight)
  exact funext (fun a => funext fun w => h y (b a) (b w))

variable {l : ℝ} (hl : 0 < l) (ke : EinsteinFrame L g b l)
  (ht : ∀ (t : ℝ) (y : L.Y.carrier), ratio L v (logVolume L g b) (t : ℂ) y = 0)

include m hl ke ht

theorem potential_decreasing (p : Y) (s : ℝ) :
    let f := fun t : ℝ => U (flow L v (t • Complex.I) p)
    let y := flow L v (s • Complex.I) p
    DifferentiableAt ℝ f s ∧ deriv f s ≤ 0 ∧
      (deriv f s = 0 → field L v y (chartAt V y y) = 0) := by
  let f := fun t : ℝ => U (flow L v (t • Complex.I) p)
  let y := flow L v (s • Complex.I) p
  let e := chartAt V y
  let Z := field L v y (e y)
  have hy : y ∈ e.source := mem_chart_source V y
  have hx := e.map_source hy
  obtain ⟨hu,hu'⟩ := potential_chart L v (logVolume L g b) y hx
    (fun _ hz => localDensity_smooth L g m b y hz) ht
  have hline : HasDerivAt (fun t : ℝ => t • Complex.I) Complex.I s := by
    simpa using (hasDerivAt_id' s).smul_const Complex.I
  have hflow : HasDerivAt (fun t : ℝ => e (flow L v (t • Complex.I) p)) (Complex.I • Z) s := by
    have he := (flow_chart_deriv L v y p (s • Complex.I) hy).hasFDerivAt.restrictScalars ℝ
    have hh := he.comp_hasDerivAt_of_eq s hline rfl
    exact hh
  have hd : HasDerivAt f (fderiv ℝ (U ∘ e.symm) (e y) (Complex.I • Z)) s := by
    apply (((hu.differentiableAt (by simp)).hasFDerivAt).comp_hasDerivAt s hflow).congr_of_eventuallyEq
    have hc := (flow_holomorphic L v p (s • Complex.I)).continuousAt.comp
      (f := fun t : ℝ => t • Complex.I) hline.continuousAt
    filter_upwards [hc.eventually (e.open_source.eventually_mem hy)] with t h
      using congrArg U (e.left_inv h).symm
  have he (u : V) : D V V e.symm (e y) u = u := back_center L y u
  have hm : ∀ᶠ z in 𝓝 (e y), MDifferentiableAt J J e.symm z := by
    filter_upwards [e.open_target.mem_nhds hx] with z hz
      using (mdifferentiable_chart (I := J) y).symm.mdifferentiableAt hz
  have hi : Function.Injective (D V V e.symm (e y)) := by
    intro a c h
    rwa [he,he] at h
  have hq := ke e.symm (e y) hm hi Z (Complex.I • Z)
  rw [he,he,e.left_inv hy,m.smul,Complex.mul_im,Complex.I_re,Complex.I_im,
    zero_mul,one_mul,zero_add] at hq
  have hgerm : localDensity L (logVolume L g b) y =ᶠ[𝓝 (e y)] fun x =>
      Real.log (weight (fun a c => g.eval (e.symm x,
        D V V e.symm x (b a),D V V e.symm x (b c)))) := by
    filter_upwards [e.open_target.mem_nhds hx] with z hz using logVolume_chart L g m b y hz
  have heq : -(4 * Real.pi)⁻¹ * deriv f s = l * (g.eval (y,Z,Z)).re := by
    rw [hd.deriv,hu',levi_congr hgerm]
    exact hq
  refine ⟨hd.differentiableAt,?_⟩
  change deriv f s ≤ 0 ∧ (deriv f s = 0 → Z = 0)
  by_cases hz : Z = 0
  · refine ⟨?_,fun _ => hz⟩
    rw [hd.deriv,hz,smul_zero,map_zero]
  have hp := mul_pos hl (m.positive y Z hz)
  have hn : deriv f s < 0 := by
    apply lt_of_not_ge
    intro h
    rw [← heq] at hp
    exact hp.not_ge (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) h)
  exact ⟨hn.le,fun h => False.elim (hn.ne h)⟩

theorem fixed_of_imaginary_return
    (hi : ∀ y, ratio L v (logVolume L g b) Complex.I y = 0) (y : Y) (z : ℂ) :
    flow L v z y = y := by
  let f := fun t : ℝ => U (flow L v (t • Complex.I) y)
  have hp (t : ℝ) : f (t+1) = f t := by
    unfold f
    rw [add_smul,one_smul,add_comm,flow_add]
    exact potential_period L v _ hi _
  have hd := potential_decreasing L g m b v hl ke ht y
  have hz : deriv f 0 = 0 :=
    periodic_deriv_zero hp (fun t => ⟨(hd t).1,(hd t).2.1⟩)
  have he := (hd 0).2.2 hz
  change field L v (flow L v ((0 : ℝ) • Complex.I) y)
    (chartAt V (flow L v ((0 : ℝ) • Complex.I) y) (flow L v ((0 : ℝ) • Complex.I) y)) = 0 at he
  rw [zero_smul,flow_zero] at he
  exact flow_fixed L v y y (mem_chart_source V y) he z

end NonlinearBKNMorphism.Graphs.Suspension.PathCover.RicciVolume
