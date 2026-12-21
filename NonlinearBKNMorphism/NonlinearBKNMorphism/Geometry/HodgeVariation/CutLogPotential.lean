import NonlinearBKNMorphism.Geometry.HodgeVariation.CurvatureDensity
import NonlinearBKNMorphism.Geometry.HodgeVariation.TruncatedLogIntegral
import Batteries.Tactic.OpenPrivate

noncomputable section
open Set Filter Complex MeasureTheory
open scoped Topology ContDiff ComplexConjugate
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open ComplexFiberBundle.Geometry.HodgeVariation.HiggsHamiltonianDescent

namespace ComplexFiberBundle.Geometry.HodgeVariation.LineCurvature

open SurfaceMarking

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000


variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    (h : ComplexAtlas X)

local notation "c" => chartAt ℂ


variable [T2Space X]

/-- A localized logarithm and its smooth density, extended through its center
by zero. The first two properties specify the germ on the punctured disk. -/
structure LogCut (y : X) (u : X → ℝ) (E : X → ℂ → ℂ) : Prop where
  smooth : ∀ x, x ≠ y → SmoothPotential u x
  germ : u ∘ (c y).symm =ᶠ[𝓝 (c y y)] fun z => Real.log (‖z - c y y‖ ^ 2)
  density : Density h E
  center : E y (c y y) = 0
  away : ∀ x, x ≠ y → E x (c x x) = lap (u ∘ (c x).symm) (c x x)

include h in
private theorem regularize_log (y : X) (u : X → ℝ)
    (hs : ∀ x, x ≠ y → SmoothPotential u x)
    (hg : u ∘ (c y).symm =ᶠ[𝓝 (c y y)] fun z => Real.log (‖z - c y y‖ ^ 2)) :
    ∃ E, LogCut h y u E ∧
      ∀ i z, z ∈ (c i).target → (c i).symm z ≠ y →
        E i z = lap (u ∘ (c i).symm) z := by
  classical
  let E := fun i z => if (c i).symm z = y then 0 else lap (u ∘ (c i).symm) z
  have hw (i : X) (z : ℂ) (hne : (c i).symm z ≠ y) :
      E i z = lap (u ∘ (c i).symm) z := ite_eq_right hne
  have h0 (i : X) (z : ℂ) (he : (c i).symm z = y) : E i z = 0 := ite_eq_left he
  have ha : AreaLaw (charts h) E := by
    intro i k x hi hk
    change E i (c i x) = _ * E k (c k x)
    change x ∈ (c i).source at hi
    change x ∈ (c k).source at hk
    by_cases e : x = y
    · rw [h0 i _ ((c i).left_inv hi |>.trans e),h0 k _ ((c k).left_inv hk |>.trans e),mul_zero]
    · rw [hw i _ ((c i).left_inv hi |>.trans_ne e),hw k _ ((c k).left_inv hk |>.trans_ne e)]
      exact (potential_law h (hs x e) hi hk).2
  have hz : E y =ᶠ[𝓝 (c y y)] fun _ => 0 := by
    filter_upwards [hg.eventuallyEq_nhds] with z he
    by_cases e : (c y).symm z = y
    · exact h0 y z e
    · have hn : z ≠ c y y := fun h' => e (h'.symm ▸ (c y).left_inv (mem_chart_source _ _))
      exact (hw y z e).trans ((lap_congr he).trans (lap_log_norm_sq _ _ hn))
  refine ⟨E,⟨hs,hg,⟨ha,?_⟩,hz.self_of_nhds,
    fun x hx => hw _ _ (((c x).left_inv (mem_chart_source _ _)).trans_ne hx)⟩,
    fun i z _ hn => hw _ _ hn⟩
  intro i z ht
  have ht' := (c i).symm.continuousAt ht
  by_cases he : (c i).symm z = y
  · have ht'' : Tendsto (c i).symm (𝓝 z) (𝓝 y) := by rw [← he]; exact ht'
    have ht₀ := ((c y).continuousAt (mem_chart_source _ _)).tendsto.comp ht''
    have hr : E i =ᶠ[𝓝 z] fun _ => 0 := by
      filter_upwards [(c i).open_target.mem_nhds ht,
        ht'' ((c y).open_source.mem_nhds (mem_chart_source _ _)),ht₀.eventually hz] with w hw' hw'' hwz
      have hl := ha i y ((c i).symm w) ((c i).map_target hw') hw''
      change E i (c i ((c i).symm w)) = _ * E y (c y ((c i).symm w)) at hl
      change E y (c y ((c i).symm w)) = 0 at hwz
      rwa [(c i).right_inv hw',hwz,mul_zero] at hl
    exact (show ContDiffAt ℝ ∞ (fun _ : ℂ => (0 : ℂ)) z from contDiffAt_const).congr_of_eventuallyEq hr
  · have hr : E i =ᶠ[𝓝 z] lap (u ∘ (c i).symm) := by
      filter_upwards [ht'.eventually_ne he] with w hw'
      exact hw _ _ hw'
    exact (smooth_lap (chart_smooth h i ht (hs _ he))).congr_of_eventuallyEq hr

private theorem chart_eq_zero {u : X → ℝ} {K : Set X} (hc : IsCompact K)
    (hu : ∀ x, x ∉ K → u x = 0) (i : X) {z : ℂ} (hz : z ∈ (c i).target)
    (hx : (c i).symm z ∉ K) : u ∘ (c i).symm =ᶠ[𝓝 z] fun _ => 0 := by
  filter_upwards [(c i).symm.continuousAt hz (hc.isClosed.isOpen_compl.mem_nhds hx)] with w hw
  exact hu _ hw

variable [CompactSpace X] {A : Type*} (U : AtlasPartition (charts h) A)

/-- A single logarithmic singularity contributes minus pi to the integral
of the smooth density obtained from the mixed derivative off the center. -/
theorem log_cut (y : X) : ∃ u E, LogCut h y u E ∧ atlasIntegral U E = -(Real.pi : ℂ) := by
  let e := c y
  have hy : y ∈ e.source := mem_chart_source _ _
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (e.open_target.mem_nhds (e.map_source hy))
  let b : ContDiffBump (e y) := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  let K := e.symm '' Metric.closedBall (e y) r
  have hc : IsCompact K := (isCompact_closedBall (e y) r).image_of_continuousOn
    (e.symm.continuousOn.mono hball)
  have hin : K ⊆ e.source := by
    rintro _ ⟨z, hz, rfl⟩
    exact e.map_target (hball hz)
  let F := fun z => b z * Real.log (‖z - e y‖ ^ 2)
  have h0 (z : ℂ) (hz : z ∉ Metric.closedBall (e y) r) : F z = 0 := by
    have hb : b z = 0 := by
      by_contra hb
      have hm : z ∈ Function.support (b : ℂ → ℝ) := hb
      rw [b.support_eq] at hm
      exact hz (Metric.ball_subset_closedBall hm)
    exact (congrArg (· * Real.log (‖z - e y‖ ^ 2)) hb).trans (zero_mul _)
  have hs (z : ℂ) (hz : z ≠ e y) : ContDiffAt ℝ ∞ F z := by
    have ht : ContDiffAt ℝ ∞ (fun w : ℂ => w - e y) z := contDiffAt_id.sub contDiffAt_const
    exact b.contDiff.contDiffAt.mul ((ht.norm_sq ℝ).log
      (pow_ne_zero _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hz))))
  let u : X → ℝ := e.source.indicator (F ∘ e)
  have hu (x : X) (hx : x ∉ K) : u x = 0 := by
    by_cases he : x ∈ e.source
    · exact (Set.indicator_of_mem he (F ∘ e)).trans (h0 (e x)
        (fun hm => hx ⟨_,hm,e.left_inv he⟩))
    · exact Set.indicator_of_notMem he _
  have hf (z : ℂ) (hz : z ∈ e.target) : u ∘ e.symm =ᶠ[𝓝 z] F := by
    filter_upwards [e.open_target.mem_nhds hz] with w hw
    exact (Set.indicator_of_mem (e.map_target hw) (F ∘ e)).trans (congrArg F (e.right_inv hw))
  have hg : u ∘ e.symm =ᶠ[𝓝 (e y)] fun z => Real.log (‖z - e y‖ ^ 2) := by
    filter_upwards [hf _ (e.map_source hy), b.eventuallyEq_one] with z hz hb
    change b z = 1 at hb
    exact hz.trans ((congrArg (· * Real.log (‖z - e y‖ ^ 2)) hb).trans (one_mul _))
  have hd (x : X) (hx : x ≠ y) : SmoothPotential u x := by
    have hxx := mem_chart_source ℂ x
    by_cases he : x ∈ e.source
    · let t := e ∘ (c x).symm
      have ht : AnalyticAt ℂ t (c x x) := h x y x hxx he
      have hne : t (c x x) ≠ e y := by
        change e ((c x).symm (c x x)) ≠ e y
        rw [(c x).left_inv hxx]
        exact fun eq => hx (e.injOn he hy eq)
      have he' : (c x).symm (c x x) ∈ e.source := by rwa [(c x).left_inv hxx]
      have hw : u ∘ (c x).symm =ᶠ[𝓝 (c x x)] F ∘ t := by
        filter_upwards [(c x).symm.continuousAt ((c x).map_source hxx)
          (e.open_source.mem_nhds he')] with w hw
        exact Set.indicator_of_mem (show (c x).symm w ∈ e.source from hw) (F ∘ e)
      filter_upwards [hw.eventuallyEq_nhds,ht.eventually_analyticAt,ht.continuousAt.eventually_ne hne]
        with z hz hz' hz''
      exact ((hs _ hz'').comp z (hz'.contDiffAt.restrict_scalars ℝ)).congr_of_eventuallyEq hz
    · have hm : (c x).symm (c x x) ∉ K := by
        rw [(c x).left_inv hxx]
        exact fun hw => he (hin hw)
      filter_upwards [(chart_eq_zero hc hu x ((c x).map_source hxx) hm).eventuallyEq_nhds] with z hz
      exact (show ContDiffAt ℝ ∞ (fun _ : ℂ => (0 : ℝ)) z from contDiffAt_const).congr_of_eventuallyEq hz
  obtain ⟨E,he,hw⟩ := regularize_log h y u hd hg
  refine ⟨u,E,he,?_⟩
  have hzero (i : X) (z : ℂ) (hz : z ∈ (c i).target) (hx : (c i).symm z ∉ K) : E i z = 0 := by
    have hne : (c i).symm z ≠ y := by
      intro h'
      apply hx
      rw [h']
      exact ⟨e y,Metric.mem_closedBall_self hr.le,e.left_inv hy⟩
    rw [hw i z hz hne,lap_congr (chart_eq_zero hc hu i hz hx),lap_const]
  rw [atlasIntegral_local U y E he.density.1 hc hin hzero (he.density.2 y)]
  refine Eq.trans ?_ (truncated_log_integral (e y) b b.contDiff b.hasCompactSupport b.eventuallyEq_one)
  apply integral_congr_ae
  have hne : ∀ᵐ z : ℂ, z ≠ e y := by
    rw [ae_iff]
    simp only [not_not]
    exact (measure_singleton (μ := volume) (e y))
  filter_upwards [hne] with z hz
  change e.target.indicator (E y) z = lap F z
  by_cases ht : z ∈ e.target
  · have hx : e.symm z ≠ y := fun hw => hz ((e.right_inv ht).symm.trans (congrArg e hw))
    rw [Set.indicator_of_mem ht,hw y z ht hx]
    exact lap_congr (hf z ht)
  · have hn : z ∉ Metric.closedBall (e y) r := fun hw => ht (hball hw)
    have hz0 : F =ᶠ[𝓝 z] fun _ => 0 := by
      filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds hn] with w hw
      exact h0 _ hw
    rw [Set.indicator_of_notMem ht,lap_congr hz0,lap_const]

end ComplexFiberBundle.Geometry.HodgeVariation.LineCurvature
end
