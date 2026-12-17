import ComplexFiberBundle.Geometry.HodgeVariation.QuadraticFiniteSampling

/-! One embedded positive-radius coordinate disc controls the integrated
quadratic differential over the entire connected compact curve. -/

noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
namespace ComplexFiberBundle.Geometry.HodgeVariation.QuadraticControl
variable {X ι : Type*} [TopologicalSpace X] {j : CurveAtlas X ι}


lemma quadratic_zero_of_germ [PreconnectedSpace X]
    (Q : quadratic j) (i : ι) {z : ℂ}
    (hz : z ∈ (j.e i).target) (h0 : Q.val i =ᶠ[𝓝 z] 0) : Q = 0 := by
  let Z : Set X := {x | ∀ k, x ∈ (j.e k).source → Q.val k (j.e k x) = 0}
  have vanish (k : ι) (x : X) (hx : x ∈ (j.e k).source)
      (h : Q.val k (j.e k x) = 0) : x ∈ Z := by
    intro l hl
    rw [Q.property.2.2 l k x hl hx, h, mul_zero]
  have nonempty : (interior Z).Nonempty := by
    let x := (j.e i).symm z
    have hx : x ∈ (j.e i).source := (j.e i).map_target hz
    have h' : Q.val i =ᶠ[𝓝 (j.e i x)] 0 := by
      rw [show j.e i x = z from (j.e i).right_inv hz]
      exact h0
    refine ⟨x, mem_interior_iff_mem_nhds.mpr ?_⟩
    filter_upwards [(j.e i).open_source.mem_nhds hx,
      ((j.e i).continuousAt hx).tendsto.eventually h'] with y hy he
    exact vanish i y hy he
  have closed : IsClosed (interior Z) := by
    apply closure_subset_iff_isClosed.mp
    intro x hx
    obtain ⟨k,hk⟩ := j.cover x
    obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp
      ((j.e k).open_target.mem_nhds ((j.e k).map_source hk))
    let B := ball (j.e k x) r
    let U := (j.e k).source ∩ (j.e k) ⁻¹' B
    have hu : U ∈ 𝓝 x := inter_mem ((j.e k).open_source.mem_nhds hk)
      (((j.e k).continuousAt hk).tendsto (ball_mem_nhds _ hr))
    obtain ⟨y,hy,hyZ⟩ := mem_closure_iff_nhds.mp hx U hu
    have ht : j.e k y ∈ (j.e k).target := (j.e k).map_source hy.1
    have hi : (j.e k).symm (j.e k y) ∈ interior Z := by
      rw [(j.e k).left_inv hy.1]
      exact hyZ
    have hev : Q.val k =ᶠ[𝓝 (j.e k y)] 0 := by
      filter_upwards [(j.e k).open_target.mem_nhds ht,
        ((j.e k).symm.continuousAt ht).tendsto (isOpen_interior.mem_nhds hi)] with w hw hwZ
      have hq := (show (j.e k).symm w ∈ Z from interior_subset hwZ) k ((j.e k).map_target hw)
      rw [(j.e k).right_inv hw] at hq
      exact hq
    have hd : DifferentiableOn ℂ (Q.val k) B := fun w hw =>
      (Q.property.2.1 k w (hs hw)).differentiableWithinAt
    have he : EqOn (Q.val k) 0 B := (hd.analyticOnNhd Metric.isOpen_ball).eqOn_zero_of_preconnected_of_eventuallyEq_zero
      Metric.isPreconnected_ball hy.2 hev
    apply mem_interior_iff_mem_nhds.mpr
    exact Filter.mem_of_superset hu (fun t ht => vanish k t ht.1 (he ht.2))
  have hZ := (show IsClopen (interior Z) from ⟨closed,isOpen_interior⟩).eq_univ nonempty
  apply Subtype.ext
  funext k w
  change Q.val k w = 0
  by_cases hw : w ∈ (j.e k).target
  · have hm : (j.e k).symm w ∈ Z := interior_subset (by rw [hZ]; exact mem_univ _)
    have hq := hm k ((j.e k).map_target hw)
    rwa [(j.e k).right_inv hw] at hq
  · exact Q.property.1 k w hw

variable [CompactSpace X] [T2Space X] [PreconnectedSpace X]

theorem functional_disk_bound (ξ : RealTangent j) (i : ι) (x : ℂ) (r : ℝ)
    (hr : 0 < r) (hB : Metric.closedBall x r ⊆ (j.e i).target) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Q : quadratic j,
      ‖functional ξ Q‖ ≤ C * ∫ z in Metric.closedBall x r, ‖Q.val i z‖ := by
  let := Disc.quadratic_finite j
  let μ : Measure ℂ := volume.restrict (Metric.closedBall x r)
  have hc (Q : quadratic j) : ContinuousOn (Q.val i) (Metric.closedBall x r) :=
    fun z hz => (Q.property.2.1 i z (hB hz)).continuousAt.continuousWithinAt
  have hi (Q : quadratic j) : Integrable (Q.val i) μ :=
    (hc Q).integrableOn_compact (μ := (volume : Measure ℂ)) (isCompact_closedBall x r)
  let T : (quadratic j) →ₗ[ℂ] Lp ℂ 1 μ :=
    { toFun := fun Q => (hi Q).toL1 (Q.val i)
      map_add' := fun Q R => Integrable.toL1_add _ _ (hi Q) (hi R)
      map_smul' := fun c Q => Integrable.toL1_smul _ (hi Q) c }
  have hT : Function.Injective T := by
    intro Q R h
    have hae : Q.val i =ᵐ[μ] R.val i :=
      (Integrable.toL1_eq_toL1_iff _ _ (hi Q) (hi R)).mp h
    have hball : Q.val i =ᵐ[volume.restrict (Metric.ball x r)] R.val i :=
      ae_restrict_of_ae_restrict_of_subset Metric.ball_subset_closedBall hae
    have he := Measure.eqOn_open_of_ae_eq hball Metric.isOpen_ball
      ((hc Q).mono Metric.ball_subset_closedBall) ((hc R).mono Metric.ball_subset_closedBall)
    apply sub_eq_zero.mp
    apply quadratic_zero_of_germ (Q - R) i (hB (mem_closedBall_self hr.le))
    filter_upwards [ball_mem_nhds x hr] with z hz
    exact sub_eq_zero.mpr (he hz)
  let F := LinearEquiv.ofInjective T hT
  let D : T.range →L[ℂ] ℂ := ((functional ξ).comp F.symm.toLinearMap).toContinuousLinearMap
  refine ⟨‖D‖, D.opNorm_nonneg, fun Q => ?_⟩
  have hb := D.le_opNorm (F Q)
  change ‖functional ξ (F.symm (F Q))‖ ≤ ‖D‖ * ‖(hi Q).toL1 (Q.val i)‖ at hb
  rw [LinearEquiv.symm_apply_apply, L1.norm_of_fun_eq_integral_norm (hi Q)] at hb
  exact hb

end ComplexFiberBundle.Geometry.HodgeVariation.QuadraticControl
end
