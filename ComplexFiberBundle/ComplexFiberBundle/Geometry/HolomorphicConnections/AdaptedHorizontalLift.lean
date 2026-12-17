import ComplexFiberBundle.Geometry.HolomorphicConnections.UniformOdeInterval
import ComplexFiberBundle.Geometry.ParallelTransport.SmoothHorizontalTransport

/-!
Li–Sheng, arXiv:2602.13838v3, proof of Proposition 2.24 and the
horizontal equation in the proof of Lemma 3.15. In a bundle chart we
prescribe the base coordinate and solve the vertical component of the
real horizontal equation. The splitting and overlap equations give the
full equation in every adapted chart.
-/

open TopologicalSpace Set Filter
open scoped Topology ContDiff Manifold
open NzLean.HolomorphicConnections.RealBundleTransport
open NzLean.HolomorphicConnections.Definition310 (timeInterval velocity)
open ComplexFiberBundle.Geometry.ParallelTransport

namespace ComplexFiberBundle.Geometry.HolomorphicConnections

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000

universe u

private noncomputable def pairedVelocity (n : ℕ) :
    Coord n →L[ℝ] (Coord n × Coord n) := by
  let L : Coord n →ₗ[ℝ] (Coord n × Coord n) :=
    { toFun := fun b => (b,star b)
      map_add' := by
        intro a b
        apply Prod.ext
        · rfl
        · exact star_add a b
      map_smul' := by
        intro r b
        apply Prod.ext
        · rfl
        · change star (r • b) = r • star b
          rw [star_smul,star_trivial] }
  exact L.toContinuousLinearMap

private noncomputable def realEvaluation (n m : ℕ) :
    LiftMatrix n m →L[ℝ] (Coord n →L[ℝ] TotalModel n m) := by
  let T : LiftMatrix n m →ₗ[ℝ] (Coord n →L[ℝ] TotalModel n m) :=
    { toFun := fun M => (M.restrictScalars ℝ).comp (pairedVelocity n)
      map_add' := by
        intro M N
        apply ContinuousLinearMap.ext
        intro b
        rfl
      map_smul' := by
        intro r M
        apply ContinuousLinearMap.ext
        intro b
        rfl }
  refine T.mkContinuous ‖pairedVelocity n‖ ?_
  intro M
  refine (T M).opNorm_le_bound (mul_nonneg (norm_nonneg _) (norm_nonneg _)) ?_
  intro b
  change ‖M (pairedVelocity n b)‖ ≤ ‖pairedVelocity n‖ * ‖M‖ * ‖b‖
  calc
    ‖M (pairedVelocity n b)‖ ≤ ‖M‖ * ‖pairedVelocity n b‖ := M.le_opNorm _
    _ ≤ ‖M‖ * (‖pairedVelocity n‖ * ‖b‖) :=
      mul_le_mul_of_nonneg_left ((pairedVelocity n).le_opNorm b) (norm_nonneg _)
    _ = _ := by ring

variable {n m : ℕ} {X S Y : Type u}
  [TopologicalSpace X] [T2Space X] [ChartedSpace (TotalModel n m) X]
  [IsManifold 𝓘(ℝ,TotalModel n m) ∞ X]
  [TopologicalSpace S] [T2Space S] [ChartedSpace (Coord n) S]
  [IsManifold 𝓘(ℂ,Coord n) 1 S]
  [TopologicalSpace Y] [T2Space Y] [ChartedSpace (Coord m) Y]
  [IsManifold 𝓘(ℝ,Coord m) ∞ Y]
  {f : X → S} {P : ComplexBundle n m Y f}

/-- The horizontal equation at a time, with derivatives taken relative to
all of the original time interval. This retains the one-sided derivatives
at zero and one when local solutions are joined. -/
structure HorizontalAtTime (R : RealSplitting P) (γ : ℝ → S)
    (c : ℝ → X) (t : ℝ) : Prop where
  continuous : ContinuousWithinAt c timeInterval t
  projects : f (c t) = γ t
  equation : ∀ i : S × Y, c t ∈ (P.chart i).source →
    HasDerivWithinAt (fun r => P.chart i (c r))
      (R.lift i (P.chart i (c t))
        (velocity (fun r => chartAt (Coord n) i.1 (γ r)) t)) timeInterval t

private theorem coordinateLift (R : RealSplitting P) (i : S × Y) :
    ∃ L : TotalModel n m → (Coord n →L[ℝ] TotalModel n m),
      ∀ x : X, x ∈ (P.chart i).source →
        ContDiffAt ℝ 1 L (P.chart i x) ∧
        ∀ b : Coord n, R.lift i (P.chart i x) b = L (P.chart i x) b := by
  obtain ⟨M,hM⟩ := R.smooth i
  let L := fun z => realEvaluation n m (M z)
  refine ⟨L,?_⟩
  intro x hx
  obtain ⟨hs,he⟩ := hM x hx
  have hL : ContDiffAt ℝ ∞ L (P.chart i x) :=
    (realEvaluation n m).contDiff.contDiffAt.comp (P.chart i x) hs
  refine ⟨hL.of_le (by simp),?_⟩
  intro b
  change R.lift i (P.chart i x) b = M (P.chart i x) (b,star b)
  first
  | exact he b
  | exact (he b).symm

private theorem liftFirst (R : RealSplitting P) (i : S × Y) (x : X)
    (hx : x ∈ (P.chart i).source) (b : Coord n) :
    (R.lift i (P.chart i x) b).1 = b := by
  let g := fun z => chartAt (Coord n) i.1 (f ((P.chart i).symm z))
  let pr := ContinuousLinearMap.fst ℝ (Coord n) (Coord m)
  have he : g =ᶠ[𝓝 (P.chart i x)] (fun z : TotalModel n m => z.1) := by
    filter_upwards [(P.chart i).open_target.mem_nhds ((P.chart i).map_source hx)] with z hz
    have h := P.chart_eq i ((P.chart i).symm z) ((P.chart i).map_target hz)
    rw [(P.chart i).right_inv hz] at h
    exact (congrArg Prod.fst h).symm
  have hp : HasFDerivAt (fun z : TotalModel n m => z.1) pr (P.chart i x) :=
    pr.hasFDerivAt
  have hd : P.projectionD i x = pr := (hp.congr_of_eventuallyEq he).fderiv
  have h := R.projects i x hx b
  rw [hd] at h
  exact h

private theorem horizontalFromChart (R : RealSplitting P) {γ : ℝ → S}
    {c : ℝ → X} {t : ℝ} (ht : t ∈ timeInterval) (i : S × Y)
    (hi : c t ∈ (P.chart i).source) (hc : ContinuousWithinAt c timeInterval t)
    (hp : f (c t) = γ t)
    (hne : ∀ᶠ r in 𝓝[timeInterval] t, f (c r) = γ r)
    (b : Coord n) (hv : HasDerivWithinAt (fun r => P.chart i (c r))
        (R.lift i (P.chart i (c t)) b) timeInterval t) :
    HorizontalAtTime R γ c t := by
  refine ⟨hc,hp,?_⟩
  intro j hj
  have hct : Tendsto c (𝓝[timeInterval] t) (𝓝 (c t)) := hc
  let v := transitionD (chartAt (Coord n) i.1) (chartAt (Coord n) j.1) (f (c t)) b
  have hD : HasFDerivAt (fun z => P.chart j ((P.chart i).symm z))
      (transitionD (P.chart i) (P.chart j) (c t)) (P.chart i (c t)) :=
    ((verticalComplexStructureInCharts P).2 i j (c t) hi hj).1
  have hJ : HasDerivWithinAt (fun r => P.chart j (c r))
      (R.lift j (P.chart j (c t)) v) timeInterval t := by
    dsimp only [v]
    rw [R.compatible i j (c t) hi hj b]
    refine (hD.comp_hasDerivWithinAt t hv).congr_of_eventuallyEq ?_ ?_
    · filter_upwards [hct.eventually ((P.chart i).open_source.eventually_mem hi)] with r hr
      exact congrArg (fun x => P.chart j x) ((P.chart i).left_inv hr).symm
    · exact congrArg (fun x => P.chart j x) ((P.chart i).left_inv hi).symm
  have hfst : HasDerivWithinAt (fun r => (P.chart j (c r)).1)
      (R.lift j (P.chart j (c t)) v).1 timeInterval t :=
    (ContinuousLinearMap.fst ℝ (Coord n) (Coord m)).hasFDerivAt.comp_hasDerivWithinAt t hJ
  rw [liftFirst R j (c t) hj v] at hfst
  have heq (r : ℝ) (hr : c r ∈ (P.chart j).source) (he : f (c r) = γ r) :
      chartAt (Coord n) j.1 (γ r) = (P.chart j (c r)).1 := by
    rw [P.chart_eq j (c r) hr,he]
  have hbase : HasDerivWithinAt (fun r => chartAt (Coord n) j.1 (γ r))
      v timeInterval t := by
    refine hfst.congr_of_eventuallyEq ?_ (heq t hj hp)
    filter_upwards [hne,hct.eventually ((P.chart j).open_source.eventually_mem hj)] with r he hr
    exact heq r hr he
  have hu : UniqueDiffOn ℝ timeInterval := uniqueDiffOn_Icc zero_lt_one
  have hvel : velocity (fun r => chartAt (Coord n) j.1 (γ r)) t = v :=
    hbase.derivWithin (hu t ht)
  rw [hvel]
  exact hJ

/-- In a neighborhood of each point of the path pullback, every initial
condition has a horizontal lift on a common positive interval about its
initial time. The equation is valid relative to the closed unit interval. -/
theorem horizontalLiftNearPoint (R : RealSplitting P) {γ : ℝ → S}
    (hg : SmoothBundlePath n γ) (t : ℝ) (ht : t ∈ timeInterval)
    (x : X) (hx : f x = γ t) :
    ∃ a > (0 : ℝ), ∀ᶠ q : ℝ × X in 𝓝 (t,x),
      q.1 ∈ timeInterval → f q.2 = γ q.1 →
        ∃ c : ℝ → X, c q.1 = q.2 ∧
          ∀ r ∈ timeInterval, dist r q.1 < a → HorizontalAtTime R γ c r := by
  obtain ⟨i,hi⟩ := P.covers x
  have htpatch : γ t ∈ P.patch i.1 := by
    rw [← hx]
    exact ((P.chart_source i x).mp hi).1
  obtain ⟨D,σ,hD,htD,hσ,heσ⟩ := hg.2 i.1 t ht (P.patch_in i.1 htpatch)
  have hγt : Tendsto γ (𝓝[timeInterval] t) (𝓝 (γ t)) := hg.1 t ht
  have hn : γ ⁻¹' P.patch i.1 ∈ 𝓝[timeInterval] t :=
    hγt.eventually ((P.open_patch i.1).eventually_mem htpatch)
  obtain ⟨δ,hδ,hpatch⟩ := Metric.mem_nhdsWithin_iff.mp hn
  let y := (P.chart i x).2
  let pack : ℝ × Coord m → TotalModel n m := fun p => (σ p.1,p.2)
  have hpack : pack (t,y) = P.chart i x := by
    apply Prod.ext
    · change σ t = (P.chart i x).1
      rw [P.chart_eq i x hi,hx]
      exact (heσ ⟨htD,ht⟩).symm
    · rfl
  have hσ0 : ContDiffAt ℝ ∞ σ t := hσ.contDiffAt (hD.mem_nhds htD)
  have hσ1 : ContDiffAt ℝ 1 σ t := hσ0.of_le (by simp)
  have hpackSmooth : ContDiffAt ℝ 1 pack (t,y) :=
    (hσ1.comp (t,y) contDiff_fst.contDiffAt).prodMk contDiff_snd.contDiffAt
  let U : Set (ℝ × Coord m) := (Prod.fst ⁻¹' D) ∩ (pack ⁻¹' (P.chart i).target)
  have hU : U ∈ 𝓝 (t,y) := by
    refine inter_mem ?_ ?_
    · exact continuous_fst.continuousAt.preimage_mem_nhds (hD.mem_nhds htD)
    · apply hpackSmooth.continuousAt.preimage_mem_nhds
      apply (P.chart i).open_target.mem_nhds
      rw [hpack]
      exact (P.chart i).map_source hi
  obtain ⟨L,hL⟩ := coordinateLift R i
  let F : ℝ × Coord m → Coord m := fun p => (L (pack p) (deriv σ p.1)).2
  have hF : ContDiffAt ℝ 1 F (t,y) := by
    have hL0 : ContDiffAt ℝ 1 L (pack (t,y)) := by
      rw [hpack]
      exact (hL x hi).1
    have hdσ : ContDiffAt ℝ 1 (deriv σ) t := by
      have hfd : ContDiffAt ℝ ∞ (fderiv ℝ σ) t :=
        hσ0.fderiv_right (by simp)
      have hone : ContDiffAt ℝ ∞ (fun _ : ℝ => (1 : ℝ)) t :=
        contDiff_const.contDiffAt
      exact (hfd.clm_apply hone).of_le (by simp)
    have hv : ContDiffAt ℝ 1 (fun p : ℝ × Coord m => deriv σ p.1) (t,y) :=
      hdσ.comp (t,y) contDiff_fst.contDiffAt
    exact contDiff_snd.contDiffAt.comp (t,y) ((hL0.comp (t,y) hpackSmooth).clm_apply hv)
  obtain ⟨ε,hε,ρ,hρ,hsolve⟩ := uniformOdeInterval F t y hU hF
  let a := min (ε / 2) (δ / 2)
  have ha : 0 < a := lt_min (by positivity) (by positivity)
  have hae : a ≤ ε / 2 := min_le_left ..
  have had : a ≤ δ / 2 := min_le_right ..
  have htne : ∀ᶠ s in 𝓝 t, dist s t < a := Metric.ball_mem_nhds t ha
  have hxne : ∀ᶠ v in 𝓝 x, dist (P.chart i v).2 y < ρ := by
    have h : ContinuousAt (fun v => (P.chart i v).2) x :=
      continuous_snd.continuousAt.comp ((P.chart i).continuousAt hi)
    exact h.preimage_mem_nhds (Metric.ball_mem_nhds y hρ)
  have hfst : Tendsto (Prod.fst : ℝ × X → ℝ) (𝓝 (t,x)) (𝓝 t) :=
    continuous_fst.continuousAt
  have hsnd : Tendsto (Prod.snd : ℝ × X → X) (𝓝 (t,x)) (𝓝 x) :=
    continuous_snd.continuousAt
  refine ⟨a,ha,?_⟩
  filter_upwards [hfst.eventually htne,
    hsnd.eventually ((P.chart i).open_source.eventually_mem hi),
    hsnd.eventually hxne] with q hq hy hz
  intro hqt hqx
  have hsε : dist q.1 t < ε := by linarith only [hq,hae,hε]
  have hsmall (r : ℝ) (hr : dist r q.1 < a) : dist r t < ε ∧ dist r t < δ := by
    have htri := dist_triangle r q.1 t
    constructor <;> linarith only [htri,hq,hr,hae,had]
  obtain ⟨u,hsu,hu⟩ := hsolve q.1 hsε (P.chart i q.2).2 hz
  let w : ℝ → TotalModel n m := fun r => (σ r,u r)
  let c : ℝ → X := fun r => (P.chart i).symm (w r)
  have hw (r : ℝ) (hr : dist r t < ε) : r ∈ D ∧ w r ∈ (P.chart i).target :=
    (hu r hr).1
  have hwq : w q.1 = P.chart i q.2 := by
    apply Prod.ext
    · change σ q.1 = (P.chart i q.2).1
      rw [P.chart_eq i q.2 hy,hqx]
      exact (heσ ⟨(hw q.1 hsε).1,hqt⟩).symm
    · exact hsu
  have hchart (r : ℝ) (hr : dist r q.1 < a) :
      c r ∈ (P.chart i).source ∧ P.chart i (c r) = w r :=
    ⟨(P.chart i).map_target (hw r (hsmall r hr).1).2,
      (P.chart i).right_inv (hw r (hsmall r hr).1).2⟩
  have hproj (r : ℝ) (hr : r ∈ timeInterval) (h : dist r q.1 < a) :
      f (c r) = γ r := by
    have hp : γ r ∈ P.patch i.1 := hpatch ⟨(hsmall r h).2,hr⟩
    apply (fiber_iff_fixedBaseCoordinate P i hp (c r) (hchart r h).1).mpr
    rw [(hchart r h).2]
    exact (heσ ⟨(hw r (hsmall r h).1).1,hr⟩).symm
  refine ⟨c,?_,?_⟩
  · change (P.chart i).symm (w q.1) = q.2
    rw [hwq,(P.chart i).left_inv hy]
  intro r hr hrq
  have hrt := (hsmall r hrq).1
  have hdσ : HasDerivAt σ (deriv σ r) r :=
    ((hσ.contDiffAt (hD.mem_nhds (hw r hrt).1)).differentiableAt (by simp)).hasDerivAt
  have hvel : (deriv σ r,F (r,u r)) = R.lift i (P.chart i (c r)) (deriv σ r) := by
    apply Prod.ext
    · exact (liftFirst R i (c r) (hchart r hrq).1 (deriv σ r)).symm
    · change F (r,u r) = (R.lift i (P.chart i (c r)) (deriv σ r)).2
      rw [(hL (c r) (hchart r hrq).1).2 (deriv σ r),(hchart r hrq).2] <;> rfl
  have hdw : HasDerivAt w (R.lift i (P.chart i (c r)) (deriv σ r)) r := by
    rw [← hvel]
    exact hdσ.prodMk (hu r hrt).2
  have hc : ContinuousWithinAt c timeInterval r :=
    (((P.chart i).symm.continuousAt (hw r hrt).2).comp hdw.continuousAt).continuousWithinAt
  have hnear : ∀ᶠ v in 𝓝[timeInterval] r, dist v q.1 < a :=
    mem_nhdsWithin_of_mem_nhds (Metric.isOpen_ball.mem_nhds
      (show r ∈ Metric.ball q.1 a from hrq))
  have hbase : ∀ᶠ v in 𝓝[timeInterval] r, f (c v) = γ v := by
    filter_upwards [self_mem_nhdsWithin,hnear] with v hv hvq
    exact hproj v hv hvq
  refine horizontalFromChart R hr i (hchart r hrq).1 hc (hproj r hr hrq)
    hbase (deriv σ r) ?_
  exact hdw.hasDerivWithinAt.congr_of_eventuallyEq
    (hnear.mono fun v hv => (hchart v hv).2) (hchart r hrq).2

end ComplexFiberBundle.Geometry.HolomorphicConnections
