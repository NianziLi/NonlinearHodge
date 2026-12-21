import NonlinearBKNMorphism.Geometry.KahlerFibrations.PolarizedFrameGroups
import NonlinearBKNMorphism.Geometry.Mabuchi.CompactOrbitStabilizer
import NonlinearBKNMorphism.Geometry.Mabuchi.HolomorphicInteriorRealDerivativeBound
import Batteries.Tactic.OpenPrivate

noncomputable section
open Filter Set Metric
open scoped ContDiff Topology Manifold
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open ComplexFiberBundle.Geometry.Mabuchi
open ComplexFiberBundle.Geometry.Mabuchi.Orbit
namespace ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

open NonlinearHodge.PaperGeometry.MultiComplexRegularity
open private jointEvaluation analyticAtlas from NonlinearBKNMorphism.Geometry.Mabuchi.CompactOrbitStabilizer

variable {n : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  [IsManifold 𝓘(ℂ,Coord n) ∞ Y] {om : Forms n Y}

private theorem powers_stay (ho : Kahler om) (g : Bihol n Y) (hg : pull g om = om)
    (y : Y) (hy : g.e y = y) :
    Tendsto (fun p : ℕ × Y => (g ^ p.1).e p.2) ((⊤ : Filter ℕ) ×ˢ 𝓝 y) (𝓝 y) := by
  let : IsManifold 𝓘(ℂ,Coord n) ⊤ Y := analyticAtlas
  have respect (i : ℕ) : pull (g ^ i) om = om := by
    induction i with
    | zero => rw [pow_zero, pull_one]
    | succ i ih => rw [pow_succ, pull_mul, ih, hg]
  have fix (i : ℕ) : (g ^ i).e y = y := by
    induction i with
    | zero => rw [pow_zero, one_eval]
    | succ i ih => rw [pow_succ, mul_eval, hy, ih]
  apply (tendsto_iff_ultrafilter _ _ _).mpr
  intro t ht
  let l := t.map Prod.fst
  let b := fun x : Y => (l.map (fun i => (g ^ i).e x)).lim
  have hb (x : Y) : Tendsto (fun i => (g ^ i).e x) (l : Filter ℕ) (𝓝 (b x)) :=
    Ultrafilter.le_nhds_lim _
  have byy : b y = y := tendsto_nhds_unique (hb y)
    (tendsto_const_nhds.congr' (Eventually.of_forall fun i => (fix i).symm))
  have hv := jointEvaluation ho (fun i => g ^ i) b respect hb y
  rw [byy] at hv
  have hf : Tendsto Prod.fst (t : Filter (ℕ × Y)) (l : Filter ℕ) := le_rfl
  exact hv.comp (hf.prodMk (tendsto_snd.mono_left ht))

omit [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y] [IsManifold 𝓘(ℂ,Coord n) ∞ Y] in
private theorem deriv_powers (g : Bihol n Y) (y : Y) (hy : g.e y = y)
    (hd : mfderiv 𝓘(ℂ,Coord n) 𝓘(ℂ,Coord n) g.e y = ContinuousLinearMap.id ℂ (Coord n))
    (i : ℕ) :
    fderiv ℂ (chartAt (Coord n) y ∘ (g ^ i).e ∘ (chartAt (Coord n) y).symm)
      (chartAt (Coord n) y y) = ContinuousLinearMap.id ℂ (Coord n) := by
  have hp : mfderiv 𝓘(ℂ,Coord n) 𝓘(ℂ,Coord n) (g ^ i).e y =
      ContinuousLinearMap.id ℂ (Coord n) := by
    induction i with
    | zero =>
      rw [pow_zero]
      exact mfderiv_id
    | succ i ih =>
      rw [pow_succ]
      change mfderiv 𝓘(ℂ,Coord n) 𝓘(ℂ,Coord n) ((g ^ i).e ∘ g.e) y = _
      rw [mfderiv_comp y ((g ^ i).hol _) (g.hol _), hy, ih, hd]
      rfl
  have fix : (g ^ i).e y = y := by
    clear hp
    induction i with
    | zero => rw [pow_zero, one_eval]
    | succ i ih => rw [pow_succ, mul_eval, hy, ih]
  rw [mfderiv, ite_eq_left ((g ^ i).hol y)] at hp
  change fderivWithin ℂ (chartAt (Coord n) ((g ^ i).e y) ∘ (g ^ i).e ∘
    (chartAt (Coord n) y).symm) (range (id : Coord n → Coord n)) (chartAt (Coord n) y y) =
      ContinuousLinearMap.id ℂ (Coord n) at hp
  rw [fix, Set.range_id, fderivWithin_univ] at hp
  exact hp

/-- A uniform holomorphic bound on a common ball makes the errors of all
    maps with differential 1 at its center uniformly Lipschitz there, after shrinking. -/
private theorem small_error (f : ℕ → Coord n → Coord n) (x : Coord n)
    {R M : ℝ} (hR : 0 < R) (hM : 0 < M)
    (hf : ∀ i, AnalyticOnNhd ℂ (f i) (ball x R))
    (hb : ∀ i, ∀ z ∈ ball x R, ‖f i z‖ ≤ M)
    (hd : ∀ i, fderiv ℂ (f i) x = ContinuousLinearMap.id ℂ (Coord n)) :
    ∃ δ > 0, ∀ i, ∀ u ∈ ball x δ, ∀ v ∈ ball x δ,
      ‖(f i v - f i u) - (v - u)‖ ≤ 1/2 * ‖v - u‖ := by
  let r := R/4
  have hr : 0 < r := by unfold r; positivity
  let C := M / r / r
  have hC : 0 < C := by unfold C; positivity
  let δ := min r (1/2 / C)
  have hδ : 0 < δ := lt_min hr (by positivity)
  have hδr : δ ≤ r := min_le_left _ _
  have hrR : r < R := by unfold r; linarith
  refine ⟨δ,hδ,?_⟩
  intro i
  let D := fderiv ℂ (f i)
  have hD : AnalyticOnNhd ℂ D (ball x R) := fun z hz => (hf i z hz).fderiv
  have hD_bound (z) (hz : z ∈ ball x r) : ‖fderiv ℂ D z‖ ≤ C := by
    have hb' : closedBall z r ⊆ ball x R :=
      closedBall_subset_ball' (by have := mem_ball.mp hz; unfold r at *; linarith)
    apply holomorphicInteriorFirstBound isOpen_ball hD.differentiableOn hr
      (div_pos hM hr).le hb'
    intro w hw
    have hb'' : closedBall w r ⊆ ball x R :=
      closedBall_subset_ball' (by
        have := dist_triangle w z x
        have hz' := mem_ball.mp hz
        have hw' := mem_closedBall.mp hw
        unfold r at *
        linarith)
    exact holomorphicInteriorFirstBound isOpen_ball (hf i).differentiableOn hr
      hM.le hb'' (fun t ht => hb i t (hb'' ht))
  have hmem : ball x δ ⊆ ball x R := ball_subset_ball (hδr.trans hrR.le)
  have herr (z) (hz : z ∈ ball x δ) : ‖fderiv ℂ (f i - (id : Coord n → Coord n)) z‖ ≤ 1/2 := by
    have h := (convex_ball x r).norm_image_sub_le_of_norm_fderiv_le
      (fun t ht => (hD t (ball_subset_ball hrR.le ht)).differentiableAt)
      hD_bound (mem_ball_self hr) (ball_subset_ball hδr hz)
    have hle : C * ‖z - x‖ ≤ 1/2 := by
      rw [mul_comm, ← le_div_iff₀ hC, ← dist_eq_norm_sub]
      exact (mem_ball.mp hz).le.trans (min_le_right _ _)
    rw [fderiv_sub (hf i z (hmem hz)).differentiableAt differentiableAt_id,
      fderiv_id, ← hd i]
    exact h.trans hle
  intro u hu v hv
  have ht := (convex_ball x δ).norm_image_sub_le_of_norm_fderiv_le
    (fun t ht => ((hf i t (hmem ht)).differentiableAt.sub differentiableAt_id))
    herr hu hv
  rw [show f i v - f i u - (v - u) = (f i - (id : Coord n → Coord n)) v - (f i - (id : Coord n → Coord n)) u by
    simp only [Pi.sub_apply, id_eq]; abel]
  exact ht

private theorem bounded_steps (u : ℕ → Coord n) (d : Coord n) (M : ℝ)
    (hb : ∀ i, ‖u i‖ ≤ M)
    (hs : ∀ i, ‖(u (i+1) - u i) - d‖ ≤ 1/2 * ‖d‖) : d = 0 := by
  have h (i : ℕ) : ‖(u i - u 0) - (i : ℝ) • d‖ ≤ (i : ℝ)/2 * ‖d‖ := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Nat.cast_succ, add_smul, one_smul,
        show u (i + 1) - u 0 - ((i : ℝ) • d + d) =
          (u i - u 0 - (i : ℝ) • d) + (u (i+1) - u i - d) by abel]
      exact (norm_add_le _ _).trans (by linarith only [ih,hs i])
  by_contra hd
  have hd' := norm_pos_iff.mpr hd
  obtain ⟨i,hi⟩ := exists_nat_gt (4 * M / ‖d‖)
  have hi' := (div_lt_iff₀ hd').mp hi
  have hle := norm_sub_le (u i - u 0) (u i - u 0 - (i : ℝ) • d)
  rw [sub_sub_cancel, norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg i)] at hle
  linarith only [hi',hle,h i,norm_sub_le (u i) (u 0),hb i,hb 0]

/-- In one fixed chart all powers have a common holomorphic domain and bound. -/
private theorem chart_family (ho : Kahler om) (g : Bihol n Y) (hg : pull g om = om)
    (y : Y) (hy : g.e y = y) :
    let e := chartAt (Coord n) y
    let f := fun i : ℕ => e ∘ (g ^ i).e ∘ e.symm
    ∃ R > 0, ∃ M > 0, ball (e y) R ⊆ e.target ∧
      (∀ i : ℕ, ∀ z ∈ ball (e y) R, (g ^ i).e (e.symm z) ∈ e.source) ∧
      (∀ i, AnalyticOnNhd ℂ (f i) (ball (e y) R)) ∧
      (∀ i, ∀ z ∈ ball (e y) R, ‖f i z‖ ≤ M) := by
  let e := chartAt (Coord n) y
  let f := fun i : ℕ => e ∘ (g ^ i).e ∘ e.symm
  have hey : y ∈ e.source := mem_chart_source _ _
  have he : Tendsto e.symm (𝓝 (e y)) (𝓝 y) := by
    simpa only [e.left_inv hey] using (e.continuousAt_symm (e.map_source hey)).tendsto
  have ht : Tendsto (fun p : ℕ × Coord n => (g ^ p.1).e (e.symm p.2))
      ((⊤ : Filter ℕ) ×ˢ 𝓝 (e y)) (𝓝 y) :=
    (powers_stay ho g hg y hy).comp (tendsto_fst.prodMk (he.comp tendsto_snd))
  let M := ‖e y‖ + 1
  have hM : ‖e y‖ < M := by unfold M; linarith
  have hh : ∀ᶠ p : ℕ × Coord n in (⊤ : Filter ℕ) ×ˢ 𝓝 (e y),
      (g ^ p.1).e (e.symm p.2) ∈ e.source ∧ ‖f p.1 p.2‖ ≤ M :=
    (ht.eventually (e.open_source.mem_nhds hey)).and
      ((((e.continuousAt hey).tendsto.comp ht).norm).eventually (ge_mem_nhds hM))
  obtain ⟨a,ha,b,hb,hab⟩ := Filter.eventually_prod_iff.mp hh
  obtain ⟨R,hR,hsub⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (e.open_target.mem_nhds (e.map_source hey)) hb)
  have keep (i : ℕ) (z) (hz : z ∈ ball (e y) R) :=
    hab (Filter.eventually_top.mp ha i) (hsub hz).2
  refine ⟨R,hR,M,(norm_nonneg _).trans_lt hM,fun _ hz => (hsub hz).1,
    fun i z hz => (keep i z hz).1,?_,fun i z hz => (keep i z hz).2⟩
  intro i
  apply differentiableOn_analyticOnNhd isOpen_ball
  intro z hz
  have hc : OpenPartialHomeomorph.MDifferentiable 𝓘(ℂ,Coord n) 𝓘(ℂ,Coord n) e :=
    mdifferentiable_chart y
  exact (mdifferentiableAt_iff_differentiableAt.mp
    ((hc.mdifferentiableAt (keep i z hz).1).comp z
      (((g ^ i).hol _).comp z (hc.mdifferentiableAt_symm (hsub hz).1)))).differentiableWithinAt

private theorem rigid_near (ho : Kahler om) (g : Bihol n Y) (hg : pull g om = om)
    (y : Y) (hy : g.e y = y)
    (hd : mfderiv 𝓘(ℂ,Coord n) 𝓘(ℂ,Coord n) g.e y = ContinuousLinearMap.id ℂ (Coord n)) :
    ∀ᶠ z in 𝓝 y, g.e z = z := by
  let e := chartAt (Coord n) y
  let f := fun i : ℕ => e ∘ (g ^ i).e ∘ e.symm
  obtain ⟨R,hR,M,hM,_,_,ha,hb⟩ := chart_family ho g hg y hy
  obtain ⟨δ,hδ,hs⟩ := small_error f (e y) hR hM ha hb (deriv_powers g y hy hd)
  have hey : y ∈ e.source := mem_chart_source _ _
  have ht : Tendsto g.e (𝓝 y) (𝓝 y) := by simpa only [hy] using g.e.continuous.tendsto y
  have hn : ∀ᶠ z in 𝓝 y, z ∈ e.source ∧ e z ∈ ball (e y) δ :=
    (show ∀ᶠ z in 𝓝 y, z ∈ e.source from e.open_source.mem_nhds hey).and
      ((e.continuousAt hey).tendsto.eventually (ball_mem_nhds _ hδ))
  filter_upwards [hn,ht.eventually hn,(e.continuousAt hey).tendsto.eventually
      (ball_mem_nhds _ hR)] with z hz hw hzr
  have hzero : e (g.e z) - e z = 0 := by
    apply bounded_steps (fun i => e ((g ^ i).e z)) _ M
    · intro i
      simpa only [f,Function.comp_apply,e.left_inv hz.1] using
        (show ‖f i (e z)‖ ≤ M from hb i _ hzr)
    · intro i
      simpa only [f,Function.comp_apply,e.left_inv hz.1,e.left_inv hw.1,pow_succ,mul_eval]
        using hs i _ hz.2 _ hw.2
  exact e.injOn hw.1 hz.1 (sub_eq_zero.mp hzero)

/-- A holomorphic Kähler isometry whose first jet is the identity at a point
    is the identity throughout the connected component containing the point. -/
theorem isometry_rigid (ho : Kahler om) (g : Bihol n Y) (hg : pull g om = om)
    (y : Y) (hy : g.e y = y)
    (hd : mfderiv 𝓘(ℂ,Coord n) 𝓘(ℂ,Coord n) g.e y = ContinuousLinearMap.id ℂ (Coord n)) :
    ∀ z ∈ connectedComponent y, g.e z = z := by
  let A := {p : Y | ∀ᶠ z in 𝓝 p, g.e z = z}
  have hfix : closure A ⊆ {p | g.e p = p} :=
    closure_minimal (fun _ hp => Filter.Eventually.self_of_nhds hp)
      (isClosed_eq g.e.continuous continuous_id)
  have hc : IsClopen A := by
    refine ⟨isClosed_of_closure_subset ?_,isOpen_setOfPred_eventually_nhds⟩
    intro p hp
    let e := chartAt (Coord n) p
    let f := e ∘ g.e ∘ e.symm
    have hep : p ∈ e.source := mem_chart_source _ _
    obtain ⟨R,hR,M,hM,hdom,hsrc,hhol,_⟩ := chart_family ho g hg p (hfix hp)
    have ha : AnalyticOnNhd ℂ f (ball (e p) R) := by
      simpa only [pow_one] using hhol 1
    have hn : ∀ᶠ z in 𝓝 p, z ∈ e.source ∧ e z ∈ ball (e p) R :=
      (show ∀ᶠ z in 𝓝 p, z ∈ e.source from e.open_source.mem_nhds hep).and
        ((e.continuousAt hep).tendsto.eventually (ball_mem_nhds _ hR))
    obtain ⟨q,hq,hA⟩ := mem_closure_iff_nhds.mp hp _ hn
    have hA' : ∀ᶠ z in 𝓝 q, g.e z = z := hA
    have hnear : f =ᶠ[𝓝 (e q)] id := by
      have ht : Tendsto e.symm (𝓝 (e q)) (𝓝 q) := by
        simpa only [e.left_inv hq.1] using (e.continuousAt_symm (e.map_source hq.1)).tendsto
      filter_upwards [ht.eventually hA', e.open_target.mem_nhds (e.map_source hq.1)] with z hz hz'
      change e (g.e (e.symm z)) = z
      simpa only [e.right_inv hz'] using congrArg (⇑e) hz
    have hall := ha.eqOn_of_preconnected_of_eventuallyEq (fun _ _ => analyticAt_id)
      (convex_ball (e p) R).isPreconnected hq.2 hnear
    change ∀ᶠ z in 𝓝 p, g.e z = z
    filter_upwards [hn] with z hz
    have hsrc' : g.e z ∈ e.source := by
      simpa only [pow_one,e.left_inv hz.1] using
        (show (g ^ 1).e (e.symm (e z)) ∈ e.source from hsrc 1 (e z) hz.2)
    exact e.injOn hsrc' hz.1 (by
      simpa only [f, Function.comp_apply, id_eq,e.left_inv hz.1] using hall hz.2)
  intro z hz
  have hz' : z ∈ A := hc.connectedComponent_subset (rigid_near ho g hg y hy hd) hz
  have hne : ∀ᶠ w in 𝓝 z, g.e w = w := hz'
  exact hne.self_of_nhds

end ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
