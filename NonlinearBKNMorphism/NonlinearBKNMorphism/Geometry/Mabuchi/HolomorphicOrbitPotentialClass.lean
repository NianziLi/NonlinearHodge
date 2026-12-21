import NonlinearBKNMorphism.Geometry.Mabuchi.HolomorphicOrbitPotentials
import NonlinearBKNMorphism.Geometry.Mabuchi.InducedOrbitGeodesics

/-! Integrate the normalized infinitesimal potentials of a connected holomorphic
action to obtain actual global potentials for all its translates. The short
chart paths and parameter calculus adapt the private lemmas of
InducedOrbitGeodesics. The velocities here come from the inverse action alone.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped Manifold Topology
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open ComplexFiberBundle.Geometry.KahlerFibrations.ComponentPrimitives
open ComplexFiberBundle.Geometry.Mabuchi.InducedOrbit
namespace ComplexFiberBundle.Geometry.Mabuchi.Orbit.HolAction

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

section Integration

private abbrev timeMeasure : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1)

private lemma time_ae : ∀ᵐ t ∂timeMeasure, t ∈ Icc (0 : ℝ) 1 := by
  have h : ∀ᵐ t ∂timeMeasure, t ∈ Ioc (0 : ℝ) 1 := ae_restrict_mem measurableSet_Ioc
  exact h.mono fun _ ht => Ioc_subset_Icc_self ht

private lemma time_integrable {B : Type*} [NormedAddCommGroup B] {f : ℝ → B}
    (hf : ContinuousOn f (Icc (0 : ℝ) 1)) : Integrable f timeMeasure := by
  have h : IntegrableOn f (Icc (0 : ℝ) 1) volume := hf.integrableOn_Icc
  exact h.mono_set Ioc_subset_Icc_self

private lemma continuousAt_local {S : Type*} {T : Type*}
    [TopologicalSpace S] [TopologicalSpace T] {f g : S → T} {x : S}
    (he : f =ᶠ[𝓝 x] g) (hg : ContinuousAt g x) : ContinuousAt f x := by
  unfold ContinuousAt
  rw [he.eq_of_nhds]
  exact Filter.Tendsto.congr' he.symm hg

private lemma continuous_time_integral (D : Type*) [NormedAddCommGroup D]
    {T : Type*} [TopologicalSpace T] [ChartedSpace D T] [CompactSpace T]
    (u : ℝ → T → ℝ)
    (hu : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y : T,
      ContinuousAt (fun p : ℝ × T => u p.1 p.2) (s,y)) :
    Continuous (fun y => ∫ t, u t y ∂timeMeasure) := by
  have hcomp : IsCompact (Icc (0 : ℝ) 1 ×ˢ (univ : Set T)) :=
    isCompact_Icc.prod isCompact_univ
  have hc : ContinuousOn (fun p : ℝ × T => u p.1 p.2)
      (Icc (0 : ℝ) 1 ×ˢ (univ : Set T)) :=
    fun p hp => (hu p.1 hp.1 p.2).continuousWithinAt
  obtain ⟨C,hC⟩ := hcomp.exists_bound_of_continuousOn hc
  have hi (y : T) : Integrable (fun t => u t y) timeMeasure := by
    apply time_integrable
    intro t ht
    have h : ContinuousAt (fun s : ℝ => (s,y)) t :=
      continuousAt_id.prodMk continuousAt_const
    have h' : ContinuousAt (fun s => u s y) t :=
      Filter.Tendsto.comp (hu t ht y) h
    exact h'.continuousWithinAt
  have hI : Integrable (fun _ : ℝ => C) timeMeasure := time_integrable continuousOn_const
  apply continuous_iff_continuousAt.mpr
  intro y
  let c := chartAt D y
  have hy : y ∈ c.source := mem_chart_source D y
  have hchart : ContinuousAt (fun x : D => ∫ t, u t (c.symm x) ∂timeMeasure) (c y) := by
    have hm : ∀ᶠ x in 𝓝 (c y), AEStronglyMeasurable
        (fun t => u t (c.symm x)) timeMeasure :=
      Eventually.of_forall fun x => (hi (c.symm x)).aestronglyMeasurable
    have hb : ∀ᶠ x in 𝓝 (c y), ∀ᵐ t ∂timeMeasure, ‖u t (c.symm x)‖ ≤ C :=
      Eventually.of_forall fun x => time_ae.mono fun t ht =>
        hC (t,c.symm x) ⟨ht,mem_univ _⟩
    have hl : ∀ᵐ t ∂timeMeasure, Tendsto (fun x : D => u t (c.symm x))
        (𝓝 (c y)) (𝓝 (u t (c.symm (c y)))) := by
      filter_upwards [time_ae] with t ht
      have h : ContinuousAt (fun x : D => (t,c.symm x)) (c y) :=
        continuousAt_const.prodMk (c.symm.continuousAt (c.map_source hy))
      have hlim := Filter.Tendsto.comp (hu t ht (c.symm (c y))).tendsto h.tendsto
      exact hlim
    exact tendsto_integral_filter_of_dominated_convergence
      (F := fun (x : D) t => u t (c.symm x)) (f := fun t => u t (c.symm (c y)))
      (fun _ => C) hm hb hI hl
  have he : (fun x => ∫ t, u t x ∂timeMeasure) =ᶠ[𝓝 y]
      (fun x => ∫ t, u t (c.symm (c x)) ∂timeMeasure) := by
    filter_upwards [c.open_source.mem_nhds hy] with x hx
    rw [c.left_inv hx]
  exact continuousAt_local he (Filter.Tendsto.comp hchart (c.continuousAt hy))

variable {D B : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {S : Set D} {F : ℝ → D → B}

private def SliceSmooth (W : Type*) [NormedAddCommGroup W] [NormedSpace ℝ W]
    (F : ℝ → D → B) (s : ℝ) (z : D) : Prop :=
  ∃ (r : ℝ → W) (H : W × D → B), ContinuousAt r s ∧
    ContDiffAt ℝ (↑(⊤ : ℕ∞)) H (r s,z) ∧
    (fun p : ℝ × D => F p.1 p.2) =ᶠ[𝓝 (s,z)]
      (fun p => H (r p.1,p.2))

private def SmoothFamily (W : Type*) [NormedAddCommGroup W] [NormedSpace ℝ W]
    (S : Set D) (F : ℝ → D → B) : Prop :=
  ∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ S, SliceSmooth W F s z

private lemma slice_cont {s : ℝ} {z : D} (h : SliceSmooth W F s z) :
    ContinuousAt (fun p : ℝ × D => F p.1 p.2) (s,z) := by
  obtain ⟨r,H,hr,hH,he⟩ := h
  have hc : ContinuousAt (fun p : ℝ × D => (r p.1,p.2)) (s,z) :=
    (hr.comp continuousAt_fst).prodMk continuousAt_snd
  exact continuousAt_local he (Filter.Tendsto.comp hH.continuousAt hc)

private lemma slice_step {s : ℝ} {z : D} (h : SliceSmooth W F s z) :
    DifferentiableAt ℝ (F s) z ∧ SliceSmooth W (fun t => fderiv ℝ (F t)) s z := by
  obtain ⟨r,H,hr,hH,he⟩ := h
  let j : D →L[ℝ] W × D := (0 : D →L[ℝ] W).prod (ContinuousLinearMap.id ℝ D)
  let H' : W × D → D →L[ℝ] B := fun p => (fderiv ℝ H p).comp j
  have hf : ContDiffAt ℝ (↑(⊤ : ℕ∞)) (fderiv ℝ H) (r s,z) :=
    hH.fderiv_right (by simp)
  have hH' : ContDiffAt ℝ (↑(⊤ : ℕ∞)) H' (r s,z) := by
    exact hf.clm_comp contDiffAt_const
  have hc : ContinuousAt (fun p : ℝ × D => (r p.1,p.2)) (s,z) :=
    (hr.comp continuousAt_fst).prodMk continuousAt_snd
  have h1 : ContDiffAt ℝ 1 H (r s,z) := hH.of_le (by simp)
  have hn : ∀ᶠ p in 𝓝 (r s,z), ContDiffAt ℝ 1 H p := by
    apply h1.eventually; simp
  obtain ⟨U,hU,ho,hu⟩ := mem_nhds_iff.mp
    (show {p : ℝ × D | F p.1 p.2 = H (r p.1,p.2)} ∈ 𝓝 (s,z) from he)
  have hd : ∀ᶠ p in 𝓝 (s,z), HasFDerivAt (F p.1) (H' (r p.1,p.2)) p.2 := by
    filter_upwards [ho.mem_nhds hu, hc.tendsto.eventually hn] with p hp hh
    have hconst : HasFDerivAt (fun _ : D => r p.1) (0 : D →L[ℝ] W) p.2 :=
      by apply hasFDerivAt_const
    have hid : HasFDerivAt (fun y : D => y) (ContinuousLinearMap.id ℝ D) p.2 :=
      by apply hasFDerivAt_id
    have hj : HasFDerivAt (fun y : D => (r p.1,y)) j p.2 := hconst.prodMk hid
    refine ((hh.differentiableAt (by simp)).hasFDerivAt.comp p.2 hj).congr_of_eventuallyEq ?_
    have hq : ContinuousAt (fun y : D => (p.1,y)) p.2 :=
      continuousAt_const.prodMk continuousAt_id
    filter_upwards [hq (ho.mem_nhds hp)] with y hy
    exact hU hy
  exact ⟨hd.self_of_nhds.differentiableAt,r,H',hr,hH',hd.mono fun _ h => h.fderiv⟩

private lemma family_next (h : SmoothFamily W S F) :
    SmoothFamily W S (fun t => fderiv ℝ (F t)) :=
  fun s hs z hz => (slice_step (h s hs z hz)).2

private lemma family_continuous (h : SmoothFamily W S F) {z : D} (hz : z ∈ S) :
    ContinuousOn (fun t => F t z) (Icc (0 : ℝ) 1) := by
  intro s hs
  have hc : ContinuousAt (fun t : ℝ => (t,z)) s :=
    continuousAt_id.prodMk continuousAt_const
  have h' : ContinuousAt (fun t => F t z) s :=
    Filter.Tendsto.comp (slice_cont (h s hs z hz)) hc
  exact h'.continuousWithinAt

private def timeMean (F : ℝ → D → B) (z : D) : B := ∫ t, F t z ∂timeMeasure

variable [ProperSpace D]

private lemma mean_derivative (ho : IsOpen S) (h : SmoothFamily W S F)
    {z : D} (hz : z ∈ S) :
    HasFDerivAt (timeMean F) (timeMean (fun t => fderiv ℝ (F t)) z) z := by
  obtain ⟨ε,hε,hε'⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds hz)
  let r := ε / 2
  have hr : 0 < r := by dsimp only [r]; linarith
  have hr' : r < ε := by dsimp only [r]; linarith
  have hball : Metric.closedBall z r ⊆ S := fun x hx =>
    hε' (Metric.mem_ball.mpr (lt_of_le_of_lt (Metric.mem_closedBall.mp hx) hr'))
  have hd := family_next h
  have hc : ContinuousOn (fun p : ℝ × D => fderiv ℝ (F p.1) p.2)
      (Icc (0 : ℝ) 1 ×ˢ Metric.closedBall z r) :=
    fun p hp => (slice_cont (hd p.1 hp.1 p.2 (hball hp.2))).continuousWithinAt
  have hk : IsCompact (Icc (0 : ℝ) 1 ×ˢ Metric.closedBall z r) :=
    isCompact_Icc.prod (isCompact_closedBall _ _)
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuousOn hc
  have hm : ∀ᶠ x in 𝓝 z, AEStronglyMeasurable (fun t => F t x) timeMeasure := by
    filter_upwards [ho.mem_nhds hz] with x hx
    exact (time_integrable (family_continuous h hx)).aestronglyMeasurable
  have hi := time_integrable (family_continuous h hz)
  have hi' := time_integrable (family_continuous hd hz)
  have hb : ∀ᵐ t ∂timeMeasure, ∀ x ∈ Metric.ball z r, ‖fderiv ℝ (F t) x‖ ≤ C :=
    time_ae.mono fun t ht x hx => hC (t,x) ⟨ht,Metric.ball_subset_closedBall hx⟩
  have hI : Integrable (fun _ : ℝ => C) timeMeasure := time_integrable continuousOn_const
  have hder : ∀ᵐ t ∂timeMeasure, ∀ x ∈ Metric.ball z r,
      HasFDerivAt (F t) (fderiv ℝ (F t) x) x :=
    time_ae.mono fun t ht x hx =>
      (slice_step (h t ht x (hball (Metric.ball_subset_closedBall hx)))).1.hasFDerivAt
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun x t => F t x) (F' := fun x t => fderiv ℝ (F t) x)
    (bound := fun _ => C) (Metric.ball_mem_nhds z hr) hm hi
    hi'.aestronglyMeasurable hb hI hder

private lemma mean_order (ho : IsOpen S) (h : SmoothFamily W S F) (k : ℕ) :
    ContDiffOn ℝ k (timeMean F) S := by
  induction k generalizing B with
  | zero =>
    rw [Nat.cast_zero, contDiffOn_zero]
    exact fun z hz => (mean_derivative ho h hz).continuousAt.continuousWithinAt
  | succ k ih =>
    have hd : DifferentiableOn ℝ (timeMean F) S := fun z hz =>
      (mean_derivative ho h hz).differentiableAt.differentiableWithinAt
    have hi : ContDiffOn ℝ k (timeMean (fun t => fderiv ℝ (F t))) S :=
      ih (family_next h)
    have hg : ContDiffOn ℝ k (fderiv ℝ (timeMean F)) S :=
      hi.congr (fun z hz => (mean_derivative ho h hz).fderiv)
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen ho]
    exact ⟨hd,by simp,hg⟩

private lemma mean_smooth (ho : IsOpen S) (h : SmoothFamily W S F) :
    ContDiffOn ℝ (↑(⊤ : ℕ∞)) (timeMean F) S := by
  exact contDiffOn_infty.mpr (mean_order ho h)

end Integration

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [IsScalarTower ℝ ℂ E] {P : LieChart G E}

private abbrev leftSpeed (P : LieChart G E) (X : E) (c : ℝ → G) (s : ℝ) : Prop :=
  P.Curve (fun t => (c s)⁻¹ * c (s+t)) X

private lemma pair_rate {D B : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup B] [NormedSpace ℝ B] {f : ℝ → D} {g : ℝ → B}
    {v : D} {w : B} {s : ℝ} (hf : HasDerivAt f v s) (hg : HasDerivAt g w s) :
    HasDerivAt (fun t => (f t,g t)) (v,w) s := by
  exact hf.prodMk hg

private def differenceChart (P : LieChart G E) (p : E × E) : E :=
  P.e ((P.e.symm p.1)⁻¹ * P.e.symm p.2)

private lemma differenceChart_near (P : LieChart G E) :
    ∀ᶠ x in 𝓝 (0 : E), x ∈ P.e.target ∧
      ContDiffAt ℂ 1 (differenceChart P) (x,x) := by
  let j : E → E := fun z => P.e (P.e.symm z)⁻¹
  let k : E × E → E × E := fun p => (j p.1,p.2)
  let m : E × E → E := fun p => P.e (P.e.symm p.1 * P.e.symm p.2)
  have hj : ContDiffAt ℂ 1 j 0 := P.inversion.of_le (by simp)
  have hk : ContDiffAt ℂ 1 k (0,0) :=
    (hj.comp (0,0) contDiffAt_fst).prodMk contDiffAt_snd
  have hm : ContDiffAt ℂ 1 m (k (0,0)) := by
    have he : k (0,0) = (0,0) := by simp only [k,j,P.symm_zero,inv_one,P.centre]
    rw [he]
    exact P.product.of_le (by simp)
  have hd : ContDiffAt ℂ 1 (differenceChart P) (0,0) := by
    refine (hm.comp (0,0) hk).congr_of_eventuallyEq ?_
    have hfst : Tendsto Prod.fst (𝓝 ((0,0) : E × E)) (𝓝 0) := continuousAt_fst
    have hinv : ContinuousAt (fun p : E × E => P.e.symm p.1) (0,0) :=
      Filter.Tendsto.comp (P.e.symm.continuousAt P.zero_mem) hfst
    have hc : ContinuousAt (fun p : E × E => (P.e.symm p.1)⁻¹) (0,0) := hinv.inv
    have h0 : (P.e.symm 0)⁻¹ ∈ P.e.source := by
      rw [P.symm_zero,inv_one]
      exact P.one_mem
    filter_upwards [hc (P.e.open_source.mem_nhds h0)] with p hp
    simp only [Function.comp_apply,differenceChart,m,k,j,P.e.left_inv hp]
  have hn : ∀ᶠ p in 𝓝 ((0,0) : E × E), ContDiffAt ℂ 1 (differenceChart P) p := by
    apply hd.eventually; simp
  have hdiag : ContinuousAt (fun x : E => (x,x)) 0 :=
    continuousAt_id.prodMk continuousAt_id
  exact (show ∀ᶠ x in 𝓝 (0 : E), x ∈ P.e.target from
    P.e.open_target.mem_nhds P.zero_mem).and (hdiag.tendsto.eventually hn)

/-- Short chart segments give paths with a continuous left logarithmic
velocity. Connectedness will propagate the potential formula to all of G. -/
private lemma short_arcs (P : LieChart G E) :
    ∀ᶠ g in 𝓝 (1 : G), ∃ (a : ℝ → G) (X : ℝ → E), a 0 = 1 ∧ a 1 = g ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ContinuousAt a s ∧ ContinuousAt X s ∧
        leftSpeed P (X s) a s := by
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp
    (show {x : E | x ∈ P.e.target ∧ ContDiffAt ℂ 1 (differenceChart P) (x,x)} ∈
      𝓝 0 from differenceChart_near P)
  have ht : Tendsto P.e (𝓝 (1 : G)) (𝓝 0) := by
    simpa only [ContinuousAt,P.centre] using P.e.continuousAt P.one_mem
  filter_upwards [P.e.open_source.mem_nhds P.one_mem,
    ht (Metric.ball_mem_nhds (0 : E) hr)] with g hg hgb
  let v := P.e g
  let a : ℝ → G := fun s => P.e.symm (s • v)
  let X : ℝ → E := fun s => fderiv ℂ (differenceChart P) (s • v,s • v) (0,v)
  refine ⟨a,X,by simp only [a,zero_smul,P.symm_zero],
    by simp only [a,v,one_smul,P.e.left_inv hg],?_⟩
  intro s hs
  have hv : ‖v‖ < r := by
    have hvb : v ∈ Metric.ball (0 : E) r := hgb
    simpa only [Metric.mem_ball,dist_zero_right] using hvb
  have hv' : s • v ∈ Metric.ball (0 : E) r := by
    rw [Metric.mem_ball,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg hs.1]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg v) hs.2) hv
  obtain ⟨hsrc,hsm⟩ := hb hv'
  have hline : ContinuousAt (fun t : ℝ => t • v) s :=
    continuousAt_id.smul continuousAt_const
  have ha : ContinuousAt a s := Filter.Tendsto.comp (P.e.symm.continuousAt hsrc) hline
  have hdf : ContDiffAt ℂ 0 (fderiv ℂ (differenceChart P)) (s • v,s • v) :=
    hsm.fderiv_right (by simp)
  have hdiag : ContinuousAt
      (fun t : ℝ => fderiv ℂ (differenceChart P) (t • v,t • v)) s :=
    Filter.Tendsto.comp hdf.continuousAt (hline.prodMk hline)
  have hX : ContinuousAt X s :=
    hdiag.clm_apply (show ContinuousAt (fun _ : ℝ => ((0 : E),v)) s from continuousAt_const)
  refine ⟨ha,hX,by simp,?_,?_⟩
  · have hshift : ContinuousAt a (s+0) := by simpa only [add_zero] using ha
    exact continuousAt_const.mul (hshift.comp (continuousAt_const.add continuousAt_id))
  · have hd : HasFDerivAt (differenceChart P)
        ((fderiv ℂ (differenceChart P) (s • v,s • v)).restrictScalars ℝ)
        (s • v,(s+(0 : ℝ)) • v) := by
      rw [add_zero]
      exact (hsm.differentiableAt (by simp)).hasFDerivAt.restrictScalars ℝ
    have hline' : HasDerivAt (fun t : ℝ => (s+t) • v) v 0 := by
      simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).const_add s).smul_const v
    exact hd.comp_hasDerivAt 0 (pair_rate (hasDerivAt_const (0 : ℝ) (s • v)) hline')

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
    [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
    [IsManifold 𝓘(ℂ, Coord n) (↑(⊤ : ℕ∞)) Y]

omit [CompactSpace Y] [T2Space Y] [IsManifold 𝓘(ℂ, Coord n) (↑(⊤ : ℕ∞)) Y] in
private lemma smooth_composed (f : Bihol n Y) {u : Y → ℝ}
    (hu : SmoothPotential (n := n) u) : SmoothPotential (n := n) (u ∘ f.e) :=
  ⟨hu.1.comp f.e.continuous, fun c => hu.2 (move f c)⟩

private lemma action_recover (A : HolAction P n Y) (a : G) (ha : a ∈ P.e.source)
    (c : Patch n Y) (z : Coord n)
    (hm : (A.back a).e (c.param z) ∈ c.param '' c.dom) :
    c.param (A.coord c (P.e a,z)) = (A.back a).e (c.param z) := by
  obtain ⟨w,hw,he⟩ := hm
  have h : A.coord c (P.e a,z) = A.coord c (0,w) := by
    simp only [HolAction.coord,actionCoordinate,P.e.left_inv ha,P.symm_zero,A.one,he]
  rw [h,A.coord_zero c w hw,he]

omit [BorelSpace Y] [CompactSpace Y] [T2Space Y] [IsManifold 𝓘(ℂ, Coord n) (↑(⊤ : ℕ∞)) Y] in
private lemma ddc_sum {u v : Y → ℝ} (hu : SmoothPotential (n := n) u)
    (hv : SmoothPotential (n := n) v) (c : Patch n Y) (z : Coord n) (hz : z ∈ c.dom)
    (a b : Coord n) : ddc (u+v) c z a b = ddc u c z a b + ddc v c z a b := by
  let f := u ∘ c.param
  let g := v ∘ c.param
  have hn := c.openDom.mem_nhds hz
  have hf : ContDiffAt ℝ (↑(⊤ : ℕ∞)) (fderiv ℝ f) z :=
    ((hu.2 c).contDiffAt hn).fderiv_right (by simp)
  have hg : ContDiffAt ℝ (↑(⊤ : ℕ∞)) (fderiv ℝ g) z :=
    ((hv.2 c).contDiffAt hn).fderiv_right (by simp)
  have he : fderiv ℝ ((u+v) ∘ c.param) =ᶠ[𝓝 z]
      (fun x => fderiv ℝ f x + fderiv ℝ g x) := by
    filter_upwards [hn] with x hx
    have h₁ := ((hu.2 c).contDiffAt (c.openDom.mem_nhds hx)).differentiableAt (by simp)
    have h₂ := ((hv.2 c).contDiffAt (c.openDom.mem_nhds hx)).differentiableAt (by simp)
    exact (h₁.hasFDerivAt.add h₂.hasFDerivAt).fderiv
  have hh := (((hf.differentiableAt (by simp)).hasFDerivAt.add
    (hg.differentiableAt (by simp)).hasFDerivAt).congr_of_eventuallyEq he).fderiv
  unfold ddc
  rw [hh]
  simp only [add_apply,f,g]
  ring

omit [BorelSpace Y] [CompactSpace Y] [T2Space Y] [IsManifold 𝓘(ℂ, Coord n) (↑(⊤ : ℕ∞)) Y] in
private lemma potential_trans {η ρ τ : Forms n Y} (h : PotentialClass η ρ)
    (h' : PotentialClass ρ τ) : PotentialClass η τ := by
  obtain ⟨hη,_,u,hu,he⟩ := h
  obtain ⟨_,hτ,v,hv,he'⟩ := h'
  refine ⟨hη,hτ,u+v,⟨hu.1.add hv.1,fun c => (hu.2 c).add (hv.2 c)⟩,?_⟩
  intro c z hz a b
  rw [he' c z hz a b,he c z hz a b,ddc_sum hu hv c z hz a b,add_assoc]

omit [IsTopologicalGroup G] [IsScalarTower ℝ ℂ E] in
private lemma orbitKahler (A : HolAction P n Y) {ω : Forms n Y} (hw : Kahler ω)
    (g : G) : Kahler (A.orbit ω g) := by
  let f := A.back g
  refine ⟨fun c => hw.1 (move f c), ?_⟩
  intro c d z φ hz hd hφ he u v
  exact hw.2 (move f c) (move f d) z φ hz hd hφ
    (he.mono fun _ h => congrArg f.e h) u v

omit [IsTopologicalGroup G] [IsScalarTower ℝ ℂ E] in
private lemma potential_pull (A : HolAction P n Y) {η ρ : Forms n Y}
    (h : PotentialClass η ρ) (g : G) :
    PotentialClass (A.orbit η g) (A.orbit ρ g) := by
  obtain ⟨hη,hρ,u,hu,he⟩ := h
  refine ⟨A.orbitKahler hη g,A.orbitKahler hρ g,
    u ∘ (A.back g).e,smooth_composed (A.back g) hu,?_⟩
  intro c z hz a b
  exact he (move (A.back g) c) z hz a b

private lemma integrate_evaluations {B : Type*} [NormedAddCommGroup B]
    [NormedSpace ℝ B] [CompleteSpace B] {f : ℝ → B}
    (hf : ContinuousOn f (Icc (0 : ℝ) 1)) (l r : B →L[ℝ] ℝ) :
    ContinuousOn (fun t => (l (f t) - r (f t)) / 2) (Icc (0 : ℝ) 1) ∧
      (l (∫ t, f t ∂timeMeasure) - r (∫ t, f t ∂timeMeasure)) / 2 =
        ∫ t, (l (f t) - r (f t)) / 2 ∂timeMeasure := by
  have hc (L : B →L[ℝ] ℝ) : ContinuousOn (fun t => L (f t)) (Icc (0 : ℝ) 1) :=
    L.continuous.comp_continuousOn hf
  have he (L : B →L[ℝ] ℝ) :
      L (∫ t, f t ∂timeMeasure) = ∫ t, L (f t) ∂timeMeasure := by
    have h := L.integral_comp_comm (time_integrable hf)
    exact h.symm
  have hhalf (x : ℝ) : x / 2 = (2 : ℝ)⁻¹ * x := by
    rw [div_eq_mul_inv,mul_comm]
  simp only [hhalf]
  constructor
  · exact continuousOn_const.mul ((hc l).sub (hc r))
  · rw [he l,he r,integral_const_mul,
      integral_sub (time_integrable (hc l)) (time_integrable (hc r))]

omit [BorelSpace Y] [CompactSpace Y] [T2Space Y] [IsManifold 𝓘(ℂ, Coord n) (↑(⊤ : ℕ∞)) Y] in
/-- Two applications of differentiation under the integral commute the
compact-parameter integral with the chart formula for i∂∂̄. -/
private lemma average_ddc {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (u : ℝ → Y → ℝ) (c : Patch n Y)
    (h : SmoothFamily W c.dom (fun t => u t ∘ c.param))
    (z : Coord n) (hz : z ∈ c.dom) (a b : Coord n) :
    ContinuousOn (fun t => ddc (u t) c z a b) (Icc (0 : ℝ) 1) ∧
    ddc (fun y => ∫ t, u t y ∂timeMeasure) c z a b =
      ∫ t, ddc (u t) c z a b ∂timeMeasure := by
  let : ProperSpace (Coord n) := FiniteDimensional.proper ℝ (Coord n)
  let F := fun t => u t ∘ c.param
  let F₁ := fun t => fderiv ℝ (F t)
  let F₂ := fun t => fderiv ℝ (F₁ t)
  have h₁ : SmoothFamily W c.dom F₁ := family_next h
  have h₂ : SmoothFamily W c.dom F₂ := family_next h₁
  let ev (v w : Coord n) : (Coord n →L[ℝ] Coord n →L[ℝ] ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.apply ℝ ℝ w).comp
      (ContinuousLinearMap.apply ℝ (Coord n →L[ℝ] ℝ) v)
  have he := integrate_evaluations (family_continuous h₂ hz)
    (ev b (Complex.I • a)) (ev a (Complex.I • b))
  constructor
  · exact he.1
  · have hfirst : fderiv ℝ (timeMean F) =ᶠ[𝓝 z] timeMean F₁ := by
      filter_upwards [c.openDom.mem_nhds hz] with x hx
      exact (mean_derivative c.openDom h hx).fderiv
    have hsecond : fderiv ℝ (fderiv ℝ (timeMean F)) z = timeMean F₂ z :=
      ((mean_derivative c.openDom h₁ hz).congr_of_eventuallyEq hfirst).fderiv
    change (fderiv ℝ (fderiv ℝ (timeMean F)) z b (Complex.I • a) -
      fderiv ℝ (fderiv ℝ (timeMean F)) z a (Complex.I • b)) / 2 = _
    rw [hsecond]
    exact he.2

variable [FiniteDimensional ℝ E]

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
    [IsManifold 𝓘(ℂ, Coord n) (↑(⊤ : ℕ∞)) Y] in
/-- Expand in a finite real basis to justify smooth evaluation of the
infinitesimal potentials. -/
private lemma smooth_evaluation (T : E →ₗ[ℝ] (Y → ℝ))
    (hT : ∀ v, SmoothPotential (n := n) (T v)) :
    Continuous (fun p : E × Y => T p.1 p.2) ∧
    ∀ (c : Patch n Y) (z : Coord n), z ∈ c.dom → ∀ v : E,
      ContDiffAt ℝ (↑(⊤ : ℕ∞)) (fun p : E × Coord n => T p.1 (c.param p.2)) (v,z) := by
  let b := Module.finBasis ℝ E
  let l (i : Fin (Module.finrank ℝ E)) : E →L[ℝ] ℝ := (b.coord i).toContinuousLinearMap
  have hexp (v : E) (y : Y) : T v y = ∑ i, l i v * T (b i) y := by
    have he := congrArg T (b.sum_repr v)
    simp only [map_sum,map_smul] at he
    have h := congrFun he y
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at h
    exact h.symm
  constructor
  · have hsum (S : Finset (Fin (Module.finrank ℝ E))) :
        Continuous (fun p : E × Y => ∑ i ∈ S, l i p.1 * T (b i) p.2) := by
      induction S using Finset.induction_on with
      | empty => simp only [Finset.sum_empty]; exact continuous_const
      | @insert i S hi ih =>
        simp only [Finset.sum_insert hi]
        exact (((l i).continuous.comp continuous_fst).mul
          ((hT (b i)).1.comp continuous_snd)).add ih
    rw [show (fun p : E × Y => T p.1 p.2) =
      (fun p => ∑ i, l i p.1 * T (b i) p.2) from funext fun p => hexp p.1 p.2]
    exact hsum Finset.univ
  · intro c z hz v
    have hsum (S : Finset (Fin (Module.finrank ℝ E))) :
        ContDiffAt ℝ (↑(⊤ : ℕ∞))
          (fun p : E × Coord n => ∑ i ∈ S, l i p.1 * T (b i) (c.param p.2)) (v,z) := by
      induction S using Finset.induction_on with
      | empty => simp only [Finset.sum_empty]; exact contDiffAt_const
      | @insert i S hi ih =>
        simp only [Finset.sum_insert hi]
        have h₁ : ContDiffAt ℝ (↑(⊤ : ℕ∞)) (fun p : E × Coord n => l i p.1) (v,z) :=
          (l i).contDiff.contDiffAt.comp (v,z) contDiffAt_fst
        have h₂ := ((hT (b i)).2 c).contDiffAt (c.openDom.mem_nhds hz)
        exact (h₁.mul (h₂.comp (v,z) contDiffAt_snd)).add ih
    rw [show (fun p : E × Coord n => T p.1 (c.param p.2)) =
      (fun p => ∑ i, l i p.1 * T (b i) (c.param p.2)) from
        funext fun p => hexp p.1 (c.param p.2)]
    exact hsum Finset.univ

private lemma transported_family (A : HolAction P n Y) (T : E →ₗ[ℝ] (Y → ℝ))
    (hT : ∀ v, SmoothPotential (n := n) (T v)) (a : ℝ → G) (X : ℝ → E)
    (ha : ∀ s ∈ Icc (0 : ℝ) 1, ContinuousAt a s ∧ ContinuousAt X s)
    (c : Patch n Y) :
    SmoothFamily (E × E) c.dom (fun s => (T (X s) ∘ (A.back (a s)).e) ∘ c.param) := by
  intro s hs z hz
  let d := move (A.back (a s)) c
  let b : ℝ → G := fun t => (a s)⁻¹ * a t
  let r : ℝ → E × E := fun t => (X t,P.e (b t))
  let U : E × Coord n → ℝ := fun p => T p.1 (d.param p.2)
  let k : (E × E) × Coord n → E × Coord n := fun p => (p.1.2,p.2)
  let j : (E × E) × Coord n → E × Coord n := fun p => (p.1.1,A.coord d (k p))
  have hb : ContinuousAt b s := continuousAt_const.mul (ha s hs).1
  have hbs : b s = 1 := inv_mul_cancel _
  have hsrc : b s ∈ P.e.source := by rw [hbs]; exact P.one_mem
  have hr : ContinuousAt r s :=
    (ha s hs).2.prodMk ((P.e.continuousAt hsrc).comp hb)
  have h0 : P.e (b s) = 0 := by rw [hbs,P.centre]
  have hk : ContDiffAt ℝ (↑(⊤ : ℕ∞)) k (r s,z) :=
    (contDiffAt_snd.comp (r s,z) contDiffAt_fst).prodMk contDiffAt_snd
  have hcoord : ContDiffAt ℝ (↑(⊤ : ℕ∞)) (A.coord d) (k (r s,z)) := by
    change ContDiffAt ℝ (↑(⊤ : ℕ∞)) (A.coord d) (P.e (b s),z)
    rw [h0]
    exact (A.regular d z hz).1
  have hj : ContDiffAt ℝ (↑(⊤ : ℕ∞)) j (r s,z) :=
    (contDiffAt_fst.comp (r s,z) contDiffAt_fst).prodMk (hcoord.comp (r s,z) hk)
  have hU : ContDiffAt ℝ (↑(⊤ : ℕ∞)) U (j (r s,z)) := by
    change ContDiffAt ℝ (↑(⊤ : ℕ∞)) U (X s,A.coord d (P.e (b s),z))
    rw [h0,A.coord_zero d z hz]
    exact (smooth_evaluation T hT).2 d z hz (X s)
  refine ⟨r,U ∘ j,hr,hU.comp (r s,z) hj,?_⟩
  have hfst : Tendsto Prod.fst (𝓝 (s,z)) (𝓝 s) := continuousAt_fst
  have hsnd : Tendsto Prod.snd (𝓝 (s,z)) (𝓝 z) := continuousAt_snd
  have hb' : ContinuousAt (fun p : ℝ × Coord n => b p.1) (s,z) := by
    have hcomp := Filter.Tendsto.comp hb.tendsto hfst
    exact hcomp
  have hd' : ContinuousAt (fun p : ℝ × Coord n => d.param p.2) (s,z) := by
    have hcomp := Filter.Tendsto.comp (d.hol z hz).continuousAt.tendsto hsnd
    exact hcomp
  have hact := A.joint.continuousAt.comp (hb'.prodMk hd')
  have hm : (A.back (b s)).e (d.param z) ∈ d.param '' d.dom := by
    rw [hbs,A.one]
    exact ⟨z,hz,rfl⟩
  filter_upwards [hb' (P.e.open_source.mem_nhds hsrc),
    hact (d.openImage.mem_nhds hm)] with p hp hp'
  change T (X p.1) ((A.back (a p.1)).e (c.param p.2)) =
    T (X p.1) (d.param (A.coord d (P.e (b p.1),p.2)))
  rw [action_recover A (b p.1) hp d p.2 hp']
  change T (X p.1) ((A.back (a p.1)).e (c.param p.2)) =
    T (X p.1) ((A.back (b p.1)).e ((A.back (a s)).e (c.param p.2)))
  rw [← A.mul,show a s * b p.1 = a p.1 from mul_inv_cancel_left _ _]

/-- Integrate the transported scalar potentials along a short path. -/
private lemma arc_potential (A : HolAction P n Y) {ω : Forms n Y} (hw : Kahler ω)
    (a : ℝ → G) (X : ℝ → E) (h0 : a 0 = 1)
    (ha : ∀ s ∈ Icc (0 : ℝ) 1, ContinuousAt a s ∧ ContinuousAt X s ∧
      leftSpeed P (X s) a s) : PotentialClass ω (A.orbit ω (a 1)) := by
  obtain ⟨L,hL,_⟩ := A.orbitPotentials hw
  let T := (smoothFunctions n Y).subtype.comp L
  let u : ℝ → Y → ℝ := fun s => T (X s) ∘ (A.back (a s)).e
  let U : Y → ℝ := fun y => ∫ t, u t y ∂timeMeasure
  have hT : ∀ v, SmoothPotential (n := n) (T v) := fun v => (L v).property
  have hf (c : Patch n Y) : SmoothFamily (E × E) c.dom (fun t => u t ∘ c.param) :=
    transported_family A T hT a X (fun s hs => ⟨(ha s hs).1,(ha s hs).2.1⟩) c
  have hU : SmoothPotential (n := n) U := by
    constructor
    · apply continuous_time_integral (Coord n) u
      intro s hs y
      have h₁ : ContinuousAt (fun p : ℝ × Y => (a p.1,p.2)) (s,y) :=
        ((ha s hs).1.comp continuousAt_fst).prodMk continuousAt_snd
      have h₂ : ContinuousAt (fun p : ℝ × Y => X p.1) (s,y) :=
        (ha s hs).2.1.comp continuousAt_fst
      have hjoint : ContinuousAt (fun p : G × Y => (A.back p.1).e p.2)
          (a s,y) := A.joint.continuousAt
      have hback : ContinuousAt (fun p : ℝ × Y => (A.back (a p.1)).e p.2)
          (s,y) := Filter.Tendsto.comp hjoint h₁
      have heval : ContinuousAt (fun p : E × Y => T p.1 p.2)
          (X s,(A.back (a s)).e y) := (smooth_evaluation T hT).1.continuousAt
      have hcomp := Filter.Tendsto.comp heval (h₂.prodMk hback)
      exact hcomp
    · intro c
      let : ProperSpace (Coord n) := FiniteDimensional.proper ℝ (Coord n)
      exact mean_smooth c.openDom (hf c)
  refine ⟨hw,A.orbitKahler hw (a 1),U,hU,?_⟩
  intro c z hz v w
  have hrate (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (fun t => A.orbit ω (a t) c z v w) (ddc (u s) c z v w) s := by
    have hshift : HasDerivAt (fun t => A.orbit ω (a (s+t)) c z v w)
        (ddc (u s) c z v w) 0 := by
      have h := A.orbit_derivative hw (ha s hs).2.2 (move (A.back (a s)) c) z v w
      rw [← hL (X s) (move (A.back (a s)) c) z hz v w] at h
      refine h.congr_of_eventuallyEq ?_
      refine Eventually.of_forall ?_
      intro t
      have he : A.orbit ω (a (s+t)) =
          pull (A.back (a s)) (A.orbit ω ((a s)⁻¹ * a (s+t))) := by
        rw [← A.orbit_mul,mul_inv_cancel_left]
      exact congrArg (fun ρ : Forms n Y => ρ c z v w) he
    have h₂ : HasDerivAt (fun t => A.orbit ω (a (s+t)) c z v w)
        (ddc (u s) c z v w) (-s+s) := by
      rw [neg_add_cancel]
      exact hshift
    have h₃ : HasDerivAt (fun t : ℝ => -s+t) 1 s := (hasDerivAt_id' s).const_add (-s)
    have he (t : ℝ) : s + (-s+t) = t := by abel
    simpa only [Function.comp_def,he,one_smul] using HasDerivAt.scomp s h₂ h₃
  obtain ⟨hc,hd⟩ := average_ddc u c (hf c) z hz v w
  have hi : IntervalIntegrable (fun t => ddc (u t) c z v w) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le zero_le_one]
    exact hc
  have hder : ∀ s ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun t => A.orbit ω (a t) c z v w) (ddc (u s) c z v w) s := by
    rw [uIcc_of_le zero_le_one]
    exact hrate
  have hft := intervalIntegral.integral_eq_sub_of_hasDerivAt hder hi
  change (∫ t in (0 : ℝ)..1, ddc (u t) c z v w) =
    A.orbit ω (a 1) c z v w - A.orbit ω (a 0) c z v w at hft
  rw [intervalIntegral.integral_of_le zero_le_one,h0,A.orbit_one] at hft
  have hdiff : ddc U c z v w = A.orbit ω (a 1) c z v w - ω c z v w := hd.trans hft
  rw [hdiff]
  abel

/-- Every orbit form of a connected holomorphic group action admits a
smooth global potential relative to the original Kähler form. -/
theorem orbitPotentialClass [ConnectedSpace G] (A : HolAction P n Y)
    {ω : Forms n Y} (hω : Kahler ω) (g : G) : PotentialClass ω (A.orbit ω g) := by
  let S := {g : G | PotentialClass ω (A.orbit ω g)}
  have h1 : (1 : G) ∈ S := by
    change PotentialClass ω (A.orbit ω 1)
    rw [A.orbit_one]
    refine ⟨hω,hω,0,⟨continuous_const,fun _ => contDiffOn_const⟩,?_⟩
    intro c z hz a b
    have hu : SmoothPotential (n := n) (0 : Y → ℝ) :=
      ⟨continuous_const,fun _ => contDiffOn_const⟩
    have h := ddc_sum hu hu c z hz a b
    rw [zero_add] at h
    linarith only [h]
  have hm (a b : G) (ha : a ∈ S) (hb : b ∈ S) : a*b ∈ S := by
    change PotentialClass ω (A.orbit ω (a*b))
    rw [A.orbit_mul]
    exact potential_trans ha (potential_pull A hb a)
  have near : ∀ᶠ g in 𝓝 (1 : G), g ∈ S := by
    filter_upwards [short_arcs P] with g hg
    obtain ⟨a,X,h0,hg',ha⟩ := hg
    change PotentialClass ω (A.orbit ω g)
    rw [← hg']
    exact arc_potential A hω a X h0 ha
  have hopen : IsOpen S := by
    refine isOpen_iff_mem_nhds.mpr ?_
    intro a ha
    have ht : Tendsto (fun b : G => a⁻¹ * b) (𝓝 a) (𝓝 1) := by
      simpa only [inv_mul_cancel] using
        (show Continuous (fun b : G => a⁻¹ * b) from continuous_const.mul continuous_id).tendsto a
    filter_upwards [ht.eventually near] with b hb
    simpa only [mul_inv_cancel_left] using hm a (a⁻¹*b) ha hb
  have hcomp : IsOpen Sᶜ := by
    refine isOpen_iff_mem_nhds.mpr ?_
    intro a ha
    have ht : Tendsto (fun b : G => b⁻¹ * a) (𝓝 a) (𝓝 1) := by
      simpa only [inv_mul_cancel] using
        (show Continuous (fun b : G => b⁻¹ * a) from continuous_id.inv.mul continuous_const).tendsto a
    filter_upwards [ht.eventually near] with b hb
    intro h
    apply ha
    simpa only [mul_inv_cancel_left] using hm b (b⁻¹*a) h hb
  change g ∈ S
  by_contra hn
  have hcover : (univ : Set G) ⊆ S ∪ Sᶜ := by
    intro x _
    by_cases hx : x ∈ S
    · exact Or.inl hx
    · exact Or.inr hx
  have hc : IsPreconnected (univ : Set G) := isPreconnected_univ
  obtain ⟨x,_,hx,hx'⟩ := hc S Sᶜ hopen hcomp hcover
    ⟨1,mem_univ _,h1⟩ ⟨g,mem_univ _,hn⟩
  exact hx' hx

end ComplexFiberBundle.Geometry.Mabuchi.Orbit.HolAction
end
