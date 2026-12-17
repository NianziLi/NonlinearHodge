import ComplexFiberBundle.Geometry.Mabuchi.OrbitEnergy
import ComplexFiberBundle.Geometry.Mabuchi.OrbitKillingVariations
import ComplexFiberBundle.Analysis.ComplexAnalysis.MultiComplexAnalytic

/-!
Smooth Hamiltonian potentials for the actual group orbit in Proposition 5.27.
The private, one-parameter integration estimates in InducedOrbitGeodesics
are adapted here to keep track of the endpoint as a smooth parameter.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
namespace ComplexFiberBundle.Geometry.Mabuchi.GeodesicTrace
open Orbit Orbit.LieChart InducedOrbit IntegralTransport PotentialConnection FrameComparison
namespace SmoothOrbit
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [ConnectedSpace G]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E] [FiniteDimensional ℂ E]
    {P : LieChart G E} {K : Subgroup G}
variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
    [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [ConnectedSpace Y] [T2Space Y]
    [IsManifold 𝓘(ℂ, Coord n) (↑(⊤ : ℕ∞)) Y]

variable {Ω : Forms n Y} {A : HolAction P n Y}
    {R : P.RealForm (A.stabilizer Ω)}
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
    exact h1.eventually (by simp)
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

variable [ProperSpace D] [CompleteSpace B]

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
private lemma action_zero (A : HolAction P n Y) (c : Patch n Y) (z : Coord n)
    (hz : z ∈ c.dom) : A.coord c (0,z) = z := by
  first
  | exact A.coord_zero c z hz
  | simp only [HolAction.coord,actionCoordinate,P.symm_zero,A.one]
    exact (Classical.choose_spec c.inverse z hz).1

private lemma action_recover (A : HolAction P n Y) (a : G) (ha : a ∈ P.e.source)
    (c : Patch n Y) (z : Coord n)
    (hm : (A.back a).e (c.param z) ∈ c.param '' c.dom) :
    c.param (A.coord c (P.e a,z)) = (A.back a).e (c.param z) := by
  obtain ⟨w,hw,he⟩ := hm
  have h : A.coord c (P.e a,z) = A.coord c (0,w) := by
    simp only [HolAction.coord,actionCoordinate,P.e.left_inv ha,P.symm_zero,A.one,he]
  rw [h,action_zero A c w hw,he]

/-- Smoothness in the space variable of a linear family of smooth
Hamiltonians follows by expanding in a finite real basis. -/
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

private lemma radial_ball (P : LieChart G E) :
    ∃ r : ℝ, 0 < r ∧ ∀ x ∈ Metric.ball (0 : E) r,
      x ∈ P.e.target ∧ ContDiffAt ℝ ∞ (delta P) (x,x) := by
  let invc := fun x : E => P.e (P.e.symm x)⁻¹
  let k := fun z : E × E => (invc z.1,z.2)
  have hk : ContDiffAt ℂ ∞ k (0,0) :=
    (P.inversion.comp (f := Prod.fst) (0,0) contDiffAt_fst).prodMk contDiffAt_snd
  have hm : ContDiffAt ℂ ∞ (fun z : E × E =>
      P.e (P.e.symm z.1 * P.e.symm z.2)) (k (0,0)) := by
    simp only [k,invc,P.symm_zero,inv_one,P.centre]
    exact P.product
  have hc : ContinuousAt (fun z : E × E => (P.e.symm z.1)⁻¹) (0,0) :=
    ((P.e.symm.continuousAt P.zero_mem).comp (f := Prod.fst)
      (x := ((0:E),(0:E))) continuousAt_fst).inv
  have h0 : (P.e.symm (0:E))⁻¹ ∈ P.e.source := by
    rw [P.symm_zero,inv_one]
    exact P.one_mem
  have hp : ContDiffAt ℂ 1 (delta P) (0,0) := by
    apply ((hm.comp (0,0) hk).of_le (by simp)).congr_of_eventuallyEq
    filter_upwards [hc (P.e.open_source.mem_nhds h0)] with z hz
    simp only [Function.comp_apply,delta,k,invc,P.e.left_inv hz]
  obtain ⟨V,hV,hopen,hmem⟩ := mem_nhds_iff.mp
    (show {z | ContDiffAt ℂ 1 (delta P) z} ∈ 𝓝 ((0,0) : E × E) from
      hp.eventually (by simp))
  let : CompleteSpace E := FiniteDimensional.completeSpace ℂ E
  have hd : DifferentiableOn ℂ (delta P) V := fun z hz =>
    ((show ContDiffAt ℂ 1 _ z from hV hz).differentiableAt (by simp)).differentiableWithinAt
  have han := NonlinearHodge.PaperGeometry.MultiComplexRegularity.differentiableOn_analyticOnNhd hopen hd
  have ht : Tendsto (fun x : E => (x,x)) (𝓝 0) (𝓝 (0,0)) :=
    continuousAt_id.prodMk continuousAt_id
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (P.e.open_target.mem_nhds P.zero_mem) (ht (hopen.mem_nhds hmem)))
  exact ⟨r,hr,fun x hx => ⟨(hb hx).1,((han (x,x) (hb hx).2).contDiffAt).restrict_scalars ℝ⟩⟩

private def radialSpeed (P : LieChart G E) (v : E) (s : ℝ) :=
  fderiv ℝ (delta P) (s • v,s • v) (0,v)

private lemma radial_mem {v : E} {r s : ℝ} (hv : v ∈ Metric.ball (0:E) r)
    (hs : s ∈ Icc (0:ℝ) 1) : s • v ∈ Metric.ball (0:E) r := by
  rw [Metric.mem_ball,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg hs.1]
  rw [Metric.mem_ball,dist_zero_right] at hv
  exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg v) hs.2) hv

private lemma radial_arc (P : LieChart G E) {v : E} {s : ℝ}
    (hsrc : s • v ∈ P.e.target) (hsm : ContDiffAt ℝ ∞ (delta P) (s • v,s • v)) :
    let a := fun t : ℝ => P.e.symm (t • v)
    ContinuousAt a s ∧ ContinuousAt (radialSpeed P v) s ∧
      P.Curve (fun t => (a s)⁻¹ * a (s+t)) (radialSpeed P v s) := by
  let a := fun t : ℝ => P.e.symm (t • v)
  have hline : ContinuousAt (fun t : ℝ => t • v) s :=
    continuousAt_id.smul continuousAt_const
  have ha : ContinuousAt a s := Filter.Tendsto.comp (P.e.symm.continuousAt hsrc) hline
  have hdf : ContDiffAt ℝ ∞ (fderiv ℝ (delta P)) (s • v,s • v) :=
    hsm.fderiv_right (by simp)
  have hdiag : ContinuousAt (fun t : ℝ => fderiv ℝ (delta P) (t • v,t • v)) s :=
    Filter.Tendsto.comp hdf.continuousAt (hline.prodMk hline)
  refine ⟨ha,hdiag.clm_apply continuousAt_const,by simp,?_,?_⟩
  · have hshift : ContinuousAt a (s+0) := by simpa only [add_zero] using ha
    exact continuousAt_const.mul (hshift.comp (continuousAt_const.add continuousAt_id))
  · have hd : HasFDerivAt (delta P) (fderiv ℝ (delta P) (s • v,s • v))
        (s • v,(s+(0 : ℝ)) • v) := by
      rw [add_zero]
      exact (hsm.differentiableAt (by simp)).hasFDerivAt
    have hline' : HasDerivAt (fun t : ℝ => (s+t) • v) v 0 := by
      simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).const_add s).smul_const v
    exact hd.comp_hasDerivAt 0 (pair_speed (hasDerivAt_const (0 : ℝ) (s • v)) hline')

private def Good (P : LieChart G E) (x : E) : Prop :=
  x ∈ P.e.target ∧ ContDiffAt ℝ ∞ (delta P) (x,x)

/-- Evaluation of a moving Hamiltonian in the inverse action.  The chart
on Y is transported at the point of evaluation. This only uses the action
regularity at the identity, even when the increment itself is nonzero. -/
private lemma transported {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    (T : E →ₗ[ℝ] (Y → ℝ)) (hT : ∀ v, SmoothPotential (n := n) (T v))
    (A : HolAction P n Y) {x X : D → E} {y : D → Coord n} {p : D}
    (hx : ContDiffAt ℝ ∞ x p) (hX : ContDiffAt ℝ ∞ X p)
    (hy : ContDiffAt ℝ ∞ y p) (c : Patch n Y) (hz : y p ∈ c.dom)
    (hg : Good P (x p)) :
    ContDiffAt ℝ ∞ (fun w => T (X w) ((A.back (P.e.symm (x w))).e (c.param (y w)))) p := by
  let a := P.e.symm (x p)
  let b := fun w => a⁻¹ * P.e.symm (x w)
  let d := move (A.back a) c
  have hb0 : b p = 1 := inv_mul_cancel _
  have hb : ContinuousAt b p :=
    continuousAt_const.mul ((P.e.symm.continuousAt hg.1).comp hx.continuousAt)
  have h0 : P.e (b p) = 0 := by rw [hb0,P.centre]
  have hsrc : b p ∈ P.e.source := by rw [hb0]; exact P.one_mem
  have hdiff : ContDiffAt ℝ ∞ (fun w => P.e (b w)) p :=
    hg.2.comp (f := fun w => (x p,x w)) p (contDiffAt_const.prodMk hx)
  have hcoord : ContDiffAt ℝ ∞ (A.coord d) (P.e (b p),y p) := by
    rw [h0]
    exact (A.regular d _ hz).1
  have hU : ContDiffAt ℝ ∞ (fun q : E × Coord n => T q.1 (d.param q.2))
      (X p,A.coord d (P.e (b p),y p)) := by
    rw [h0,action_zero A d _ hz]
    exact (smooth_evaluation T hT).2 d _ hz (X p)
  refine (hU.comp p (hX.prodMk (hcoord.comp p (hdiff.prodMk hy)))).congr_of_eventuallyEq ?_
  have hc : ContinuousAt (fun w => d.param (y w)) p :=
    (d.hol _ hz).continuousAt.comp hy.continuousAt
  have hact := A.joint.continuousAt.comp (hb.prodMk hc)
  have hm : (A.back (b p)).e (d.param (y p)) ∈ d.param '' d.dom := by
    rw [hb0,A.one]
    exact ⟨_,hz,rfl⟩
  filter_upwards [hb (P.e.open_source.mem_nhds hsrc),
    hact (d.openImage.mem_nhds hm)] with w hw hw'
  change T (X w) ((A.back (P.e.symm (x w))).e (c.param (y w))) =
    T (X w) (d.param (A.coord d (P.e (b w),y w)))
  rw [action_recover A (b w) hw d _ hw']
  change T (X w) ((A.back (P.e.symm (x w))).e (c.param (y w))) =
    T (X w) ((A.back (b w)).e ((A.back a).e (c.param (y w))))
  rw [← A.mul,show a * b w = P.e.symm (x w) from mul_inv_cancel_left _ _]

private def rate (h : Kahler Ω) (R : P.RealForm (A.stabilizer Ω))
    (M : MomentMap A Ω) (v : E) (s : ℝ) (y : Y) : ℝ :=
  M.tangent R h (radialSpeed P v s) ((A.back (P.e.symm (s • v))).e y)

private def primitive (h : Kahler Ω) (R : P.RealForm (A.stabilizer Ω))
    (M : MomentMap A Ω) (v : E) (y : Y) : ℝ :=
  ∫ s, rate h R M v s y ∂timeMeasure

private lemma rate_joint {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    (h : Kahler Ω) (R : P.RealForm (A.stabilizer Ω)) (M : MomentMap A Ω)
    (c : Patch n Y) {x : D → E} {s : D → ℝ} {y : D → Coord n} {p : D}
    (hx : ContDiffAt ℝ ∞ x p) (hs : ContDiffAt ℝ ∞ s p)
    (hy : ContDiffAt ℝ ∞ y p) (hz : y p ∈ c.dom)
    (hg : Good P (s p • x p)) :
    ContDiffAt ℝ ∞ (fun w => rate h R M (x w) (s w) (c.param (y w))) p := by
  have hu := hs.smul hx
  have hd : ContDiffAt ℝ ∞ (fderiv ℝ (delta P)) (s p • x p,s p • x p) :=
    hg.2.fderiv_right (by simp)
  have hv : ContDiffAt ℝ ∞ (fun w => radialSpeed P (x w) (s w)) p :=
    (hd.comp p (hu.prodMk hu)).clm_apply (contDiffAt_const.prodMk hx)
  exact transported _ (M.tangent_smooth R h) A hu hv hy c hz hg

private lemma primitive_joint (h : Kahler Ω) (R : P.RealForm (A.stabilizer Ω))
    (M : MomentMap A Ω) {r : ℝ} (hr : 0 < r)
    (hb : ∀ x ∈ Metric.ball (0:E) r, Good P x)
    (c : Patch n Y) (z : Coord n) (hz : z ∈ c.dom) :
    ContDiffAt ℝ ∞ (fun w : E × Coord n => primitive h R M w.1 (c.param w.2)) (0,z) := by
  let V := Fin (Module.finrank ℝ E) → ℝ
  let L : E ≃L[ℝ] V := (Module.finBasis ℝ E).equivFun.toContinuousLinearEquiv
  let W := L.symm ⁻¹' Metric.ball (0:E) r
  have ho : IsOpen W := Metric.isOpen_ball.preimage L.symm.continuous
  have h0 : L 0 ∈ W := by
    change L.symm (L 0) ∈ Metric.ball (0:E) r
    rw [L.symm_apply_apply]
    exact Metric.mem_ball_self hr
  let F := fun (s : ℝ) (w : V × Coord n) => rate h R M (L.symm w.1) s (c.param w.2)
  have hf : SmoothFamily ℝ (W ×ˢ c.dom) F := by
    intro s hs w hw
    refine ⟨id,fun p => F p.1 p.2,continuousAt_id,?_,EventuallyEq.rfl⟩
    exact rate_joint h R M c (p := (s,w)) (x := fun p : ℝ × V × Coord n => L.symm p.2.1)
      (s := Prod.fst) (y := fun p => p.2.2)
      (L.symm.contDiff.contDiffAt.comp _ (contDiffAt_fst.comp _ contDiffAt_snd))
      contDiffAt_fst (contDiffAt_snd.comp _ contDiffAt_snd) hw.2
      (hb _ (radial_mem hw.1 hs))
  let : ProperSpace (V × Coord n) := FiniteDimensional.proper ℝ _
  have hm : ContDiffAt ℝ ∞ (timeMean F) (L 0,z) :=
    (mean_smooth (ho.prod c.openDom) hf).contDiffAt
      ((ho.prod c.openDom).mem_nhds ⟨h0,hz⟩)
  have hk : ContDiffAt ℝ ∞ (fun p : E × Coord n => (L p.1,p.2)) (0,z) :=
    (L.contDiff.contDiffAt.comp _ contDiffAt_fst).prodMk contDiffAt_snd
  apply (hm.comp (0,z) hk).congr_of_eventuallyEq
  refine Eventually.of_forall fun w => ?_
  simp only [Function.comp_apply,timeMean,F,L.symm_apply_apply,primitive]

private lemma primitive_identity (hw : Kahler Ω) (R : P.RealForm (A.stabilizer Ω))
    (M : MomentMap A Ω) {r : ℝ}
    (hb : ∀ x ∈ Metric.ball (0:E) r, Good P x) (v : E) (hv : v ∈ Metric.ball (0:E) r) :
    SmoothPotential (n := n) (primitive hw R M v) ∧
    ∀ (c : Patch n Y) z, z ∈ c.dom → ∀ a b,
      A.orbit Ω (P.e.symm v) c z a b = Ω c z a b + ddc (primitive hw R M v) c z a b := by
  let a := fun s : ℝ => P.e.symm (s • v)
  let X := radialSpeed P v
  have ha (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) := radial_arc P
    (hb _ (radial_mem hv hs)).1 (hb _ (radial_mem hv hs)).2
  have h0 : a 0 = 1 := by simp [a,P.symm_zero]
  let u := rate hw R M v
  let U := primitive hw R M v
  have hf (c : Patch n Y) : SmoothFamily ℝ c.dom (fun s => u s ∘ c.param) := by
    intro s hs y hy
    refine ⟨id,fun p => u p.1 (c.param p.2),continuousAt_id,?_,EventuallyEq.rfl⟩
    exact rate_joint hw R M c (p := (s,y)) (x := fun _ => v) (s := Prod.fst)
      (y := Prod.snd) contDiffAt_const contDiffAt_fst contDiffAt_snd hy
        (hb _ (radial_mem hv hs))
  constructor
  · apply (smoothPotential_iff_chartwise _).mpr
    intro c
    let : ProperSpace (Coord n) := FiniteDimensional.proper ℝ (Coord n)
    exact mean_smooth c.openDom (hf c)
  intro c z hz u₁ u₂
  have hv1 : a 1 = P.e.symm v := by simp [a]
  rw [← hv1]
  have hrate (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (fun t => A.orbit Ω (a t) c z u₁ u₂) (ddc (u s) c z u₁ u₂) s := by
    have hshift : HasDerivAt (fun t => A.orbit Ω (a (s+t)) c z u₁ u₂)
        (ddc (u s) c z u₁ u₂) 0 := by
      have h := M.orbit_velocity R hw (ha s hs).2.2
        (move (A.back (a s)) c) z hz u₁ u₂
      refine h.congr_of_eventuallyEq ?_
      refine Eventually.of_forall ?_
      intro t
      have he : A.orbit Ω (a (s+t)) =
          pull (A.back (a s)) (A.orbit Ω ((a s)⁻¹ * a (s+t))) := by
        rw [← A.orbit_mul,mul_inv_cancel_left]
      exact congrArg (fun ρ : Forms n Y => ρ c z u₁ u₂) he
    have h₂ : HasDerivAt (fun t => A.orbit Ω (a (s+t)) c z u₁ u₂)
        (ddc (u s) c z u₁ u₂) (-s+s) := by
      rw [neg_add_cancel]
      exact hshift
    have h₃ : HasDerivAt (fun t : ℝ => -s+t) 1 s := (hasDerivAt_id' s).const_add (-s)
    have he (t : ℝ) : s + (-s+t) = t := by abel
    simpa only [Function.comp_def,he,one_smul] using HasDerivAt.scomp s h₂ h₃
  obtain ⟨hc,hd⟩ := average_ddc u c (hf c) z hz u₁ u₂
  have hi : IntervalIntegrable (fun t => ddc (u t) c z u₁ u₂) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le zero_le_one]
    exact hc
  have hder : ∀ s ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun t => A.orbit Ω (a t) c z u₁ u₂) (ddc (u s) c z u₁ u₂) s := by
    rw [uIcc_of_le zero_le_one]
    exact hrate
  have hft := intervalIntegral.integral_eq_sub_of_hasDerivAt hder hi
  change (∫ t in (0 : ℝ)..1, ddc (u t) c z u₁ u₂) =
    A.orbit Ω (a 1) c z u₁ u₂ - A.orbit Ω (a 0) c z u₁ u₂ at hft
  rw [intervalIntegral.integral_of_le zero_le_one,h0,A.orbit_one] at hft
  have hdiff : ddc U c z u₁ u₂ = A.orbit Ω (a 1) c z u₁ u₂ - Ω c z u₁ u₂ := hd.trans hft
  rw [hdiff]
  abel

omit [ConnectedSpace Y] in
private lemma anchor_identity {u : Y → ℝ} (hu : SmoothPotential (n := n) u) (b : Y)
    (c : Patch n Y) (z : Coord n) (hz : z ∈ c.dom) (v w : Coord n) :
    ddc u c z v w = 2 * ddc (fun y => (u y - u b) / 2) c z v w := by
  let k := fun _ : Y => u b
  let r := fun y => (u y - u b) / 2
  have hk : SmoothPotential (n := n) k := ⟨continuous_const, fun _ => contDiffOn_const⟩
  have hr : SmoothPotential (n := n) r :=
    ⟨(hu.1.sub continuous_const).div_const _,fun d =>
      ((hu.2 d).sub contDiffOn_const).div_const _⟩
  have he : (2:ℝ) • r = u-k := by
    funext y
    change 2 * ((u y - u b) / 2) = u y - u b
    ring
  have hz' : ddc k c z v w = 0 := by
    have h0 : fderiv ℝ (k ∘ c.param) = 0 := by
      funext x
      exact (hasFDerivAt_const (𝕜 := ℝ) (u b) x).fderiv
    simp [ddc,h0]
  have ht := twice_ddc hr c z hz v w
  rw [he] at ht
  have hd := realDDC_sub hu hk c z hz v w
  rw [hz'] at hd
  change ddc u c z v w = 2 * ddc r c z v w
  linarith

private lemma anchored_change (hw : Kahler Ω) (R : P.RealForm (A.stabilizer Ω))
    (M : MomentMap A Ω) {r : ℝ} (hb : ∀ x ∈ Metric.ball (0:E) r, Good P x)
    (v : E) (hv : v ∈ Metric.ball (0:E) r) (a : G)
    {u w : Y → ℝ} (hu : SmoothPotential (n := n) u) (hw' : SmoothPotential (n := n) w)
    (eu : ∀ (c : Patch n Y) z, z ∈ c.dom → ∀ i j,
      A.orbit Ω (a * P.e.symm v) c z i j = Ω c z i j + ddc u c z i j)
    (ew : ∀ (c : Patch n Y) z, z ∈ c.dom → ∀ i j,
      A.orbit Ω a c z i j = Ω c z i j + ddc w c z i j) (b y : Y) :
    u y - u b = w y - w b + (primitive hw R M v ((A.back a).e y) -
      primitive hw R M v ((A.back a).e b)) := by
  obtain ⟨hk,he⟩ := primitive_identity hw R M hb v hv
  let k := primitive hw R M v ∘ (A.back a).e
  have hk' : SmoothPotential (n := n) k := by
    apply (smoothPotential_iff_chartwise _).mpr
    exact fun c => hk.2 (move (A.back a) c)
  have hd : ∀ (c : Patch n Y) z, z ∈ c.dom → ∀ i j,
      2 * ddc ((u-w)-k) c z i j = 0 := by
    intro c z hz i j
    rw [realDDC_sub (smoothSub hu hw') hk' c z hz, realDDC_sub hu hw' c z hz]
    have h0 := eu c z hz i j
    rw [A.orbit_mul] at h0
    have e : pull (A.back a) (A.orbit Ω (P.e.symm v)) c z i j =
        A.orbit Ω a c z i j + ddc k c z i j :=
      he (move (A.back a) c) z hz i j
    rw [e,ew c z hz i j] at h0
    linarith
  have hker := (ClassGeometry.kernelFromKahler Ω hw _ (smoothSub (smoothSub hu hw') hk')).1.mp hd
  have hm : y ∈ connectedComponent b :=
    isPreconnected_univ.subset_connectedComponent (mem_univ b) (mem_univ y)
  have eq : u y - w y - k y = u b - w b - k b := hker b y hm
  change u y - u b = w y - w b + (k y - k b)
  linarith

/-- Normalize at a single point b of the fiber. The chosen representatives
are arbitrary. The formula for their differences is forced by the kernel
of i∂∂̄, so it applies to any local group lift at the parameter of interest. -/
private lemma anchored_plot (hw : Kahler Ω) (R : P.RealForm (A.stabilizer Ω))
    (M : MomentMap A Ω) {u : G ⧸ A.stabilizer Ω → Y → ℝ}
    (hu : ∀ q, SmoothPotential (n := n) (u q))
    (eu : ∀ q, ∀ (c : Patch n Y) z, z ∈ c.dom → ∀ i j,
      formOrbit A Ω q c z i j = Ω c z i j + ddc (u q) c z i j)
    (b : Y) {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    {p : D → G ⧸ A.stabilizer Ω} {x : D} (hp : P.PlotAt p x)
    (c : Patch n Y) (z : Coord n) (hz : z ∈ c.dom) :
    ContDiffAt ℝ ∞ (fun t : D × Coord n =>
      (u (p t.1) (c.param t.2) - u (p t.1) b) / 2) (x,z) := by
  obtain ⟨s,hs,he⟩ := hp
  let a := s x
  let α := fun y => a⁻¹ * s y
  let X := fun y => P.e (α y)
  have ha : α x = 1 := inv_mul_cancel _
  have hx : X x = 0 := by rw [show X x = P.e (α x) from rfl,ha,P.centre]
  have hα : ContinuousAt α x := continuousAt_const.mul hs.1
  have hX : ContDiffAt ℝ ∞ X x := hs.2
  have h0 : α x ∈ P.e.source := by rw [ha]; exact P.one_mem
  obtain ⟨r,hr,hb⟩ := radial_ball P
  have hnear : ∀ᶠ y in 𝓝 x, X y ∈ Metric.ball (0:E) r ∧
      p y = project (A.stabilizer Ω) (a * P.e.symm (X y)) := by
    have hX0 : X x ∈ Metric.ball (0:E) r := by rw [hx]; exact Metric.mem_ball_self hr
    filter_upwards [he,hα (P.e.open_source.mem_nhds h0),
      hX.continuousAt (Metric.isOpen_ball.mem_nhds hX0)] with y hy hy' hy''
    refine ⟨hy'',?_⟩
    rw [hy,show P.e.symm (X y) = α y from P.e.left_inv hy',show a * α y = s y from
      mul_inv_cancel_left _ _]
  have hbase := eu (p x)
  rw [show p x = project (A.stabilizer Ω) a from he.self_of_nhds,formOrbit_project] at hbase
  let w := u (project (A.stabilizer Ω) a)
  let V := fun t y => primitive hw R M (X t) ((A.back a).e y)
  have hrel : ∀ᶠ t in 𝓝 x, ∀ y : Y, u (p t) y - u (p t) b =
      w y - w b + (V t y - V t b) := by
    filter_upwards [hnear] with t ht
    intro y
    have h1 := eu (p t)
    have hu' := hu (p t)
    rw [ht.2,formOrbit_project] at h1
    rw [ht.2] at hu' ⊢
    exact anchored_change hw R M hb _ ht.1 a hu' (hu _) h1 hbase b y
  have hj (c' : Patch n Y) (z' : Coord n) (hz' : z' ∈ c'.dom) :
      ContDiffAt ℝ ∞ (fun t : D × Coord n => V t.1 (c'.param t.2)) (x,z') := by
    have hc : ContDiffAt ℝ ∞ (fun v : E × Coord n =>
        primitive hw R M v.1 ((move (A.back a) c').param v.2)) (X x,z') := by
      rw [hx]
      exact primitive_joint hw R M hr hb (move (A.back a) c') z' hz'
    exact hc.comp (f := fun p : D × Coord n => (X p.1,p.2)) (x,z') ((hX.comp (f := Prod.fst) (x,z') contDiffAt_fst).prodMk contDiffAt_snd)
  obtain ⟨d,t,ht,htb⟩ := patchCover (n := n) b
  have hc : ContDiffAt ℝ ∞ (fun v : D × Coord n => V v.1 b) (x,z) := by
    rw [← htb]
    exact (hj d t ht).comp (f := fun v : D × Coord n => (v.1,t)) (x,z) (contDiffAt_fst.prodMk contDiffAt_const)
  have hwc : ContDiffAt ℝ ∞ (fun v : D × Coord n => w (c.param v.2)) (x,z) :=
    (((hu (project (A.stabilizer Ω) a)).2 c).contDiffAt (c.openDom.mem_nhds hz)).comp (f := Prod.snd) (x,z) contDiffAt_snd
  have hk : ContDiffAt ℝ ∞ (fun t : D × Coord n => (w (c.param t.2) - w b +
      (V t.1 (c.param t.2) - V t.1 b)) / 2) (x,z) :=
    ((hwc.sub contDiffAt_const).add ((hj c z hz).sub hc)).div_const _
  apply hk.congr_of_eventuallyEq
  have hf : Tendsto Prod.fst (𝓝 (x,z)) (𝓝 x) := continuousAt_fst
  filter_upwards [hf.eventually hrel] with t ht'
  rw [ht']

/-- Smooth, base-point-normalized representatives of the orbit potentials
in the half-potential convention. The statement ranges over every quotient
plot. There is no hypothesis selecting a smooth family of representatives. -/
theorem smoothOrbitPotentials (hw : Kahler Ω) (R : P.RealForm (A.stabilizer Ω))
    (M : MomentMap A Ω) :
    ∃ φ : G ⧸ A.stabilizer Ω → Y → ℝ,
      (∀ q, Kahler (formOrbit A Ω q) ∧ ∀ (c : Patch n Y) z, z ∈ c.dom → ∀ i j,
        formOrbit A Ω q c z i j = Ω c z i j + 2 * ddc (φ q) c z i j) ∧
      ∀ {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
        {p : D → G ⧸ A.stabilizer Ω} {x : D}, P.PlotAt p x →
        ∀ (c : Patch n Y) z, z ∈ c.dom →
          ContDiffAt ℝ ∞ (fun t : D × Coord n => φ (p t.1) (c.param t.2)) (x,z) := by
  have h (q : G ⧸ A.stabilizer Ω) : PotentialClass Ω (formOrbit A Ω q) :=
    orbit_has_potential A hw R M (rep q)
  choose u hu eu using fun q => (h q).2.2
  obtain ⟨b⟩ : Nonempty Y := inferInstance
  refine ⟨fun q y => (u q y - u q b) / 2,?_,?_⟩
  · intro q
    refine ⟨(h q).2.1,?_⟩
    intro c z hz i j
    rw [eu q c z hz,anchor_identity (hu q) b c z hz]
  · intro D _ _ p x hp c z hz
    exact anchored_plot hw R M hu eu b hp c z hz

end SmoothOrbit
end ComplexFiberBundle.Geometry.Mabuchi.GeodesicTrace
end
