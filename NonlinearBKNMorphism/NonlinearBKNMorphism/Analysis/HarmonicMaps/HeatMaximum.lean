import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatFiniteBochner
import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatInteriorMeanValue
import NonlinearBKNMorphism.Analysis.HarmonicMaps.LiftedSourceMetric

noncomputable section
open Filter Set
open scoped Topology ContDiff Manifold
open NonlinearHodge.PaperGeometry
namespace ComplexFiberBundle.Analysis.HarmonicMaps.LiftedSource
open HeatFlow HeatFlow.Parabolic
set_option maxHeartbeats 2400000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E × ℝ → ℝ} {z : E × ℝ}

/-- At a spatial maximum, the Christoffel terms vanish and the
second derivatives in all the trace directions are nonpositive. -/
lemma scalar_at_space_max {κ : Type*} [Fintype κ] (e : κ → E)
    (Γ : E → E →L[ℝ] E →L[ℝ] E)
    (h : ContDiffAt ℝ 2 f z)
    (hm : IsLocalMax (fun x : E => f (x,z.2)) z.1) :
    fderiv ℝ f z (0,1) ≤ scalarHeatOperator Γ f z e := by
  rcases z with ⟨x,t₀⟩
  have he (v : E) : fderiv ℝ f (x,t₀) (v,0) = 0 ∧
      fderiv ℝ (fderiv ℝ f) (x,t₀) (v,0) (v,0) ≤ 0 := by
    apply fderiv_line h (v,0) 0 (fun t => f ((x,t₀)+t • (v,0)) - t*0) rfl
    have hlim : Tendsto (fun t : ℝ => x + t • v) (𝓝 0) (𝓝 x) := by
      have hcont : Continuous (fun t : ℝ => x + t • v) := by fun_prop
      simpa using hcont.tendsto 0
    filter_upwards [hlim.eventually hm] with t ht
    simpa [Prod.smul_mk,Prod.mk_add_mk] using ht
  unfold scalarHeatOperator
  apply (le_sub_self_iff _).mpr
  apply Finset.sum_nonpos
  intro i _
  rw [productChristoffel_apply, (he _).1, sub_zero]
  have hD := (h.fderiv_right (m := 1) le_rfl).differentiableAt (by simp)
  have hW := hD.hasFDerivAt.clm_apply (hasFDerivAt_const (e i,(0 : ℝ)) (x,t₀))
  rw [hW.fderiv]
  simpa using (he (e i)).2


/-- The last time is treated by maximizing strictly before a later endpoint. -/
lemma exponential_barrier_on {S : Type*} [TopologicalSpace S] [CompactSpace S]
    {C M T : ℝ} {b : S × ℝ → ℝ}
    (hb : ContinuousOn b (univ ×ˢ Ioo 0 T))
    (H : ∀ x t, t ∈ Ioo 0 T → IsLocalMax (fun y => b (y,t)) x →
      ∃ v : ℝ, HasDerivAt (fun r => b (x,r)) v t ∧ v ≤ C * b (x,t))
    {a : ℝ} (ha : 0 < a) (hM : ∀ x, b (x,a) ≤ M) (y : S) (t : ℝ) (ht : a ≤ t) (htT : t < T) :
    b (y,t) ≤ M * Real.exp (C * (t-a)) := by
  by_contra! hv
  obtain ⟨R,hR,hRT⟩ := exists_between htT
  let u (z : S × ℝ) := b z * Real.exp (-C * (z.2-a))
  let w (z : S × ℝ) := (u z - M) * (R-z.2)
  have hc : ContinuousOn w (univ ×ˢ Icc a R) := by
    have h₁ : ContinuousOn b (univ ×ˢ Icc a R) :=
      hb.mono fun _ h => ⟨h.1,ha.trans_le h.2.1,h.2.2.trans_lt hRT⟩
    unfold w u
    fun_prop
  have hp : 0 < w (y,t) := by
    have hu : M < u (y,t) := by
      simp only [u,neg_mul,Real.exp_neg,← div_eq_mul_inv]
      exact (lt_div_iff₀ (Real.exp_pos _)).mpr hv
    exact mul_pos (sub_pos.mpr hu) (sub_pos.mpr hR)
  have hy : (y,t) ∈ (univ ×ˢ Icc a R) := ⟨mem_univ _,ht,hR.le⟩
  obtain ⟨⟨x,r⟩,hx,hmax⟩ := (isCompact_univ.prod isCompact_Icc).exists_isMaxOn ⟨_,hy⟩ hc
  have hp' : 0 < w (x,r) := hp.trans_le (hmax hy)
  change 0 < (u (x,r) - M) * (R-r) at hp'
  have hrT : 0 < R-r := lt_of_le_of_ne (sub_nonneg.mpr hx.2.2) (by
    intro he
    rw [← he,mul_zero] at hp'
    exact lt_irrefl _ hp')
  have hu : 0 < u (x,r) - M := pos_of_mul_pos_left hp' hrT.le
  have har : a < r := lt_of_le_of_ne hx.2.1 (by
    rintro rfl
    simp [u,sub_pos] at hu
    linarith [hM x])
  have hspace : IsLocalMax (fun y => b (y,r)) x := by
    filter_upwards with z
    have e := hmax (show (z,r) ∈ univ ×ˢ Icc a R from ⟨mem_univ _,hx.2⟩)
    change (b (z,r) * Real.exp (-C*(r-a))-M)*(R-r) ≤
      (b (x,r) * Real.exp (-C*(r-a))-M)*(R-r) at e
    exact (mul_le_mul_iff_left₀ (Real.exp_pos _)).mp
      (sub_le_sub_iff_right M |>.mp ((mul_le_mul_iff_left₀ hrT).mp e))
  have htime : IsLocalMax (fun s => w (x,s)) r := by
    filter_upwards [Icc_mem_nhds har (sub_pos.mp hrT)] with s hs
    exact hmax (show (x,s) ∈ univ ×ˢ Icc a R from ⟨mem_univ _,hs⟩)
  obtain ⟨v,hd,hv⟩ := H x r ⟨ha.trans har,hx.2.2.trans_lt hRT⟩ hspace
  have he := (((hasDerivAt_id' r).sub_const a).const_mul (-C)).exp
  have hw := htime.hasDerivAt_eq_zero (((hd.mul he).sub_const M).mul
    ((hasDerivAt_id' r).const_sub R))
  have hnon := mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hv) (Real.exp_pos (-C*(r-a))).le) hrT.le
  change 0 < b (x,r) * Real.exp (-C*(r-a)) - M at hu
  simp only [Pi.mul_apply, mul_one] at hw
  linarith

variable {S : ComplexManifold} [NormedSpace ℝ S.model]
    [IsScalarTower ℝ ℂ S.model] [CompactSpace S.carrier]
    {C M : ℝ} {b : S.carrier × ℝ → ℝ}

theorem scalarHeatEstimate {T : ℝ}
    (h : ∀ y r, r ∈ Ioo 0 T → ScalarHeatPoint S C b y r) {a t : ℝ}
    (ha : 0 < a) (hM : ∀ x, b (x,a) ≤ M)
    (y : S.carrier) (ht : a ≤ t) (htT : t < T) :
    b (y,t) ≤ M * Real.exp (C*(t-a)) := by
  refine exponential_barrier_on (T := T) ?_ ?_ ha hM y t ht htT
  · rintro ⟨x,r⟩ hr
    obtain ⟨w,Γ,e,hx,hd,_⟩ := h x r hr.2
    let c := chartAt S.model w
    have hcont : ContinuousAt (fun p : S.carrier × ℝ => (c p.1,p.2)) (x,r) :=
      ((c.continuousAt hx).comp continuousAt_fst).prodMk continuousAt_snd
    have h₁ : ContinuousAt (fun p : S.carrier × ℝ => b (c.symm (c p.1),p.2)) (x,r) :=
      hd.continuousAt.comp (g := fun z : S.model × ℝ => b (c.symm z.1,z.2)) (f := fun p : S.carrier × ℝ => (c p.1,p.2)) hcont
    refine (h₁.congr ?_).continuousWithinAt
    filter_upwards [continuousAt_fst.preimage_mem_nhds (c.open_source.mem_nhds hx)] with z hz
    rw [c.left_inv hz]
  · intro x r hr hm
    obtain ⟨w,Γ,e,hx,hd,he⟩ := h x r hr
    let c := chartAt S.model w
    let B := fun p : S.model × ℝ => b (c.symm p.1,p.2)
    let z := (c x,r)
    have hm' : IsLocalMax (fun v => B (v,r)) (c x) := by
      have hc : Tendsto c.symm (𝓝 (c x)) (𝓝 x) := by
        simpa [c.left_inv hx] using (c.continuousAt_symm (c.map_source hx)).tendsto
      filter_upwards [hc.eventually hm] with v hv
      simpa [B,c.left_inv hx] using hv
    refine ⟨_,?_,(scalar_at_space_max (z := z) (f := B) e Γ hd hm').trans he⟩
    have hl : HasDerivAt (fun x' : ℝ => (c x,x')) ((0:S.model),(1:ℝ)) r :=
      (hasDerivAt_const r (c x)).prodMk (hasDerivAt_id' r)
    have h₁ : HasFDerivAt B (fderiv ℝ B z) z :=
      (hd.differentiableAt (by simp)).hasFDerivAt
    have h₂ := h₁.comp_hasDerivAt r hl
    simpa only [Function.comp_def, B, c.left_inv hx] using h₂

section Application
universe u
open NonlinearHodge.PaperGeometry.Suspension CompactRealFormMetricDescent
variable {X : ComplexManifold.{u}} {D : Type u} [TopologicalSpace D] {π : D → X.carrier}
  [NormedSpace ℝ X.model] [IsScalarTower ℝ ℂ X.model] [CompactSpace X.carrier]
  {Y F : Type*} [TopologicalSpace Y] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [ChartedSpace F Y] [IsManifold 𝓘(ℝ,F) ∞ Y] [FiniteDimensional ℝ F]
local instance finiteMaximumModel : FiniteDimensional ℝ X.model := FiniteDimensional.trans ℝ ℂ X.model

/-- Control of both squared norms up to any time strictly below the lifespan.
The constant is independent of the particular solution and the time interval. -/
theorem heatFiniteMaximum (hπ : IsCoveringMap π) (surj : Function.Surjective π)
    {g : D → Bil X.model} {h : Y → Bil F} :
    letI : ChartedSpace X.model D := liftedChartedSpace (S := X) hπ.isLocalHomeomorph
    letI := realManifold (S := X) hπ
    IsSmoothRiemannianMetric X.model g → Hadamard.NPC h →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (T : ℝ) (u : D × ℝ → Y) (e q : X.carrier × ℝ → ℝ),
      MetricHeatFlowOn g h u (fun z => e (π z.1,z.2)) (fun z => q (π z.1,z.2)) (Ioo 0 T) →
      ∀ a t M N : ℝ, 0 < a → a ≤ t → t < T →
        (∀ y, e (y,a) ≤ M) → (∀ y, q (y,a) ≤ N) →
        ∀ y, e (y,t) ≤ M * Real.exp (C*(t-a)) ∧ q (y,t) ≤ N := by
  let : ChartedSpace X.model D := liftedChartedSpace (S := X) hπ.isLocalHomeomorph
  let : IsManifold 𝓘(ℝ,X.model) ∞ D := realManifold (S := X) hπ
  intro hg hn
  obtain ⟨C,hC,H⟩ := heatFiniteBochner (S := X) hπ surj hg hn
  refine ⟨C,hC,?_⟩
  intro T u e q Hu a t M N ha ht htT hM hN y
  have K := H T u e q Hu
  refine ⟨scalarHeatEstimate (S := X) (T := T) (b := e) (C := C)
    (fun x r h => (K x r h).1) ha hM y ht htT, ?_⟩
  simpa using scalarHeatEstimate (S := X) (T := T) (b := q) (C := 0)
    (fun x r h => (K x r h).2) ha hN y ht htT
end Application
end ComplexFiberBundle.Analysis.HarmonicMaps.LiftedSource
end
