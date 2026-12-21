import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatInteriorMeanValue

open Filter MeasureTheory Metric Set
open scoped Topology ContDiff
set_option maxHeartbeats 2700000
set_option maxSynthPendingDepth 6
noncomputable section
namespace ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parabolic
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {ι : Type*} [Fintype ι]

variable {F κ : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype κ]
variable [FiniteDimensional ℝ E]

/-- Source metric and Levi-Civita connection in one coordinate chart. -/
structure Source (E ι : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι] where
  U : Set E
  ho : IsOpen U
  g : E → Bil E
  Γ : E → E →L[ℝ] E →L[ℝ] E
  hg : ContDiffOn ℝ 2 g U
  hs : ∀ y ∈ U, ∀ V W, g y V W = g y W V
  hc : ∀ y ∈ U, MetricCompatibleAt g Γ y
  hd : ContDiffOn ℝ 1 Γ U
  ht : ∀ y ∈ U, ∀ V W, Γ y V W = Γ y W V
  basis : ∀ y ∈ U, ∃ e : ι → E, SpatialFrame g y e

/-- Local coordinates for a map solving the heat equation. Both charts
may be restricted, independently at every space-time point and for every
member of the sequence. The scalar densities are specified by their germs. -/
structure FlowGerm (S : Source E ι) (F κ : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
    [Fintype κ] (p : E × ℝ) (b q : E × ℝ → ℝ) where
  V : Set E
  J : Set ℝ
  hv : IsOpen V
  hj : IsOpen J
  sub : V ⊆ S.U
  mem : p ∈ V ×ˢ J
  u : E × ℝ → F
  h : F → Bil F
  Λ : F → F →L[ℝ] F →L[ℝ] F
  hu : ContDiffOn ℝ (2+1) u (V ×ˢ J)
  dΛ : DifferentiableAt ℝ Λ (u p)
  tΛ : ∀ z ∈ V ×ˢ J, ∀ v w, Λ (u z) v w = Λ (u z) w v
  hh : ∀ z ∈ V ×ˢ J, ContDiffAt ℝ 2 h (u z) ∧
    MetricCompatibleAt h Λ (u z) ∧ ∀ v w, h (u z) v w = h (u z) w v
  e : ι → E
  d : κ → F
  he : SpatialFrame S.g p.1 e
  hd : SpatialFrame h (u p) d
  npc : ∀ v w, h (u p) v (curvature Λ (u p) v w w) ≤ 0
  heat : ∀ z ∈ V ×ˢ J, ∃ c : ι → E, SpatialFrame S.g z.1 c ∧
      fderiv ℝ u z (0, 1) =
        ∑ i, covHess (productChristoffel S.Γ) Λ u z (c i, 0) (c i, 0)
  energy : b =ᶠ[𝓝 p] spatialEnergy S.g h u p.1 e
  velocity : q =ᶠ[𝓝 p] velocitySquare h u

variable {S : Source E ι} {p : E × ℝ} {b q : E × ℝ → ℝ}

omit [FiniteDimensional ℝ E] in
lemma scalarHeat_congr (Γ : E → E →L[ℝ] E →L[ℝ] E) (e : ι → E) (h : b =ᶠ[𝓝 p] q) :
    scalarHeatOperator Γ b p e = scalarHeatOperator Γ q p e := by
  have hd (v : E) : (fun z => fderiv ℝ b z (v,0)) =ᶠ[𝓝 p]
      (fun z => fderiv ℝ q z (v,0)) := by
    filter_upwards [eventually_eventually_nhds.mpr h] with z hz
    rw [Filter.EventuallyEq.fderiv_eq hz]
  unfold scalarHeatOperator
  rw [h.fderiv_eq]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [(hd (e i)).fderiv_eq]

lemma FlowGerm.regular (U : FlowGerm S F κ p b q) :
    ContDiffAt ℝ 2 b p ∧ ContDiffAt ℝ 2 q p ∧ 0 ≤ b p ∧ 0 ≤ q p := by
  have hp := S.ho.mem_nhds (U.sub U.mem.1)
  have hg : ContDiffAt ℝ 2 (fun z : E × ℝ => S.g z.1) p :=
    (S.hg.contDiffAt hp).comp p contDiffAt_fst
  have hi := U.he.metricInvertible (S.hs _ (U.sub U.mem.1))
  have hc : ContDiffAt ℝ 2 (fun z : E × ℝ => (S.g z.1).inverse) p :=
    by
      have hh : ContDiffAt ℝ 2 (fun T : Bil E => T.inverse) (S.g p.1) :=
        hi.contDiffAt_map_inverse
      exact hh.comp p hg
  have hc' (i j : ι) : ContDiffAt ℝ 2 (fun z : E × ℝ =>
      inverseMetricCoeff S.g p.1 (U.e i) (U.e j) z.1) p :=
    ((S.g p.1).contDiff.contDiffAt.comp p (hc.clm_apply (𝕜 := ℝ) contDiffAt_const)).clm_apply
      (𝕜 := ℝ) contDiffAt_const
  have hu := U.hu.contDiffAt ((U.hv.prod U.hj).mem_nhds U.mem)
  have hh : ContDiffAt ℝ 2 (fun z => U.h (U.u z)) p :=
    (U.hh p U.mem).1.comp p (hu.of_le (by simp))
  have hv (v : E × ℝ) : ContDiffAt ℝ 2 (fun z => fderiv ℝ U.u z v) p :=
    (hu.fderiv_right le_rfl).clm_apply (𝕜 := ℝ) contDiffAt_const
  have hw (v w : E × ℝ) : ContDiffAt ℝ 2
      (fun z => U.h (U.u z) (fderiv ℝ U.u z v) (fderiv ℝ U.u z w)) p :=
    (hh.clm_apply (𝕜 := ℝ) (hv v)).clm_apply (𝕜 := ℝ) (hv w)
  have hn (v : F) : 0 ≤ U.h (U.u p) v v := by
    have h := congrArg (U.h (U.u p) v) (U.hd.expand v)
    simp only [map_sum,map_smul,smul_eq_mul] at h
    rw [← h]
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  refine ⟨?_,(hw (0,1) (0,1)).congr_of_eventuallyEq U.velocity,?_,?_⟩
  · apply ContDiffAt.congr_of_eventuallyEq _ U.energy
    exact ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ =>
      (hc' i j).smul (hw (U.e i,0) (U.e j,0))
  · rw [U.energy.eq_of_nhds,spatialEnergy,spatialTrace_eq_frame S.g p.1 U.e _
      p U.e (S.hs _ (U.sub U.mem.1)) U.he U.he hi]
    exact Finset.sum_nonneg fun i _ => hn _
  · rw [U.velocity.eq_of_nhds]
    exact hn _

lemma FlowGerm.estimates (U : FlowGerm S F κ p b q) {C : ℝ}
    (hC : ∀ v, -C * S.g p.1 v v ≤ S.g p.1 (ricciSharp S.Γ p.1 U.e v) v) :
    scalarHeatOperator S.Γ b p U.e ≤ 2 * C * b p ∧ scalarHeatOperator S.Γ q p U.e ≤ 0 := by
  rw [scalarHeat_congr S.Γ U.e U.energy,scalarHeat_congr S.Γ U.e U.velocity,U.energy.eq_of_nhds]
  exact heatDensityInequalities S.g S.Γ U.Λ U.h U.u U.V U.J U.hv U.hj
    p.1 U.e U.he (S.hs _ (U.sub U.mem.1)) p U.mem U.hu (S.hg.mono U.sub)
    (fun y hy => S.hs y (U.sub hy)) (fun y hy => S.hc y (U.sub hy))
    ((S.hd.differentiableOn one_ne_zero).mono U.sub) (fun y hy => S.ht y (U.sub hy))
    U.dΛ U.tΛ (fun z hz => ⟨(U.hh z hz).1.differentiableAt (by simp),(U.hh z hz).2⟩)
    U.heat U.e U.he U.d U.hd U.npc C hC
end ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parabolic
end
open Filter MeasureTheory Metric Set
open scoped Topology ContDiff
set_option maxHeartbeats 2700000
set_option maxSynthPendingDepth 6
noncomputable section
namespace ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parabolic
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {ι : Type*} [Fintype ι]

variable [FiniteDimensional ℝ E]


/-- Interior bound in a single source chart. The multiplicative constant
does not involve the maps, the target charts or the target frames. -/
theorem chartDensities [MeasurableSpace E] [BorelSpace E]
    (μ : Measure (E × ℝ)) [μ.IsAddHaarMeasure] (S : Source E ι)
    (F κ : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype κ]
    {K : Set (E × ℝ)} (hK : IsCompact K) (hne : K.Nonempty)
    (hU : K ⊆ S.U ×ˢ Ioo (-1:ℝ) 1)
    {χ : E × ℝ → ℝ} (hχ : ContDiff ℝ 2 χ) (hs : tsupport χ ⊆ K)
    (ρ : E × ℝ → ℝ) (hr : ContinuousOn ρ K) (hρ : ∀ z ∈ K, 0 < ρ z) :
    ∃ B : ℝ, 0 < B ∧ ∀ b q : E × ℝ → ℝ,
      (∀ p ∈ K, Nonempty (FlowGerm S F κ p b q)) →
      ∀ x : E, (x,0) ∈ K → χ (x,0) = 1 →
        b (x,0) ≤ B * ∫ p in K, ρ p * b p ∂μ ∧
        q (x,0) ≤ B * ∫ p in K, ρ p * q p ∂μ := by
  have hG (x : E) (hx : x ∈ S.U) := S.hg.contDiffAt (S.ho.mem_nhds hx)
  have hΓ (x : E) (hx : x ∈ S.U) := S.hd.contDiffAt (S.ho.mem_nhds hx)
  have hπ (x : E) (hx : x ∈ Prod.fst '' K) : x ∈ S.U := by
    obtain ⟨p,hp,rfl⟩ := hx
    exact (hU hp).1
  obtain ⟨C,hC,hRic⟩ := compactRicciLowerBound S.g S.Γ _ (hK.image continuous_fst)
    (fun x hx => (hG _ (hπ _ hx)).continuousAt) (fun x hx => hΓ _ (hπ _ hx))
    (fun x hx => S.basis x (hπ x hx))
  obtain ⟨L,hL,hest⟩ := compactMeanValue μ S.g S.Γ hK hne
    (fun p hp => (hG _ (hU hp).1).continuousAt) (fun p hp => S.hs _ (hU hp).1)
    (fun p hp => (hΓ _ (hU hp).1).continuousAt)
    (fun p hp => S.basis _ (hU hp).1) hχ hs
  obtain ⟨a,ha,hmin⟩ := hK.exists_isMinOn hne hr
  let c := 2 * C
  have hc : 0 ≤ c := mul_nonneg zero_le_two hC
  let R := Real.exp c / ρ a
  have hR : 0 < R := div_pos (Real.exp_pos _) (hρ _ ha)
  refine ⟨L * R,mul_pos hL hR,?_⟩
  intro b q hflow x hx h1
  let U := fun p hp => Classical.choice (hflow p hp)
  have he (v : E × ℝ → ℝ)
      (hd : ∀ p ∈ K, ContDiffAt ℝ 2 v p) (hn : ∀ p ∈ K, 0 ≤ v p)
      (hb : ∀ p (hp : p ∈ K), scalarHeatOperator S.Γ v p (U p hp).e ≤ c * v p) :
      v (x,0) ≤ L * R * ∫ p in K, ρ p * v p ∂μ := by
    let w := dampedDensity c v
    have hdw (p : E × ℝ) (hp : p ∈ K) : ContDiffAt ℝ 2 w p :=
      (contDiffAt_const.mul contDiffAt_snd).exp.mul (hd p hp)
    have hw (p : E × ℝ) (hp : p ∈ K) :=
      dampedDensitySubsolution S.Γ c v p (U p hp).e hc
        (hU hp).2 (hd p hp) (hn p hp) (hb p hp)
    have h0 := hest w (fun p hp => ⟨(U p hp).e,(U p hp).he,(hw p hp).1⟩)
      hdw (fun p hp => (hw p hp).2.1) (x,0) hx h1
    have hv : ContinuousOn v K := fun p hp => (hd p hp).continuousAt.continuousWithinAt
    have hw' : ContinuousOn w K := fun p hp => (hdw p hp).continuousAt.continuousWithinAt
    have hbound : (∫ p in K, w p ∂μ) ≤ ∫ p in K, R * (ρ p * v p) ∂μ := by
      apply setIntegral_mono_on (hw'.integrableOn_compact hK)
        ((continuousOn_const.mul (hr.mul hv)).integrableOn_compact hK) hK.measurableSet
      intro p hp
      apply (hw p hp).2.2.trans
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        ((le_of_eq (div_mul_cancel₀ _ (hρ _ ha).ne').symm).trans
          (mul_le_mul_of_nonneg_left (show ρ a ≤ ρ p from hmin hp) hR.le)) (hn p hp)
    rw [integral_const_mul] at hbound
    rw [mul_assoc,← dampedDensity_zero c v x]
    exact h0.trans (mul_le_mul_of_nonneg_left hbound hL.le)
  have heq (p : E × ℝ) (hp : p ∈ K) := (U p hp).regular
  have hin (p : E × ℝ) (hp : p ∈ K) := (U p hp).estimates
    (hRic p.1 ⟨p,hp,rfl⟩ _ (U p hp).he)
  exact ⟨he b (fun p h => (heq p h).1) (fun p h => (heq p h).2.2.1)
      (fun p h => (hin p h).1),
    he q (fun p h => (heq p h).2.1) (fun p h => (heq p h).2.2.2)
      (fun p h => (hin p h).2.trans (mul_nonneg hc (heq p h).2.2.2))⟩
end ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parabolic
end
open Filter MeasureTheory Metric Set
open scoped Topology ContDiff
set_option maxHeartbeats 2700000
set_option maxSynthPendingDepth 6
noncomputable section
namespace ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parabolic
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {ι : Type*} [Fintype ι]

variable [FiniteDimensional ℝ E]


/-- The time-zero invariants computed directly from a spatial slice.
The tension is defined by the spatial covariant Hessian trace. -/
def sliceValues {F κ : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype κ]
    {S : Source E ι} {x : E} {b q : E × ℝ → ℝ} (U : FlowGerm S F κ (x,0) b q) :
    ℝ × ℝ :=
  let f := fun y => U.u (y,0)
  let v := ∑ i, covHess S.Γ U.Λ f x (U.e i) (U.e i)
  (Real.sqrt (∑ i, U.h (f x) (fderiv ℝ f x (U.e i)) (fderiv ℝ f x (U.e i))),
    Real.sqrt (U.h (f x) v v))

omit [FiniteDimensional ℝ E] in
lemma sliceValues_eq {F κ : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype κ]
    {S : Source E ι} {x : E} {b q : E × ℝ → ℝ} (U : FlowGerm S F κ (x,0) b q) :
    sliceValues U = (Real.sqrt (b (x,0)),Real.sqrt (q (x,0))) := by
  have hs := S.hs _ (U.sub U.mem.1)
  have h := zeroSliceIdentities S.g S.Γ U.Λ U.h U.u x U.e U.he hs x U.e U.he hs
    ((U.hu.contDiffAt ((U.hv.prod U.hj).mem_nhds U.mem)).of_le (by simp)) (U.heat _ U.mem)
  dsimp only [sliceValues]
  rw [h.1,h.2,U.energy.eq_of_nhds,U.velocity.eq_of_nhds]
  rfl

/-- Chart representation of the given local spacetime integral hypotheses
and the heat equation near one point of the source manifold.
The open neighborhood may be chosen separately at each point. -/
structure ChartFlow (X E ι F κ : Type*) [TopologicalSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [Fintype ι]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype κ]
    (x : X) (grad tens : ℕ → X → ℝ) where
  c : OpenPartialHomeomorph X E
  hx : x ∈ c.source
  S : Source E ι
  coord : S.U = c.target
  μ : Measure (E × ℝ)
  haar : μ.IsAddHaarMeasure
  ρ : E → ℝ
  pos : ∀ y ∈ S.U, 0 < ρ y
  vol : ContinuousOn ρ S.U
  V : Set E
  hV : IsOpen V
  center : c x ∈ V
  sub : V ⊆ S.U
  b : ℕ → E × ℝ → ℝ
  q : ℕ → E × ℝ → ℝ
  germ : ∀ j p, p ∈ V ×ˢ Ioo (-1:ℝ) 1 → FlowGerm S F κ p (b j) (q j)
  values : ∀ j y, ∀ hy : y ∈ V,
    (grad j (c.symm y),tens j (c.symm y)) =
      sliceValues (germ j (y,0) ⟨hy,by norm_num⟩)
  finite : ∀ j,
    IntegrableOn (fun p => ρ p.1 * b j p) (V ×ˢ Ioo (-1:ℝ) 1) μ ∧
    IntegrableOn (fun p => ρ p.1 * q j p) (V ×ˢ Ioo (-1:ℝ) 1) μ
  bounded : ∃ C : ℝ, ∀ j,
    (∫ p in V ×ˢ Ioo (-1:ℝ) 1, ρ p.1 * b j p ∂μ) ≤ C
  dissipates : Tendsto (fun j => ∫ p in V ×ˢ Ioo (-1:ℝ) 1, ρ p.1 * q j p ∂μ)
    atTop (𝓝 0)

variable [MeasurableSpace E] [BorelSpace E] {X : Type*} [TopologicalSpace X]
  {F κ : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype κ]
  {grad tens : ℕ → X → ℝ}

lemma ChartFlow.localEstimate {x : X} (W : ChartFlow X E ι F κ x grad tens) :
    ∃ O : Set X, IsOpen O ∧ x ∈ O ∧ ∃ M : ℝ, ∃ d : ℕ → ℝ,
      Tendsto d atTop (𝓝 0) ∧ ∀ j y, y ∈ O →
        grad j y ≤ M ∧ 0 ≤ tens j y ∧ tens j y ≤ d j := by
  let _ : W.μ.IsAddHaarMeasure := W.haar
  let P := W.V ×ˢ Ioo (-1:ℝ) 1
  let z := (W.c x,(0:ℝ))
  have ho : IsOpen P := W.hV.prod isOpen_Ioo
  obtain ⟨r,hr,hsub⟩ := nhds_basis_closedBall.mem_iff.mp
    (ho.mem_nhds (show z ∈ P from ⟨W.center,by norm_num⟩))
  let K := closedBall z r
  let χ : ContDiffBump z := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
  have hK : IsCompact K := isCompact_closedBall _ _
  have hU : K ⊆ W.S.U ×ˢ Ioo (-1:ℝ) 1 :=
    fun _ hp => ⟨W.sub (hsub hp).1,(hsub hp).2⟩
  have hρ : ContinuousOn (fun p : E × ℝ => W.ρ p.1) K :=
    W.vol.comp continuous_fst.continuousOn (fun _ hp => (hU hp).1)
  obtain ⟨B,hB,he⟩ := chartDensities W.μ W.S F κ hK ⟨z,mem_closedBall_self hr.le⟩ hU
    (χ := ⇑χ) χ.contDiff (by rw [χ.tsupport_eq])
    _ hρ (fun p hp => W.pos _ (hU hp).1)
  let O := W.c.source ∩ W.c ⁻¹' ball (W.c x) (r/2)
  have hO : IsOpen O := W.c.isOpen_inter_preimage isOpen_ball
  obtain ⟨C,hC⟩ := W.bounded
  let d := fun j => Real.sqrt (B * ∫ p in P, W.ρ p.1 * W.q j p ∂W.μ)
  have hd : Tendsto d atTop (𝓝 0) := by
    simpa only [d,P,mul_zero,Real.sqrt_zero,Function.comp_def] using
      (Real.continuous_sqrt.tendsto _).comp (W.dissipates.const_mul B)
  refine ⟨O,hO,⟨W.hx,mem_ball_self (half_pos hr)⟩,Real.sqrt (B*C),d,hd,?_⟩
  intro j y hy
  have hy' : (W.c y,(0:ℝ)) ∈ closedBall z χ.rIn := by
    have h : dist (W.c y) (W.c x) < r/2 := hy.2
    rw [mem_closedBall,Prod.dist_eq,dist_self,max_le_iff]
    exact ⟨h.le,(half_pos hr).le⟩
  have hk : (W.c y,(0:ℝ)) ∈ K := closedBall_subset_closedBall (half_lt_self hr).le hy'
  have hh := he (W.b j) (W.q j) (fun p hp => ⟨W.germ j p (hsub hp)⟩)
    (W.c y) hk (χ.one_of_mem_closedBall hy')
  have hv := W.values j (W.c y) (hsub hk).1
  rw [W.c.left_inv hy.1,sliceValues_eq] at hv
  have hn (p : E × ℝ) (hp : p ∈ P) := (W.germ j p hp).regular
  have hm (p : E × ℝ) (hp : p ∈ P) := (W.pos p.1 (W.sub hp.1)).le
  have hb : (∫ p in K, W.ρ p.1 * W.b j p ∂W.μ) ≤
      ∫ p in P, W.ρ p.1 * W.b j p ∂W.μ :=
    setIntegral_mono_set (W.finite j).1
      ((ae_restrict_mem ho.measurableSet).mono fun p hp =>
        mul_nonneg (hm p hp) (hn p hp).2.2.1) (Filter.Eventually.of_forall fun _ h => hsub h)
  have hq : (∫ p in K, W.ρ p.1 * W.q j p ∂W.μ) ≤
      ∫ p in P, W.ρ p.1 * W.q j p ∂W.μ :=
    setIntegral_mono_set (W.finite j).2
      ((ae_restrict_mem ho.measurableSet).mono fun p hp =>
        mul_nonneg (hm p hp) (hn p hp).2.2.2) (Filter.Eventually.of_forall fun _ h => hsub h)
  rw [(Prod.mk.inj hv).1,(Prod.mk.inj hv).2]
  exact ⟨Real.sqrt_le_sqrt (hh.1.trans (mul_le_mul_of_nonneg_left (hb.trans (hC j)) hB.le)),
    Real.sqrt_nonneg _,Real.sqrt_le_sqrt (hh.2.trans (mul_le_mul_of_nonneg_left hq hB.le))⟩

/-- Interior heat slice estimate, simultaneously in all charts.
Neither equivariance nor reductivity is needed after the target curvature
and the two local spacetime integral hypotheses have been specified. -/
theorem compactHeatSlices
    (E ι F κ : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Fintype ι]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype κ]
    (grad tens : ℕ → X → ℝ)
    (h : ∀ x : X, Nonempty (ChartFlow X E ι F κ x grad tens))
    (A : Set X) (hA : IsCompact A) (hn : A.Nonempty) :
    (∃ C : ℝ, ∀ j x, x ∈ A → grad j x ≤ C) ∧
    (∀ j, BddAbove (Set.range fun x : A => tens j x)) ∧
    BddAbove (Set.range fun j => ⨆ x : A, grad j x) ∧
      Tendsto (fun j => ⨆ x : A, tens j x) atTop (𝓝 0) := by
  classical
  let _ : Nonempty A := hn.to_subtype
  have hloc (x : X) : ∃ O : Set X, ∃ M : ℝ, ∃ d : ℕ → ℝ, IsOpen O ∧
      x ∈ O ∧ Tendsto d atTop (𝓝 0) ∧
        ∀ j y, y ∈ O → grad j y ≤ M ∧ 0 ≤ tens j y ∧ tens j y ≤ d j := by
    obtain ⟨O,ho,hx,M,d,hd,he⟩ := (Classical.choice (h x)).localEstimate
    exact ⟨O,M,d,ho,hx,hd,he⟩
  choose O M d hh using hloc
  obtain ⟨t,ht⟩ := hA.elim_finite_subcover O (fun x => (hh x).1)
    (fun x _ => mem_iUnion.mpr ⟨x,(hh x).2.1⟩)
  let C := ∑ i ∈ t, |M i|
  let D := fun j => ∑ i ∈ t, |d i j|
  have hb (j : ℕ) (x : A) : grad j x ≤ C ∧ 0 ≤ tens j x ∧ tens j x ≤ D j := by
    obtain ⟨i,hi⟩ := mem_iUnion.mp (ht x.property)
    obtain ⟨hit,hx⟩ := mem_iUnion.mp hi
    obtain ⟨h1,h2,h3⟩ := (hh i).2.2.2 j x hx
    exact ⟨h1.trans ((le_abs_self _).trans (Finset.single_le_sum
      (f := fun k => |M k|) (fun _ _ => abs_nonneg _) hit)), h2,
      h3.trans ((le_abs_self _).trans (Finset.single_le_sum
        (f := fun k => |d k j|) (fun _ _ => abs_nonneg _) hit))⟩
  have htb (j : ℕ) : BddAbove (Set.range fun x : A => tens j x) := by
    refine ⟨D j,?_⟩
    rintro _ ⟨x,rfl⟩
    exact (hb j x).2.2
  refine ⟨⟨C,fun j x hx => (hb j ⟨x,hx⟩).1⟩,htb,?_,?_⟩
  · refine ⟨C,?_⟩
    rintro _ ⟨j,rfl⟩
    exact ciSup_le fun x => (hb j x).1
  · have hd : Tendsto D atTop (𝓝 0) := by
      simpa only [D,abs_zero,Finset.sum_const_zero] using
        (tendsto_finsetSum t fun i _ => (hh i).2.2.1.abs)
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hd
    · intro j
      have hh : BddAbove (Set.range fun x : A => tens j x) := by
        refine ⟨D j,?_⟩
        rintro _ ⟨x,rfl⟩
        exact (hb j x).2.2
      let x := Classical.choice (show Nonempty A by infer_instance)
      exact (hb j x).2.1.trans (le_ciSup (htb j) x)
    · exact fun j => ciSup_le fun x => (hb j x).2.2
end ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parabolic
end
open Filter MeasureTheory Metric Set
open scoped Topology ContDiff
set_option maxHeartbeats 2700000
set_option maxSynthPendingDepth 6
noncomputable section
namespace ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parabolic
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {ι : Type*} [Fintype ι]




variable {F κ : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype κ]
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

structure TargetChart (Y F κ : Type*) [TopologicalSpace Y]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype κ] (y : Y) where
  d : OpenPartialHomeomorph Y F
  center : y ∈ d.source
  h : F → Bil F
  Λ : F → F →L[ℝ] F →L[ℝ] F
  metric : ∀ z ∈ d.target, ContDiffAt ℝ 2 h z ∧
    MetricCompatibleAt h Λ z ∧ ∀ v w, h z v w = h z w v
  hd : ∀ z ∈ d.target, DifferentiableAt ℝ Λ z
  torsion : ∀ z ∈ d.target, ∀ v w, Λ z v w = Λ z w v
  basis : ∀ z ∈ d.target, ∃ e : κ → F, SpatialFrame h z e
  nonpositive : ∀ {z : F}, z ∈ d.target → ∀ v w, h z v (curvature Λ z v w w) ≤ 0


variable [MeasurableSpace X] [MeasurableSpace E]
/-- A chart of the Riemannian source. Its volume element is specified on
all integrable functions, independently of the sequence and of the flow. -/
structure VolumeChart (X E ι : Type*) [TopologicalSpace X] [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [Fintype ι]
    (σ : Measure X) (x : X) where
  c : OpenPartialHomeomorph X E
  center : x ∈ c.source
  S : Source E ι
  coord : S.U = c.target
  μ : Measure (E × ℝ)
  haar : μ.IsAddHaarMeasure
  ρ : E → ℝ
  pos : ∀ y ∈ S.U, 0 < ρ y
  vol : ContinuousOn ρ S.U
  formula : ∀ W : Set X, IsOpen W → W ⊆ c.source → ∀ f : X × ℝ → ℝ,
    IntegrableOn f (W ×ˢ Ioo (-1:ℝ) 1) (σ.prod volume) →
      let V := c.target ∩ c.symm ⁻¹' W
      let g := fun p : E × ℝ => ρ p.1 * f (c.symm p.1,p.2)
      IntegrableOn g (V ×ˢ Ioo (-1:ℝ) 1) μ ∧
        (∫ p in V ×ˢ Ioo (-1:ℝ) 1, g p ∂μ) =
          ∫ p in W ×ˢ Ioo (-1:ℝ) 1, f p ∂(σ.prod volume)

variable {σ : Measure X} {x : X} (A : VolumeChart X E ι σ x)
    (T : ∀ y : Y, TargetChart Y F κ y)
    (u : X × ℝ → Y) (a b : X × ℝ → ℝ)
def pullback (p : E × ℝ) := (A.c.symm p.1,p.2)
def rep (p : E × ℝ) : E × ℝ → F := (T (u (pullback A p))).d ∘ u ∘ pullback A

/-- The heat equation and the two energy densities, in a target chart
centered at the image point. There is no curvature sign or a priori bound
in the definition of the flow itself. -/
structure InCoordinates (p : E × ℝ) where
  V : Set E
  I : Set ℝ
  hv : IsOpen V
  hi : IsOpen I
  hp : p ∈ V ×ˢ I
  sub : V ⊆ A.S.U
  im : ∀ z ∈ V ×ˢ I, u (pullback A z) ∈ (T (u (pullback A p))).d.source
  hu : ContDiffOn ℝ (2+1) (rep A T u p) (V ×ˢ I)
  e : ι → E
  he : SpatialFrame A.S.g p.1 e
  heat : ∀ z ∈ V ×ˢ I, ∃ c : ι → E, SpatialFrame A.S.g z.1 c ∧
      fderiv ℝ (rep A T u p) z (0,1) =
        ∑ i, covHess (productChristoffel A.S.Γ) (T (u (pullback A p))).Λ
          (rep A T u p) z (c i,0) (c i,0)
  energy : a ∘ pullback A =ᶠ[𝓝 p] spatialEnergy A.S.g
      (T (u (pullback A p))).h (rep A T u p) p.1 e
  velocity : b ∘ pullback A =ᶠ[𝓝 p] velocitySquare
      (T (u (pullback A p))).h (rep A T u p)

variable {A T u a b}
def InCoordinates.toGerm {p : E × ℝ} (H : InCoordinates A T u a b p) :
    FlowGerm A.S F κ p (a ∘ pullback A) (b ∘ pullback A) :=
  let D := T (u (pullback A p))
  let ht : ∀ z ∈ H.V ×ˢ H.I, rep A T u p z ∈ D.d.target :=
    fun z hz => D.d.map_source (H.im z hz)
  let hp := ht p H.hp
  let hd := D.basis _ hp
  { V := H.V
    J := H.I
    hv := H.hv
    hj := H.hi
    sub := H.sub
    mem := H.hp
    u := rep A T u p
    h := D.h
    Λ := D.Λ
    hu := H.hu
    dΛ := D.hd _ hp
    tΛ := fun z hz => D.torsion _ (ht z hz)
    hh := fun z hz => D.metric _ (ht z hz)
    e := H.e
    d := Classical.choose hd
    he := H.he
    hd := Classical.choose_spec hd
    npc := D.nonpositive hp
    heat := H.heat
    energy := H.energy
    velocity := H.velocity }

/-- A sequence of smooth solutions, with its spatial and temporal squared
norms. The same maps and scalar fields are used in all local charts. -/
structure HeatSequence (A : ∀ x : X, VolumeChart X E ι σ x)
    (T : ∀ y : Y, TargetChart Y F κ y)
    (u : ℕ → X × ℝ → Y) (a b : ℕ → X × ℝ → ℝ) where
  patch : ∀ x j p, p ∈ (A x).c.target ×ˢ Ioo (-1:ℝ) 1 →
    InCoordinates (A x) T (u j) (a j) (b j) p

variable {A₀ : ∀ x : X, VolumeChart X E ι σ x} {T₀ : ∀ y : Y, TargetChart Y F κ y}
  {w : ℕ → X × ℝ → Y} {e q : ℕ → X × ℝ → ℝ}

/-- The actual spatial gradient and tension norms of the slice, computed
in a chart at the point of evaluation. -/
def HeatSequence.norms (H : HeatSequence A₀ T₀ w e q) (j : ℕ) (x : X) : ℝ × ℝ :=
  sliceValues (H.patch x j ((A₀ x).c x,0)
    ⟨(A₀ x).c.map_source (A₀ x).center,by norm_num⟩).toGerm

lemma HeatSequence.norms_eq (H : HeatSequence A₀ T₀ w e q) (j : ℕ) (x : X) :
    H.norms j x = (Real.sqrt (e j (x,0)), Real.sqrt (q j (x,0))) := by
  unfold HeatSequence.norms
  rw [sliceValues_eq]
  simp only [Function.comp_apply,pullback,(A₀ x).c.left_inv (A₀ x).center]

def localIntegral (σ : Measure X) (W : Set X) (f : X × ℝ → ℝ) :=
  ∫ p in W ×ˢ Ioo (-1:ℝ) 1, f p ∂(σ.prod volume)

variable [T2Space X] [LocallyCompactSpace X] [BorelSpace E] [FiniteDimensional ℝ E]

/-- Local gradient bounds and vanishing tension at time zero.
The integral hypotheses concern the original spacetime measure. The proof
is local on the source, so it also works without an equivariance assumption. -/
theorem coordinateSliceEstimates (H : HeatSequence A₀ T₀ w e q)
    (hint : ∀ W : Set X, IsOpen W → IsCompact (closure W) → ∀ j,
      IntegrableOn (e j) (W ×ˢ Ioo (-1:ℝ) 1) (σ.prod volume) ∧
      IntegrableOn (q j) (W ×ˢ Ioo (-1:ℝ) 1) (σ.prod volume))
    (hbd : ∀ W : Set X, IsOpen W → IsCompact (closure W) →
      ∃ C : ℝ, ∀ j, localIntegral σ W (e j) ≤ C)
    (hdis : ∀ W : Set X, IsOpen W → IsCompact (closure W) →
      Tendsto (fun j => localIntegral σ W (q j)) atTop (𝓝 0))
    (K : Set X) (hne : K.Nonempty) (hK : IsCompact K) :
    (∃ C : ℝ, ∀ j x, x ∈ K → (H.norms j x).1 ≤ C) ∧
    (∀ j, BddAbove (Set.range fun x : K => (H.norms j x).2)) ∧
    BddAbove (Set.range fun j => ⨆ x : K, (H.norms j x).1) ∧
      Tendsto (fun j => ⨆ x : K, (H.norms j x).2) atTop (𝓝 0) := by
  apply compactHeatSlices E ι F κ
    (fun j x => (H.norms j x).1) (fun j x => (H.norms j x).2) _ K hK hne
  intro x
  let A := A₀ x
  obtain ⟨L,hL,hx,hsub⟩ := exists_compact_subset A.c.open_source A.center
  let W := interior L
  have hw : IsOpen W := isOpen_interior
  have hc : IsCompact (closure W) :=
    hL.of_isClosed_subset isClosed_closure (closure_minimal interior_subset hL.isClosed)
  have hs : W ⊆ A.c.source := interior_subset.trans hsub
  let V := A.c.target ∩ A.c.symm ⁻¹' W
  have hv : IsOpen V := A.c.symm.isOpen_inter_preimage hw
  have hcenter : A.c x ∈ V :=
    ⟨A.c.map_source A.center,by rw [mem_preimage,A.c.left_inv A.center]; exact hx⟩
  have hU : V ⊆ A.S.U := by rw [A.coord]; exact inter_subset_left
  have ha (j : ℕ) := A.formula W hw hs _ (hint W hw hc j).1
  have hb (j : ℕ) := A.formula W hw hs _ (hint W hw hc j).2
  let G := fun j p (hp : p ∈ V ×ˢ Ioo (-1:ℝ) 1) =>
    (H.patch x j p ⟨hp.1.1,hp.2⟩).toGerm
  refine ⟨⟨A.c,A.center,A.S,A.coord,A.μ,A.haar,A.ρ,A.pos,A.vol,V,hv,hcenter,hU,
    fun j => e j ∘ pullback A,fun j => q j ∘ pullback A,G,?_,
    fun j => ⟨(ha j).1,(hb j).1⟩,?_,?_⟩⟩
  · intro j y hy
    rw [sliceValues_eq,H.norms_eq]
    rfl
  · obtain ⟨C,hC⟩ := hbd W hw hc
    exact ⟨C,fun j => (ha j).2.trans_le (hC j)⟩
  · exact (hdis W hw hc).congr' (Eventually.of_forall fun j => (hb j).2.symm)
end ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parabolic
end
