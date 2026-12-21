import NonlinearBKNMorphism.Analysis.HarmonicMaps.PairedFrameLift

/-! Interior compactness with varying coefficients and linear growth in the
gradient. Applied to a sequence of difference quotients, this gives one full
additional derivative of a semilinear elliptic solution. -/

set_option maxHeartbeats 2700000

noncomputable section
open Filter Set Metric
open scoped Topology ContDiff
namespace ComplexFiberBundle.Analysis.HarmonicMaps.EllipticLimit
open LocalCompactness

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {ι : Type*} [Fintype ι]

structure SmoothPaths (U : Set E) (u : ℕ → E → F) (f : E → F) : Prop where
  paths : ∀ a ∈ U, ∀ (s : ℕ → ℕ) (z : ℕ → E), Tendsto s atTop atTop → Tendsto z atTop (𝓝 a) →
    (∀ᶠ k in atTop, ContDiffAt ℝ 2 (u (s k)) (z k)) ∧
    Tendsto (fun k => u (s k) (z k)) atTop (𝓝 (f a))

/-- A sequential formulation of the growth bound. The normalization allows an
unbounded gradient before the interior estimate has been applied. -/
def TraceControl (A : ℕ → E → ι → E) (u : ℕ → E → F) (a : E) : Prop :=
  ∀ (s : ℕ → ℕ) (z : ℕ → E), Tendsto s atTop atTop → Tendsto z atTop (𝓝 a) →
    ∀ (r : ℕ → ℝ) (c : ℝ) (L : E →L[ℝ] F), Tendsto r atTop (𝓝 c) →
    Tendsto (fun k => r k • fderiv ℝ (u (s k)) (z k)) atTop (𝓝 L) →
    ∃ b : F, Tendsto (fun k => r k • secondTrace (A (s k) (z k)) (u (s k)) (z k)) atTop (𝓝 b)

def TraceBound (A : ℕ → E → ι → E) (u : ℕ → E → F) (a : E) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (s : ℕ → ℕ) (z : ℕ → E), Tendsto s atTop atTop →
    Tendsto z atTop (𝓝 a) → ∀ᶠ k in atTop, ‖secondTrace (A (s k) (z k)) (u (s k)) (z k)‖ ≤ C

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
  {U : Set E} {A : ℕ → E → ι → E} {V : E → ι → E} {u : ℕ → E → F} {f : E → F} {a : E}

private theorem localGrowth (h : TraceControl A u a) :
    ∃ C : ℝ, 0 < C ∧ ∃ R : ℝ, 0 < R ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ y ∈ closedBall a R,
      ‖secondTrace (A n y) (u n) y‖ ≤ C * (1 + ‖fderiv ℝ (u n) y‖) := by
  letI : ProperSpace (ℝ × (E →L[ℝ] F)) := FiniteDimensional.proper ℝ _
  by_contra! bad
  choose s hs z hz hb using fun (k : ℕ) =>
    bad ((k : ℝ)+1) (by positivity) (spacing k) (spacing_pos k) k
  let D := fun k => fderiv ℝ (u (s k)) (z k)
  let r := fun k => (1 + ‖D k‖)⁻¹
  let p := fun k => (r k,r k • D k)
  have hr (k : ℕ) : 0 < r k := by dsimp only [r]; positivity
  have hp (k : ℕ) : p k ∈ closedBall 0 1 := by
    rw [mem_closedBall,dist_zero_right,Prod.norm_def,max_le_iff]
    change ‖r k‖ ≤ 1 ∧ ‖r k • D k‖ ≤ 1
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (hr k)]
    dsimp only [r]
    constructor
    · exact inv_le_one_of_one_le₀ (by simp)
    · exact (inv_mul_le_iff₀ (by positivity : 0 < 1 + ‖D k‖)).mpr (by linarith)
  obtain ⟨l,_,φ,hφ,hl⟩ := (isCompact_closedBall (0 : ℝ × (E →L[ℝ] F)) 1).tendsto_subseq hp
  have hrφ : Tendsto (r ∘ φ) atTop (𝓝 l.1) :=
    (continuous_fst.tendsto l).comp hl
  have hDφ : Tendsto (fun k => r (φ k) • D (φ k)) atTop (𝓝 l.2) :=
    (continuous_snd.tendsto l).comp hl
  obtain ⟨b,hb'⟩ := h (s ∘ φ) (z ∘ φ) ((indices hs).comp hφ.tendsto_atTop)
    ((shrinkLim spacing_lim hz).comp hφ.tendsto_atTop) (r ∘ φ) l.1 l.2 hrφ hDφ
  have ht : Tendsto (fun k => (φ k : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop
  obtain ⟨j,hj,hj'⟩ := ((hb'.norm.eventually (gt_mem_nhds (lt_add_one ‖b‖))).and
    (ht.eventually (eventually_ge_atTop (‖b‖+1)))).exists
  change ‖r (φ j) • secondTrace (A (s (φ j)) (z (φ j))) (u (s (φ j))) (z (φ j))‖ < ‖b‖+1 at hj
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (hr _)] at hj
  have he := (inv_mul_lt_iff₀ (by positivity : 0 < 1 + ‖D (φ j)‖)).mp hj
  have hbad := hb (φ j)
  change ((φ j : ℝ)+1) * (1 + ‖D (φ j)‖) < _ at hbad
  have hle := mul_le_mul_of_nonneg_right (show ‖b‖ + 1 ≤ (φ j : ℝ)+1 by linarith)
    (show 0 ≤ 1 + ‖D (φ j)‖ by positivity)
  linarith only [he,hbad,hle]

private theorem boundedTrace (hU : IsOpen U) (P : MovingFrames U V A)
    (S : SmoothPaths U u f) (ha : a ∈ U) (H : TraceControl A u a) : TraceBound A u a := by
  letI : ProperSpace E := FiniteDimensional.proper ℝ E
  obtain ⟨C,hC,R,hR,N,hN⟩ := localGrowth H
  obtain ⟨K,hK,T,hT,hA⟩ := P.bounds hU ha
  obtain ⟨W,hW,M,hM⟩ := nearUniform (a := a) (P := fun n y =>
    ContDiffAt ℝ 2 (u n) y ∧ ‖u n y‖ ≤ ‖f a‖+1) (by
      intro s z hs hz
      have j := S.paths a ha s z hs hz
      filter_upwards [j.1,j.2.norm.eventually (gt_mem_nhds (lt_add_one ‖f a‖))] with k hk hk'
      exact ⟨hk,le_of_lt hk'⟩)
  let r := min 1 (min R (min T W))
  have hr : 0 < r := lt_min zero_lt_one (lt_min hR (lt_min hT hW))
  have hrR : r ≤ R := (min_le_right _ _).trans (min_le_left _ _)
  have hrT : r ≤ T := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hrW : r ≤ W := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  let B := max C (‖f a‖+1)
  have hB : 0 < B := lt_max_of_lt_left hC
  obtain ⟨J,hJ,hj⟩ := localGradientBound (E := E) (F := F) (ι := ι) hr
    (show r ≤ 1 from min_le_left _ _) hK.le hB
  have hb : ∀ᶠ n in atTop, ∀ y ∈ closedBall a (r/2), ‖secondTrace (A n y) (u n) y‖ ≤ B * (1+J) := by
    filter_upwards [hA,eventually_ge_atTop (max N M)] with n hn hn'
    have h₁ (y : E) (hy : y ∈ closedBall a r) := hM n ((le_max_right N M).trans hn') y
      (closedBall_subset_closedBall hrW hy)
    have h₂ (y : E) (hy : y ∈ closedBall a r) :
        ‖secondTrace (A n y) (u n) y‖ ≤ B * (1 + ‖fderiv ℝ (u n) y‖) :=
      (hN n ((le_max_left N M).trans hn') y (closedBall_subset_closedBall hrR hy)).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    have hgrad := hj a (A n) (u n) (hn.mono (closedBall_subset_closedBall hrT))
      (fun y hy => (h₁ y hy).1) (fun y hy => (h₁ y hy).2.trans (le_max_right _ _)) h₂
    intro y hy
    exact (h₂ y (closedBall_subset_closedBall (half_le_self hr.le) hy)).trans
      (mul_le_mul_of_nonneg_left (add_le_add (le_refl (1 : ℝ)) (hgrad _ hy)) hB.le)
  refine ⟨B*(1+J),by positivity,?_⟩
  intro s z hs hz
  filter_upwards [hs.eventually hb,hz.eventually (ball_mem_nhds a (half_pos hr))] with k hk hk'
  exact hk _ (ball_subset_closedBall hk')

private theorem collapse (hU : IsOpen U) (P : MovingFrames U V A)
    (S : SmoothPaths U u (fun _ => 0)) (ha : a ∈ U) (H : TraceBound A u a)
    {z : ℕ → E} (hz : Tendsto z atTop (𝓝 a)) :
    Tendsto (fun n => fderiv ℝ (u n) (z n)) atTop (𝓝 0) := by
  letI : ProperSpace E := FiniteDimensional.proper ℝ E
  obtain ⟨K,hK,R,hR,hA⟩ := P.bounds hU ha
  obtain ⟨B,hB,hb⟩ := H
  obtain ⟨T,hT,N,hN⟩ := nearUniform (a := a) (P := fun n y => y ∈ U ∧
    ContDiffAt ℝ 2 (u n) y ∧ ‖secondTrace (A n y) (u n) y‖ ≤ B) (by
      intro s w hs hw
      exact (hw.eventually (hU.mem_nhds ha)).and
        ((S.paths a ha s w hs hw).1.and (hb s w hs hw)))
  let r := min R T
  have hr : 0 < r := lt_min hR hT
  have sub : closedBall a r ⊆ closedBall a T := closedBall_subset_closedBall (min_le_right _ _)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ,hδ,hg⟩ := uniformSmall (E := E) (F := F) (ι := ι) (K := K)
    (half_pos hr) hB.le (lt_min (half_pos hε) zero_lt_one) (min_le_right _ _)
  have small : ∀ᶠ n in atTop, ∀ y ∈ closedBall a r, ‖u n y‖ ≤ δ := by
    apply onCompact (isCompact_closedBall _ _)
    intro x hx s w hs hw
    have hx' := (hN N le_rfl x (sub hx)).1
    have ht := (S.paths x hx' s w hs hw).2
    filter_upwards [Metric.tendsto_nhds.mp ht δ hδ] with k hk
    simpa only [dist_zero_right] using hk.le
  filter_upwards [hA,small,eventually_ge_atTop N,hz.eventually (ball_mem_nhds a (half_pos hr))]
    with n hn hn' hN' hzn
  have incl : closedBall (z n) (r/2) ⊆ closedBall a r := by
    intro y hy
    have hza : dist (z n) a < r / 2 := hzn
    apply mem_closedBall.mpr
    linarith only [dist_triangle y (z n) a, mem_closedBall.mp hy, hza]
  rw [dist_zero_right]
  refine lt_of_le_of_lt (hg (z n) (A n) (u n) ?_ ?_ ?_ ?_)
    ((min_le_left _ _).trans_lt (half_lt_self hε))
  · exact hn.mono (incl.trans (closedBall_subset_closedBall (min_le_left _ _)))
  · exact fun y hy => (hN n hN' y (sub (incl hy))).2.1
  · exact fun y hy => (hN n hN' y (sub (incl hy))).2.2
  · exact fun y hy => hn' y (incl hy)

private theorem oscillation (hU : IsOpen U) (P : MovingFrames U V A)
    (S : SmoothPaths U u f) (ha : a ∈ U) (H : TraceControl A u a) {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ N, ∀ x ∈ closedBall a r, ∀ y ∈ closedBall a r,
      ‖fderiv ℝ (u n) x - fderiv ℝ (u m) y‖ ≤ ε := by
  letI : ProperSpace E := FiniteDimensional.proper ℝ E
  obtain ⟨R,hR,hsub⟩ := innerBall hU ha
  obtain ⟨C,hC,hbound⟩ := boundedTrace hU P S ha H
  have fit (k : ℕ) : ∃ N : ℕ, ∀ n ≥ N, Fits (A n) V (closedBall a R) k :=
    eventually_atTop.mp (P.fitsEventually hU (isCompact_closedBall _ _) hsub k)
  choose N hN using fit
  by_contra! bad
  choose s hs m hm x hx y hy hbad using fun k =>
    bad (spacing k ^ 2 / 2) (by have := spacing_pos k; positivity) (max k (N k))
  have hs' := indices (s := s) (fun k => (le_max_left k (N k)).trans (hs k))
  have hm' := indices (s := m) (fun k => (le_max_left k (N k)).trans (hm k))
  have ht : Tendsto (fun k => spacing k ^ 2 / 2) atTop (𝓝 0) := by
    have h := (spacing_lim.pow 2).div (tendsto_const_nhds (x := (2 : ℝ))) (by norm_num)
    simp only [zero_pow (by decide : 2 ≠ 0),zero_div] at h
    exact h.congr' (Eventually.of_forall fun k => rfl)
  have hxl := shrinkLim ht hx
  have hyl := shrinkLim ht hy
  let A₁ := fun k => A (s k)
  let A₂ := fun k => A (m k)
  have sub : ball a R ⊆ U := ball_subset_closedBall.trans hsub
  have h₁ : ∀ k, Fits (A₁ k) V (ball a R) k := fun k z hz =>
    hN k _ ((le_max_right k (N k)).trans (hs k)) z (ball_subset_closedBall hz)
  have h₂ : ∀ k, Fits (A₂ k) V (ball a R) k := fun k z hz =>
    hN k _ ((le_max_right k (N k)).trans (hm k)) z (ball_subset_closedBall hz)
  have frame := pairedFrames isOpen_ball (P.restrict sub hs') (P.restrict sub hm') h₁ h₂
  let W := (foot E) ⁻¹' ball a R
  have hW : IsOpen W := isOpen_ball.preimage (foot E).continuous
  let b := joinPoint E (a,0)
  have hb : b ∈ W := by
    change foot E (joinPoint E (a,0)) ∈ ball a R
    rw [foot_join]; exact mem_ball_self hR
  let L := ContinuousLinearMap.snd ℝ F F - ContinuousLinearMap.fst ℝ F F
  let g := fun n z => L (u (s n) (foot E z),u (m n) (displaced E (spacing n) z))
  have hg : SmoothPaths W g (fun _ => 0) := by
    constructor
    intro p hp φ z hφ hz
    have hp' : foot E p ∈ U := sub hp
    have j := S.paths _ hp' (s ∘ φ) _ (hs'.comp hφ) (((foot E).continuous.tendsto _).comp hz)
    have l := S.paths _ hp' (m ∘ φ) _ (hm'.comp hφ) (displacedPath hφ hz)
    refine ⟨?_,?_⟩
    · filter_upwards [j.1,l.1] with k hk hk'
      exact pairSmooth (spacing (φ k)) L (f := u (s (φ k))) (g := u (m (φ k)))
        (x := z k) hk hk'
    · have hh := l.2.sub j.2
      rw [sub_self] at hh
      exact hh
  have hbnd : TraceBound (mixed A₁ A₂) g b := by
    refine ⟨C+C,by positivity,?_⟩
    intro φ z hφ hz
    have hp : Tendsto (fun k => foot E (z k)) atTop (𝓝 a) := by
      have h := ((foot E).continuous.tendsto _).comp hz
      simpa only [b,foot_join,Function.comp_def] using h
    have hq : Tendsto (fun k => displaced E (spacing (φ k)) (z k)) atTop (𝓝 a) := by
      have h := displacedPath hφ hz
      simpa only [b,foot_join,Function.comp_def] using h
    have j := S.paths _ ha (s ∘ φ) _ (hs'.comp hφ) hp
    have l := S.paths _ ha (m ∘ φ) _ (hm'.comp hφ) hq
    filter_upwards [j.1,l.1,hbound (s ∘ φ) _ (hs'.comp hφ) hp,
      hbound (m ∘ φ) _ (hm'.comp hφ) hq] with k hk hk' hu hv
    dsimp only [g]
    rw [pairTrace A₁ A₂ (φ k) L (f := u (s (φ k))) (g := u (m (φ k)))
      (x := z k) hk hk']
    exact (norm_sub_le _ _).trans (add_le_add hv hu)
  let z := fun k => joinPoint E (x k,(spacing k)⁻¹ • (y k-x k))
  have hz : Tendsto z atTop (𝓝 b) := by
    have hv : Tendsto (fun k => (spacing k)⁻¹ • (y k-x k)) atTop (𝓝 0) := by
      apply negligible spacing_lim spacing_pos
      exact Eventually.of_forall fun k => by
        change ‖y k - x k‖ ≤ spacing k ^ 2
        rw [← dist_eq_norm]
        have hh := dist_triangle (y k) a (x k)
        rw [dist_comm a (x k)] at hh
        linarith only [hh,mem_closedBall.mp (hx k),mem_closedBall.mp (hy k)]
    exact ((joinPoint E).continuous.tendsto _).comp (hxl.prodMk_nhds hv)
  have hzero := collapse hW frame hg hb hbnd hz
  have hfoot (k : ℕ) : foot E (z k) = x k := foot_join E _
  have hmove (k : ℕ) : displaced E (spacing k) (z k) = y k := by
    rw [displaced_apply,hfoot]
    dsimp only [z]
    rw [vertical_join,smul_inv_smul₀ (spacing_pos k).ne']
    abel
  have hlim : Tendsto (fun k => fderiv ℝ (u (m k)) (y k) - fderiv ℝ (u (s k)) (x k))
      atTop (𝓝 0) := by
    have hc : Tendsto (fun k => (fderiv ℝ (g k) (z k)).comp (horizontal E)) atTop (𝓝 0) :=
      compLim hzero (tendsto_const_nhds (x := horizontal E))
    refine hc.congr' ?_
    filter_upwards [(S.paths _ ha s x hs' hxl).1,(S.paths _ ha m y hm' hyl).1] with k hk hk'
    have hf : ContDiffAt ℝ 2 (u (s k)) (foot E (z k)) := by rw [hfoot]; exact hk
    have hv : ContDiffAt ℝ 2 (u (m k)) (displaced E (spacing k) (z k)) := by rw [hmove]; exact hk'
    ext v
    have h := pairDerivative (spacing k) L (f := u (s k)) (g := u (m k))
      (x := z k) hf hv v
    rw [hfoot,hmove] at h
    exact h
  obtain ⟨k,hk⟩ := (Metric.tendsto_nhds.mp hlim ε hε).exists
  rw [dist_zero_right,norm_sub_rev] at hk
  exact (not_lt_of_ge hk.le) (hbad k)

/-- Local uniform convergence and normalized trace control imply convergence
of the first derivatives in every moving sequence of points. -/
theorem derivativeTrack (hU : IsOpen U) (P : MovingFrames U V A)
    (S : SmoothPaths U u f) (ha : a ∈ U) (H : TraceControl A u a) : MovingJet u a (f a) := by
  letI : ProperSpace (E →L[ℝ] F) := FiniteDimensional.proper ℝ _
  have hc : CauchySeq (fun n => fderiv ℝ (u n) a) := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨r,hr,N,hN⟩ := oscillation hU P S ha H (half_pos hε)
    refine ⟨N,?_⟩
    intro n hn m hm
    rw [dist_eq_norm]
    exact (hN n hn m hm a (mem_closedBall_self hr.le) a (mem_closedBall_self hr.le)).trans_lt
      (half_lt_self hε)
  obtain ⟨L,hL⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨L,?_⟩
  intro s z hs hz
  have j := S.paths a ha s z hs hz
  refine ⟨j.1.mono fun _ hk => hk.differentiableAt (by norm_num),j.2,?_⟩
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨r,hr,N,hN⟩ := oscillation hU P S ha H (half_pos hε)
  filter_upwards [hs.eventually (eventually_ge_atTop N),hz.eventually (ball_mem_nhds a hr),
    Metric.tendsto_nhds.mp (hL.comp hs) _ (half_pos hε)] with k hk hk' hl
  have hh := hN _ hk _ hk _ (ball_subset_closedBall hk') a (mem_closedBall_self hr.le)
  rw [← dist_eq_norm] at hh
  change dist (fderiv ℝ (u (s k)) a) L < ε / 2 at hl
  exact (dist_triangle _ (fderiv ℝ (u (s k)) a) _).trans_lt (by linarith only [hh,hl])

end ComplexFiberBundle.Analysis.HarmonicMaps.EllipticLimit
end