import NonlinearBKNMorphism.Analysis.HarmonicMaps.UniformTraceGradient

/-! Sequential local convergence of first derivatives, including the uniform
spanning bounds needed for varying elliptic frames. -/

set_option maxHeartbeats 2700000

noncomputable section
open Filter Set Metric
open scoped Topology ContDiff
namespace ComplexFiberBundle.Analysis.HarmonicMaps.EllipticLimit
open LocalCompactness

def spacing (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

theorem spacing_pos (n : ℕ) : 0 < spacing n := by unfold spacing; positivity

theorem spacing_lim : Tendsto spacing atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

theorem indices {s : ℕ → ℕ} (hs : ∀ k, k ≤ s k) : Tendsto s atTop atTop :=
  tendsto_atTop.2 fun n => (eventually_ge_atTop n).mono fun k hk => hk.trans (hs k)

section Sequences
variable {E F G H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H] {ι : Type*} [Fintype ι]

theorem sumLim {u : ℕ → ι → F} {v : ι → F}
    (h : ∀ i, Tendsto (fun k => u k i) atTop (𝓝 (v i))) :
    Tendsto (fun k => ∑ i, u k i) atTop (𝓝 (∑ i, v i)) := by
  classical
  have aux (s : Finset ι) : Tendsto (fun k => ∑ i ∈ s, u k i) atTop (𝓝 (∑ i ∈ s, v i)) := by
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty] <;> exact tendsto_const_nhds
    | @insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact (h i).add ih
  exact aux Finset.univ

/-- Evaluation is jointly continuous for the operator norm. -/
theorem applyLim {A : ℕ → E →L[ℝ] F} {a : E →L[ℝ] F}
    {u : ℕ → E} {v : E} (ha : Tendsto A atTop (𝓝 a)) (hu : Tendsto u atTop (𝓝 v)) :
    Tendsto (fun n => A n (u n)) atTop (𝓝 (a v)) := by
  have herr : Tendsto (fun n => (A n - a) (u n)) atTop (𝓝 0) := by
    have hb := (ha.sub (tendsto_const_nhds (x := a))).norm.mul hu.norm
    rw [sub_self,norm_zero,zero_mul] at hb
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hb.eventually (gt_mem_nhds hε)] with n hn
    rw [dist_zero_right]
    exact ((A n - a).le_opNorm (u n)).trans_lt hn
  have ht := herr.add ((a.continuous.tendsto v).comp hu)
  rw [zero_add] at ht
  refine ht.congr' (Eventually.of_forall fun n => ?_)
  exact sub_add_cancel (A n (u n)) (a (u n))

theorem compLim {A : ℕ → F →L[ℝ] G} {B : ℕ → E →L[ℝ] F}
    {a : F →L[ℝ] G} {b : E →L[ℝ] F}
    (ha : Tendsto A atTop (𝓝 a)) (hb : Tendsto B atTop (𝓝 b)) :
    Tendsto (fun k => (A k).comp (B k)) atTop (𝓝 (a.comp b)) :=
  applyLim (((ContinuousLinearMap.compL ℝ E F G).continuous.tendsto a).comp ha) hb

theorem innerBall {U : Set E} (hU : IsOpen U) {a : E} (ha : a ∈ U) :
    ∃ R : ℝ, 0 < R ∧ closedBall a R ⊆ U := by
  obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds ha)
  exact ⟨r/2,half_pos hr,(closedBall_subset_ball (half_lt_self hr)).trans h⟩

theorem shrinkLim {a : E} {z : ℕ → E} {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0))
    (hz : ∀ k, z k ∈ closedBall a (r k)) : Tendsto z atTop (𝓝 a) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  exact (hr.eventually (gt_mem_nhds hε)).mono fun k hk => (mem_closedBall.mp (hz k)).trans_lt hk

theorem nearUniform {a : E} {P : ℕ → E → Prop}
    (h : ∀ (s : ℕ → ℕ) (z : ℕ → E), Tendsto s atTop atTop → Tendsto z atTop (𝓝 a) →
      ∀ᶠ k in atTop, P (s k) (z k)) :
    ∃ R : ℝ, 0 < R ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ x ∈ closedBall a R, P n x := by
  by_contra! bad
  choose s hs z hz hn using fun k => bad (spacing k) (spacing_pos k) k
  obtain ⟨k,hk⟩ := (h s z (indices hs) (shrinkLim spacing_lim hz)).exists
  exact hn k hk

theorem onCompact {K : Set E} (hc : IsCompact K) {P : ℕ → E → Prop}
    (h : ∀ x ∈ K, ∀ (s : ℕ → ℕ) (z : ℕ → E), Tendsto s atTop atTop →
      Tendsto z atTop (𝓝 x) → ∀ᶠ k in atTop, P (s k) (z k)) :
    ∀ᶠ n in atTop, ∀ x ∈ K, P n x := by
  rw [eventually_atTop]
  by_contra! bad
  choose s hs z hz hn using bad
  obtain ⟨x,hx,φ,hφ,hz'⟩ := hc.tendsto_subseq hz
  obtain ⟨k,hk⟩ := (h x hx (s ∘ φ) (z ∘ φ) ((indices hs).comp hφ.tendsto_atTop) hz').exists
  exact hn (φ k) hk

theorem negligible {t : ℕ → ℝ} {u : ℕ → F} (ht : Tendsto t atTop (𝓝 0))
    (hp : ∀ k, 0 < t k) (hu : ∀ᶠ k in atTop, ‖u k‖ ≤ t k ^ 2) :
    Tendsto (fun k => (t k)⁻¹ • u k) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hu, ht.eventually (gt_mem_nhds hε)] with k hk he
  rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hp k))]
  exact lt_of_le_of_lt ((inv_mul_le_iff₀ (hp k)).mpr (by simpa only [pow_two] using hk)) he

theorem perturb {p q a b : ℕ → F} {t r : ℕ → ℝ} {c : ℝ} {v : F}
    (ha : Tendsto (fun k => t k • (a k - p k)) atTop (𝓝 0))
    (hb : Tendsto (fun k => t k • (b k - q k)) atTop (𝓝 0))
    (hr : Tendsto r atTop (𝓝 c))
    (h : Tendsto (fun k => (r k * t k) • (q k - p k)) atTop (𝓝 v)) :
    Tendsto (fun k => (r k * t k) • (b k - a k)) atTop (𝓝 v) := by
  have hh := h.add (hr.smul (hb.sub ha))
  rw [sub_zero,smul_zero,add_zero] at hh
  refine hh.congr' (Eventually.of_forall fun k => ?_)
  rw [← smul_sub,smul_smul,← smul_add]
  congr 1
  abel

theorem perturbOne {p q a b : ℕ → F} {t : ℕ → ℝ} {v : F}
    (ha : Tendsto (fun k => t k • (a k - p k)) atTop (𝓝 0))
    (hb : Tendsto (fun k => t k • (b k - q k)) atTop (𝓝 0))
    (h : Tendsto (fun k => t k • (q k - p k)) atTop (𝓝 v)) :
    Tendsto (fun k => t k • (b k - a k)) atTop (𝓝 v) := by
  have hr : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  simpa only [one_mul] using perturb ha hb hr (by simpa only [one_mul] using h)

theorem flipError {p q : ℕ → F} {t : ℕ → ℝ}
    (h : Tendsto (fun k => t k • (p k - q k)) atTop (𝓝 0)) :
    Tendsto (fun k => t k • (q k - p k)) atTop (𝓝 0) := by
  simpa only [← smul_neg,neg_sub,neg_zero] using h.neg

private theorem linearError {U : Set E} (hc : Convex ℝ U) {f : E → F} {L : E →L[ℝ] F}
    {δ : ℝ} (h : ∀ x ∈ U, DifferentiableAt ℝ f x ∧ ‖fderiv ℝ f x - L‖ ≤ δ)
    {p q : E} (hp : p ∈ U) (hq : q ∈ U) :
    ‖f q - f p - L (q-p)‖ ≤ δ * ‖q-p‖ := by
  let g := fun x => f x - L x
  have hd (x : E) (hx : x ∈ U) : DifferentiableAt ℝ g x :=
    (h x hx).1.sub L.differentiableAt
  have hb (x : E) (hx : x ∈ U) : ‖fderiv ℝ g x‖ ≤ δ := by
    have he : fderiv ℝ g x = fderiv ℝ f x - L :=
      ((h x hx).1.hasFDerivAt.sub L.hasFDerivAt).fderiv
    rw [he]
    exact (h x hx).2
  have he : f q - f p - L (q-p) = g q - g p := by
    dsimp only [g]; rw [map_sub]; abel
  rw [he]
  simpa only [← dist_eq_norm,dist_comm p q,dist_comm (g p) (g q)] using
    hc.norm_image_sub_le_of_norm_fderiv_le hd hb hp hq

/-- The chain rule for an arbitrary rescaled secant, with both endpoints moving. -/
theorem scaleChain {f : E → F} {x : E} {p q : ℕ → E} {r : ℕ → ℝ} {v : E}
    (hd : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y) (hc : ContinuousAt (fderiv ℝ f) x)
    (hp : Tendsto p atTop (𝓝 x)) (hq : Tendsto q atTop (𝓝 x))
    (hv : Tendsto (fun k => r k • (q k - p k)) atTop (𝓝 v)) :
    Tendsto (fun k => r k • (f (q k) - f (p k))) atTop (𝓝 (fderiv ℝ f x v)) := by
  let L := fderiv ℝ f x
  have he : Tendsto (fun k => r k • (f (q k) - f (p k)) - L (r k • (q k - p k)))
      atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    let δ := ε / (‖v‖ + 1)
    have hδ : 0 < δ := by dsimp only [δ]; positivity
    have hnear : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y ∧ ‖fderiv ℝ f y - L‖ ≤ δ := by
      filter_upwards [hd, Metric.tendsto_nhds.mp hc.tendsto δ hδ] with y hy hy'
      exact ⟨hy,by simpa only [L,dist_eq_norm] using hy'.le⟩
    obtain ⟨R,hR,hsub⟩ := Metric.mem_nhds_iff.mp hnear
    filter_upwards [hp.eventually (ball_mem_nhds x hR),hq.eventually (ball_mem_nhds x hR),
      hv.norm.eventually (gt_mem_nhds (lt_add_one ‖v‖))] with k h₁ h₂ h₃
    rw [dist_zero_right,map_smul,← smul_sub,norm_smul]
    calc
      _ ≤ ‖r k‖ * (δ * ‖q k - p k‖) := mul_le_mul_of_nonneg_left
        (linearError (convex_ball x R) (fun y hy => hsub hy) h₁ h₂) (norm_nonneg _)
      _ = δ * ‖r k • (q k - p k)‖ := by rw [norm_smul]; ring
      _ < δ * (‖v‖ + 1) := mul_lt_mul_of_pos_left h₃ hδ
      _ = ε := div_mul_cancel₀ _ (by positivity)
  have hh := he.add ((L.continuous.tendsto _).comp hv)
  rw [zero_add] at hh
  exact hh.congr' (Eventually.of_forall fun k => sub_add_cancel _ _)

structure PathJet (u : ℕ → E → F) (z : ℕ → E) (v : F) (L : E →L[ℝ] F) : Prop where
  diff : ∀ᶠ k in atTop, DifferentiableAt ℝ (u k) (z k)
  values : Tendsto (fun k => u k (z k)) atTop (𝓝 v)
  slopes : Tendsto (fun k => fderiv ℝ (u k) (z k)) atTop (𝓝 L)

def MovingJet (u : ℕ → E → F) (x : E) (v : F) : Prop :=
  ∃ L : E →L[ℝ] F, ∀ (s : ℕ → ℕ) (z : ℕ → E), Tendsto s atTop atTop →
    Tendsto z atTop (𝓝 x) → PathJet (fun k => u (s k)) z v L

namespace MovingJet
variable {u w : ℕ → E → F} {x : E} {v b : F}

theorem post (h : MovingJet u x v) (P : F →L[ℝ] G) :
    MovingJet (fun k y => P (u k y)) x (P v) := by
  obtain ⟨L,hL⟩ := h
  refine ⟨P.comp L, ?_⟩
  intro s z hs hz
  have j := hL s z hs hz
  refine ⟨j.diff.mono fun k hk => P.differentiableAt.comp _ hk,
    (P.continuous.tendsto _).comp j.values, ?_⟩
  refine (compLim (tendsto_const_nhds (x := P)) j.slopes).congr' ?_
  filter_upwards [j.diff] with k hk
  exact (P.hasFDerivAt.comp _ hk.hasFDerivAt).fderiv.symm

theorem pre {y : G} {P : G →L[ℝ] E} {Q : ℕ → G →L[ℝ] E}
    (h : MovingJet u (P y) v) (hq : Tendsto Q atTop (𝓝 P)) :
    MovingJet (fun k z => u k (Q k z)) y v := by
  obtain ⟨L,hL⟩ := h
  refine ⟨L.comp P, ?_⟩
  intro s z hs hz
  have j := hL s (fun k => Q (s k) (z k)) hs (applyLim (hq.comp hs) hz)
  refine ⟨j.diff.mono fun k hk => hk.comp (z k) (Q (s k)).differentiableAt,j.values,?_⟩
  refine (compLim j.slopes (hq.comp hs)).congr' ?_
  filter_upwards [j.diff] with k hk
  exact (hk.hasFDerivAt.comp (z k) (Q (s k)).hasFDerivAt).fderiv.symm

theorem add (h : MovingJet u x v) (g : MovingJet w x b) :
    MovingJet (fun k y => u k y + w k y) x (v+b) := by
  obtain ⟨L,hL⟩ := h
  obtain ⟨M,hM⟩ := g
  refine ⟨L+M, ?_⟩
  intro s z hs hz
  have j := hL s z hs hz
  have l := hM s z hs hz
  refine ⟨(j.diff.and l.diff).mono fun k hk => hk.1.add hk.2,j.values.add l.values,?_⟩
  refine (j.slopes.add l.slopes).congr' ?_
  filter_upwards [j.diff,l.diff] with k hk hk'
  exact (hk.hasFDerivAt.add hk'.hasFDerivAt).fderiv.symm

theorem sub (h : MovingJet u x v) (g : MovingJet w x b) :
    MovingJet (fun k y => u k y - w k y) x (v-b) := by
  obtain ⟨L,hL⟩ := h
  obtain ⟨M,hM⟩ := g
  refine ⟨L-M, ?_⟩
  intro s z hs hz
  have j := hL s z hs hz
  have l := hM s z hs hz
  refine ⟨(j.diff.and l.diff).mono fun k hk => hk.1.sub hk.2,j.values.sub l.values,?_⟩
  refine (j.slopes.sub l.slopes).congr' ?_
  filter_upwards [j.diff,l.diff] with k hk hk'
  exact (hk.hasFDerivAt.sub hk'.hasFDerivAt).fderiv.symm

theorem scale (h : MovingJet u x v) {r : ℕ → ℝ} {c : ℝ} (hr : Tendsto r atTop (𝓝 c)) :
    MovingJet (fun k y => r k • u k y) x (c • v) := by
  obtain ⟨L,hL⟩ := h
  refine ⟨c • L, ?_⟩
  intro s z hs hz
  have j := hL s z hs hz
  refine ⟨j.diff.mono fun k hk => (hk.hasFDerivAt.const_smul (r (s k))).differentiableAt,
    (hr.comp hs).smul j.values,?_⟩
  refine ((hr.comp hs).smul j.slopes).congr' ?_
  filter_upwards [j.diff] with k hk
  exact (hk.hasFDerivAt.const_smul (r (s k))).fderiv.symm

theorem pair {w : ℕ → E → G} {b : G} (h : MovingJet u x v) (g : MovingJet w x b) :
    MovingJet (fun k y => (u k y,w k y)) x (v,b) := by
  have he (a : F) (b : G) : ContinuousLinearMap.inl ℝ F G a +
      ContinuousLinearMap.inr ℝ F G b = (a,b) := by simp
  simpa only [he] using (h.post (ContinuousLinearMap.inl ℝ F G)).add
    (g.post (ContinuousLinearMap.inr ℝ F G))

theorem zero (x : E) : MovingJet (fun _ _ => (0 : F)) x 0 := by
  refine ⟨0,fun s z hs hz => ⟨Eventually.of_forall fun _ => differentiableAt_const _,
    tendsto_const_nhds,?_⟩⟩
  simp

end MovingJet

theorem identifyJet {U : Set E} {u : ℕ → E → F} {f : E → F} (hU : IsOpen U)
    (h : ∀ x ∈ U, MovingJet u x (f x)) {a : E} (ha : a ∈ U) :
    DifferentiableAt ℝ f a ∧ ∀ (s : ℕ → ℕ) (z : ℕ → E), Tendsto s atTop atTop →
      Tendsto z atTop (𝓝 a) → PathJet (fun k => u (s k)) z (f a) (fderiv ℝ f a) := by
  obtain ⟨L,hL⟩ := h a ha
  have hv (x : E) (hx : x ∈ U) : Tendsto (fun n => u n x) atTop (𝓝 (f x)) := by
    obtain ⟨_,hh⟩ := h x hx
    exact (hh id (fun _ => x) tendsto_id tendsto_const_nhds).values
  have hd : HasFDerivAt f L a := by
    rw [hasFDerivAt_iff_isLittleO]
    apply Asymptotics.isLittleO_iff.mpr
    intro ε hε
    obtain ⟨R,hR,N,hN⟩ := nearUniform (a := a) (P := fun n y =>
      DifferentiableAt ℝ (u n) y ∧ ‖fderiv ℝ (u n) y - L‖ ≤ ε) (by
        intro s z hs hz
        have j := hL s z hs hz
        filter_upwards [j.diff,Metric.tendsto_nhds.mp j.slopes ε hε] with k hk hk'
        exact ⟨hk,by simpa only [dist_eq_norm] using hk'.le⟩)
    filter_upwards [ball_mem_nhds a hR,hU.mem_nhds ha] with y hy hy'
    have ht := (((hv y hy').sub (hv a ha)).sub
      (tendsto_const_nhds (x := L (y-a)))).norm
    apply le_of_tendsto ht
    filter_upwards [eventually_ge_atTop N] with n hn
    exact linearError (convex_closedBall a R) (hN n hn)
      (mem_closedBall_self hR.le) (ball_subset_closedBall hy)
  refine ⟨hd.differentiableAt,?_⟩
  rw [hd.fderiv]
  exact hL

theorem continuousJet {U : Set E} {u : ℕ → E → F} {f : E → F} (hU : IsOpen U)
    (h : ∀ x ∈ U, MovingJet u x (f x)) {a : E} (ha : a ∈ U) :
    ContinuousAt (fderiv ℝ f) a := by
  change Tendsto (fderiv ℝ f) (𝓝 a) (𝓝 (fderiv ℝ f a))
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨R,hR,N,hN⟩ := nearUniform (a := a) (P := fun n y =>
    dist (fderiv ℝ (u n) y) (fderiv ℝ f a) ≤ ε/2) (by
      intro s z hs hz
      exact (Metric.tendsto_nhds.mp ((identifyJet hU h ha).2 s z hs hz).slopes _
        (half_pos hε)).mono fun _ hk => hk.le)
  filter_upwards [ball_mem_nhds a hR,hU.mem_nhds ha] with y hy hy'
  have ht := ((identifyJet hU h hy').2 id (fun _ => y) tendsto_id tendsto_const_nhds).slopes
  apply lt_of_le_of_lt _ (half_lt_self hε)
  exact le_of_tendsto (ht.dist tendsto_const_nhds)
    ((eventually_ge_atTop N).mono fun n hn => hN n hn y (ball_subset_closedBall hy))

end Sequences

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ι : Type*} [Fintype ι]

/-- Converging frames. The final field keeps track of spanning under limits,
including the case of redundant columns. -/
structure MovingFrames (U : Set E) (V : E → ι → E) (A : ℕ → E → ι → E) : Prop where
  regular : ∀ x ∈ U, ∀ i, ContDiffAt ℝ ∞ (fun y => V y i) x
  jets : ∀ i, ∀ x ∈ U, MovingJet (fun n y => A n y i) x (V x i)
  expand : ∀ x ∈ U, ∀ (s : ℕ → ℕ) (z d : ℕ → E) (v : E),
    Tendsto s atTop atTop → Tendsto z atTop (𝓝 x) → Tendsto d atTop (𝓝 v) →
    ∃ (c : ℕ → ι → ℝ) (l : ι → ℝ), (∀ i, Tendsto (fun k => c k i) atTop (𝓝 (l i))) ∧
      ∀ᶠ k in atTop, (∑ i, c k i • A (s k) (z k) i) = d k

def Fits (A V : E → ι → E) (U : Set E) (k : ℕ) : Prop :=
  ∀ x ∈ U, ∀ i, ‖A x i - V x i‖ ≤ spacing k ^ 2 ∧
    ‖fderiv ℝ (fun y => A y i) x - fderiv ℝ (fun y => V y i) x‖ ≤ spacing k ^ 2

namespace MovingFrames
variable {U W : Set E} {V : E → ι → E} {A : ℕ → E → ι → E}

theorem restrict (h : MovingFrames U V A) (hw : W ⊆ U) {s : ℕ → ℕ}
    (hs : Tendsto s atTop atTop) : MovingFrames W V (fun n => A (s n)) := by
  refine ⟨fun x hx => h.regular x (hw hx),?_,?_⟩
  · intro i x hx
    obtain ⟨L,hL⟩ := h.jets i x (hw hx)
    exact ⟨L,fun r z hr hz => hL (s ∘ r) z (hs.comp hr) hz⟩
  · intro x hx r z d v hr hz hd
    exact h.expand x (hw hx) (s ∘ r) z d v (hs.comp hr) hz hd

theorem jet (h : MovingFrames U V A) (hU : IsOpen U) {x : E} (hx : x ∈ U)
    (i : ι) {s : ℕ → ℕ} {z : ℕ → E} (hs : Tendsto s atTop atTop) (hz : Tendsto z atTop (𝓝 x)) :
    PathJet (fun k y => A (s k) y i) z (V x i) (fderiv ℝ (fun y => V y i) x) :=
  (identifyJet hU (h.jets i) hx).2 s z hs hz

theorem fitsEventually (h : MovingFrames U V A) (hU : IsOpen U) {K : Set E}
    (hc : IsCompact K) (hi : K ⊆ U) (k : ℕ) : ∀ᶠ n in atTop, Fits (A n) V K k := by
  unfold Fits
  apply onCompact hc
  intro x hx s z hs hz
  apply Filter.eventually_all.mpr
  intro i
  have j := h.jet hU (hi hx) i hs hz
  have r := h.regular x (hi hx) i
  have h₁ := j.values.sub (r.continuousAt.tendsto.comp hz)
  have h₂ := j.slopes.sub ((smoothD r).continuousAt.tendsto.comp hz)
  rw [sub_self] at h₁ h₂
  have hp := pow_pos (spacing_pos k) 2
  filter_upwards [Metric.tendsto_nhds.mp h₁ _ hp,Metric.tendsto_nhds.mp h₂ _ hp] with j hj hj'
  simp only [dist_zero_right,Function.comp_def] at hj hj'
  exact ⟨le_of_lt hj,le_of_lt hj'⟩

private theorem expansionBound [ProperSpace E] (h : MovingFrames U V A) {x : E} (hx : x ∈ U) :
    ∃ K : ℝ, 0 < K ∧ ∃ R : ℝ, 0 < R ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ y ∈ closedBall x R,
      ∀ d : E, ∃ c : ι → ℝ, (∑ i, c i • A n y i) = d ∧ ∀ i, |c i| ≤ K * ‖d‖ := by
  by_contra! bad
  choose s hs z hz d hd using fun (k : ℕ) =>
    bad ((k : ℝ)+1) (by positivity) (spacing k) (spacing_pos k) k
  let w := fun k => ‖d k‖⁻¹ • d k
  have hw (k : ℕ) : w k ∈ closedBall (0 : E) 1 := by
    rw [mem_closedBall,dist_zero_right]
    by_cases he : d k = 0
    · simp [w,he]
    have hp := norm_pos_iff.mpr he
    apply le_of_eq
    dsimp only [w]
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),inv_mul_cancel₀ hp.ne']
  have hw' (k : ℕ) : ‖d k‖ • w k = d k := by
    by_cases he : d k = 0
    · simp [w,he]
    exact smul_inv_smul₀ (norm_ne_zero_iff.mpr he) _
  obtain ⟨v,_,φ,hφ,hv⟩ := (isCompact_closedBall (0 : E) 1).tendsto_subseq hw
  obtain ⟨c,l,hc,he⟩ := h.expand x hx (s ∘ φ) (z ∘ φ) (w ∘ φ) v
    ((indices hs).comp hφ.tendsto_atTop) ((shrinkLim spacing_lim hz).comp hφ.tendsto_atTop) hv
  have ht : Tendsto (fun j => (φ j : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop
  have bound : ∀ᶠ j in atTop, ∀ i, |c j i| ≤ (φ j : ℝ)+1 := by
    apply Filter.eventually_all.mpr
    intro i
    filter_upwards [(hc i).abs.eventually (gt_mem_nhds (lt_add_one |l i|)),
      ht.eventually (eventually_ge_atTop |l i|)] with j hj hj'
    exact (show |c j i| < |l i| + 1 from hj).le.trans (add_le_add hj' le_rfl)
  obtain ⟨j,hj,hj'⟩ := (he.and bound).exists
  have hh : (∑ i, (‖d (φ j)‖ * c j i) • A (s (φ j)) (z (φ j)) i) = d (φ j) := by
    simp only [mul_smul,← Finset.smul_sum]
    exact (congrArg (fun y => ‖d (φ j)‖ • y) hj).trans (hw' _)
  obtain ⟨i,hi⟩ := hd (φ j) (fun i => ‖d (φ j)‖ * c j i) hh
  rw [abs_mul,abs_of_nonneg (norm_nonneg _)] at hi
  have hle := mul_le_mul_of_nonneg_left (hj' i) (norm_nonneg (d (φ j)))
  rw [mul_comm ‖d (φ j)‖ ((φ j : ℝ) + 1)] at hle
  exact (not_lt_of_ge hle) hi

theorem bounds [ProperSpace E] (h : MovingFrames U V A) (hU : IsOpen U) {x : E} (hx : x ∈ U) :
    ∃ K : ℝ, 0 < K ∧ ∃ R : ℝ, 0 < R ∧ ∀ᶠ n in atTop, FrameBounds (A n) (closedBall x R) K := by
  let c := fun i => ‖V x i‖ + ‖fderiv ℝ (fun y => V y i) x‖
  let C := (∑ i, c i) + 1
  have hc (i : ι) : 0 ≤ c i := by dsimp only [c]; positivity
  have hC : 0 < C := add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun i _ => hc i) zero_lt_one
  have hi (i : ι) : ‖V x i‖ < C ∧ ‖fderiv ℝ (fun y => V y i) x‖ < C := by
    have hh := Finset.single_le_sum (f := c) (fun j _ => hc j) (Finset.mem_univ i)
    have h' : c i < C := hh.trans_lt (lt_add_one _)
    dsimp only [c] at h'
    constructor <;> linarith [norm_nonneg (V x i),norm_nonneg (fderiv ℝ (fun y => V y i) x)]
  obtain ⟨R,hR,N,hN⟩ := nearUniform (a := x) (P := fun n y => ∀ i,
    DifferentiableAt ℝ (fun z => A n z i) y ∧ ‖A n y i‖ ≤ C ∧
      ‖fderiv ℝ (fun z => A n z i) y‖ ≤ C) (by
        intro s z hs hz
        apply Filter.eventually_all.mpr
        intro i
        have j := h.jet hU hx i hs hz
        filter_upwards [j.diff,j.values.norm.eventually (gt_mem_nhds (hi i).1),
          j.slopes.norm.eventually (gt_mem_nhds (hi i).2)] with k hk hk' hk''
        exact ⟨hk,le_of_lt hk',le_of_lt hk''⟩)
  obtain ⟨D,hD,T,hT,M,hM⟩ := h.expansionBound hx
  refine ⟨max C D,lt_max_of_lt_left hC,min R T,lt_min hR hT,?_⟩
  filter_upwards [eventually_ge_atTop (max N M)] with n hn
  have hn₁ := (le_max_left N M).trans hn
  have hn₂ := (le_max_right N M).trans hn
  have sub : closedBall x (min R T) ⊆ closedBall x R := closedBall_subset_closedBall (min_le_left _ _)
  refine ⟨fun y hy i => (hN n hn₁ y (sub hy) i).2.1.trans (le_max_left _ _),?_,?_⟩
  · intro y hy z hz i
    have hdist := mean_dist (f := fun t => A n t i) (convex_closedBall x R)
      (fun t ht => (hN n hn₁ t ht i).1) (fun t ht => (hN n hn₁ t ht i).2.2) (sub hy) (sub hz)
    rw [dist_eq_norm,dist_eq_norm] at hdist
    exact hdist.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  · intro y hy d
    obtain ⟨v,hv,hv'⟩ := hM n hn₂ y (closedBall_subset_closedBall (min_le_right _ _) hy) d
    exact ⟨v,hv,fun i => (hv' i).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))⟩

end MovingFrames
end ComplexFiberBundle.Analysis.HarmonicMaps.EllipticLimit
end