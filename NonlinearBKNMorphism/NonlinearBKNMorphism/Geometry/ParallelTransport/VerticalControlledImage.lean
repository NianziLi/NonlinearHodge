import NonlinearBKNMorphism.Geometry.ParallelTransport.VerticalFirstDerivativeBounds

/-! # A uniform C¹ estimate on the transformed vertical tensor

All bounds are taken on actual coordinate neighborhoods. The field on the
new image is obtained using a single inverse. The higher derivatives of
the potential and the formula for the transformed graph are retained.
-/

noncomputable section
open Set Filter Metric ContinuousLinearMap
open scoped ContDiff Topology

namespace NzLean.HolomorphicConnections.RealBundleTransport.Beltrami

variable {n m : ℕ} {s r a d p : ℝ} {J : Field n m} {u : TotalModel n m → Coord m}
    {x : TotalModel n m}

def IntegrableField (J : Field n m) (U : Set (TotalModel n m)) : Prop :=
  ∀ x ∈ U, ContDiffAt ℝ ∞ J x ∧ (∀ v, J x (J x v) = -v) ∧
    (∀ v w, verticalNijenhuis J x v w = 0) ∧ (frame (standard m) (J x)).IsInvertible

theorem IntegrableField.coefficient {U : Set (TotalModel n m)}
    (hJ : IntegrableField J U) (hx : x ∈ U) :
    ContDiffAt ℝ ∞ (coeff J) x ∧
      (∀ v, coeff J x (Complex.I • v) = -(Complex.I • coeff J x v)) ∧
      Compatible (standard m) (coeff J) x := by
  obtain ⟨sm,sq,ni,inv⟩ := hJ x hx
  exact ⟨smoothGraph _ sm inv,graph_antilinear standard_square sq inv,
    (compatible_iff standard_square sm sq inv).mpr ni⟩

structure ControlledImage (s r a d p : ℝ) (J : Field n m)
    (u : TotalModel n m → Coord m)
    (e : OpenPartialHomeomorph (TotalModel n m) (TotalModel n m)) : Prop where
  forward : ⇑e = over (corrected u)
  source : e.source = ball 0 r
  covered : closedBall 0 s ⊆ e.target
  displacement : ∀ y ∈ e.target, ‖e.symm y - y‖ ≤ d
  inverseLip : ∀ y ∈ e.target, ∀ z ∈ e.target, ‖e.symm y - e.symm z‖ ≤ 2 * ‖y-z‖
  inverseSmooth : ∀ y ∈ e.target, ContDiffAt ℝ ∞ e.symm y
  inverseBase : ∀ y ∈ e.target, (e.symm y).1 = y.1
  change : ∀ x ∈ e.source, ∀ v,
    transported J u e (e x) (verticalD (corrected u) x v) = verticalD (corrected u) x (J x v)
  field : IntegrableField (transported J u e) e.target
  formula : ∀ y ∈ e.target,
    coeff (transported J u e) y = newCoeff (coeff J) u (e.symm y)
  bound : ∀ y ∈ e.target, JetAt 1 (48 * (p + 4*d*a)) (coeff (transported J u e)) y

private theorem delta_small (hu : ContDiff ℝ ∞ u) (hd : JetAt 2 d u x)
    (hd₁ : d ≤ 1/4) : (1 + ‖standard m‖^2) * ‖delta u x‖ ≤ 1/2 := by
  have h := (jet_one.mp (delta_bound hu hd).2).1
  exact (mul_le_mul (standard_factor m) h (norm_nonneg _) zero_le_two).trans (by linarith)

private theorem delta_inv (hu : ContDiff ℝ ∞ u) (hd : JetAt 2 d u x)
    (hd₁ : d ≤ 1/4) : (shift (delta u x)).IsInvertible :=
  (shift_inverse ((jet_one.mp (delta_bound hu hd).2).1.trans (by linarith))).1

private theorem corrected_d (hu : ContDiff ℝ ∞ u) (x : TotalModel n m) :
    verticalD (corrected u) x = shift (delta u x) :=
  vertical_minus (hu.differentiable (by simp) _)

set_option maxHeartbeats 2400000

theorem controlled_image (hs : 0 ≤ s) (hd₀ : 0 ≤ d) (hr : s+d < r)
    (hd₁ : d ≤ 1/4) (ha : a ≤ 1)
    (hJ : IntegrableField J (ball 0 r)) (hu : ContDiff ℝ ∞ u)
    (hd : ∀ x, ‖x‖ ≤ r → JetAt 2 d u x)
    (hA : ∀ x, ‖x‖ < r → JetAt 1 a (coeff J) x)
    (hp : ∀ x, ‖x‖ < r → JetAt 1 p (preError (coeff J) u) x) :
    ∃ e, ControlledImage s r a d p J u e := by
  have hj (x : TotalModel n m) (hx : ‖x‖ ≤ r) : JetAt 1 d u x :=
    fun j ht => hd x hx j (ht.trans (by decide))
  obtain ⟨e,he,src,cover,disp,lip⟩ := vertical_uniform_inverse hs hd₀ hr hu
    (fun x hx => (jet_one.mp (hj x hx)).1)
    (fun x hx => (jet_one.mp (hj x hx)).2.trans (by linarith))
  have src' (y : TotalModel n m) (hy : y ∈ e.target) : e.symm y ∈ ball 0 r :=
    src ▸ e.map_target hy
  have inside {z : TotalModel n m} (hz : z ∈ ball (0:TotalModel n m) r) : ‖z‖ < r := by
    rwa [mem_ball,dist_zero_right] at hz
  have smooth : ContDiff ℝ ∞ (corrected u) := contDiff_snd.sub hu
  have inv (x : TotalModel n m) (hx : x ∈ ball (0:TotalModel n m) r) :
      (verticalD (corrected u) x).IsInvertible := by
    rw [corrected_d hu]
    exact delta_inv hu (hd x (inside hx).le) hd₁
  have es (y : TotalModel n m) (hy : y ∈ e.target) : ContDiffAt ℝ ∞ e.symm y := by
    obtain ⟨g,hg,eg,sm,_⟩ :=
      local_push smooth.contDiffAt (inv _ (src' y hy)) (hJ _ (src' y hy)).1
    have eq := local_inverse_germ he eg (e.map_target hy) hg
    rw [← he,e.right_inv hy] at eq sm
    exact sm.congr_of_eventuallyEq eq
  have tr (x : TotalModel n m) (hx : x ∈ e.source) (v : Coord m) :
      transported J u e (e x) (verticalD (corrected u) x v) =
        verticalD (corrected u) x (J x v) := by
    have h := inv x (src ▸ hx)
    rw [corrected_d hu,delta] at h
    unfold transported
    rw [e.left_inv hx,corrected_d hu,delta,push_shift h]
  have output (y : TotalModel n m) (hy : y ∈ e.target) :
      ContDiffAt ℝ ∞ (transported J u e) y ∧
      (∀ v, transported J u e y (transported J u e y v) = -v) ∧
      (∀ v w, verticalNijenhuis (transported J u e) y v w = 0) ∧
      (frame (standard m) (transported J u e y)).IsInvertible ∧
      coeff (transported J u e) y = newCoeff (coeff J) u (e.symm y) ∧
      DifferentiableAt ℝ (newCoeff (coeff J) u) (e.symm y) ∧
      JetAt 1 (24 * (p + 4*d*a)) (newCoeff (coeff J) u) (e.symm y) := by
    let z := e.symm y
    have hz : z ∈ ball (0:TotalModel n m) r := src' y hy
    have hz' := inside hz
    obtain ⟨sm,sq,ni,fi⟩ := hJ z hz
    have jz := hA z hz'
    have dz := hd z hz'.le
    obtain ⟨_,_,sq',fi',inv',bd,eq,_⟩ := verticalBeltramiCorrection standard_square sq fi
      ((jet_one.mp jz).1.trans ha) (delta_small hu dz hd₁)
    have js : ContDiffAt ℝ ∞ (transported J u e) y := by
      obtain ⟨g,hg,eg,_,J',sm',heq⟩ :=
        local_push smooth.contDiffAt (inv z hz) sm
      have agree : transported J u e =ᶠ[𝓝 y] J' := by
        filter_upwards [e.open_target.mem_nhds hy,(e.symm.continuousAt hy).eventually heq]
          with t ht ht'
        apply ContinuousLinearMap.ext
        intro w
        obtain ⟨v,rfl⟩ := (inv _ (src' t ht)).surjective w
        have h₁ := tr _ (e.map_target ht) v
        have h₂ := ht' v
        rw [← he] at h₂
        rw [e.right_inv ht] at h₁ h₂
        exact h₁.trans h₂.symm
      rw [← he,show e z = y from e.right_inv hy] at sm'
      exact sm'.congr_of_eventuallyEq agree
    have hn : ∀ v w, verticalNijenhuis (transported J u e) y v w = 0 := by
      have hn' : ∀ᶠ t in 𝓝 z, ∀ v, transported J u e (over (corrected u) t)
          (verticalD (corrected u) t v) = verticalD (corrected u) t (J t v) := by
        rw [← he]
        filter_upwards [e.open_source.mem_nhds (e.map_target hy)] with t ht using tr t ht
      have eqy : over (corrected u) z = y := by rw [← he]; exact e.right_inv hy
      intro v w
      obtain ⟨v',rfl⟩ := (inv z hz).surjective v
      obtain ⟨w',rfl⟩ := (inv z hz).surjective w
      have nat := verticalNijenhuis_natural smooth.contDiffAt (sm.differentiableAt (by simp))
        ((show ContDiffAt ℝ ∞ (transported J u e) (over (corrected u) z) from
          eqy.symm ▸ js).differentiableAt (by simp)) hn' v' w'
      rw [eqy,ni,map_zero] at nat
      exact nat
    have j := newCoeff_first ((hJ.coefficient hz).1.differentiableAt (by simp)) hu jz dz
      (hp z hz') ha hd₁ inv' bd
    exact ⟨js,sq',hn,fi',eq,j⟩
  refine ⟨e,he,src,cover,disp,lip,es,?_,tr,?_,?_,?_⟩
  · intro y hy
    have hy' := e.right_inv hy
    rw [show e (e.symm y) = over (corrected u) (e.symm y) by rw [he]] at hy'
    simpa only [over] using congrArg Prod.fst hy'
  · intro y hy
    obtain ⟨sm,sq,ni,fi,_⟩ := output y hy
    exact ⟨sm,sq,ni,fi⟩
  · exact fun y hy => (output y hy).2.2.2.2.1
  · intro y hy
    have h : ‖fderiv ℝ e.symm y‖ ≤ 2 := by
      apply norm_fderiv_le_of_lip' ℝ zero_le_two
      filter_upwards [e.open_target.mem_nhds hy] with z hz using lip z hz y hy
    have g := (output y hy).2.2.2.2.2
    have bd := first_pull ((es y hy).differentiableAt (by simp)) g.1 g.2 (by norm_num) h
    rw [show 48 * (p + 4*d*a) = 24 * (p + 4*d*a) * 2 by ring]
    apply bd.congr
    filter_upwards [e.open_target.mem_nhds hy] with z hz
    exact (output z hz).2.2.2.2.1.symm

/-- One smoothed iteration on a fixed smaller ball. Both the coefficient
bounds and the radius hypotheses are stated in the current coordinates. -/
theorem verticalControlledStep :
    ∃ C : ℕ → ℝ, (∀ j, 1 ≤ C j) ∧
    ∀ n m : ℕ, ∃ D : ℝ, 0 ≤ D ∧
      ∀ (U : Set (TotalModel n m)) (R : ℝ), IsOpen U → closedBall 0 R ⊆ U →
      ∀ J : Field n m, IntegrableField J U →
      ∀ (s r b : ℝ), 0 ≤ s → 1/2 ≤ r → r < b → b ≤ 1 →
      ∀ (k : ℕ) (h : ℝ), 0 < h → b + k*h < R →
      ∀ (a H : ℝ), 0 ≤ a → a ≤ 1 → 0 ≤ H →
      (∀ x ∈ closedBall (0:TotalModel n m) R, JetAt 1 a (coeff J) x) →
      (∀ x ∈ closedBall (0:TotalModel n m) R, JetAt (k+1) H (coeff J) x) →
      let d := rate C r b m 2 * (smoothingCost h D k * a)
      let p := firstCost C m k r b h D a H
      d ≤ 1/4 → s+d < r →
      ∃ B u v e, SmoothedCorrection C D k r b R h a H (coeff J) B u v ∧
        ControlledImage s r a d p J u e := by
  obtain ⟨C,hC,h⟩ := verticalSmoothedCorrection
  refine ⟨C,hC,?_⟩
  intro n m
  obtain ⟨D,hD,step⟩ := h n m
  refine ⟨D,hD,?_⟩
  intro U R ho hk J hJ s r b hs hr hb hb₁ k h hh hg a H ha₀ ha₁ hH sm hi d p hd hsd
  have hA : ContDiffOn ℝ ∞ (coeff J) U :=
    ho.contDiffOn_iff.mpr fun _ hx => (hJ.coefficient hx).1
  have hB : CoefficientBounds k R a H (coeff J) :=
    ⟨sm,hi,fun _ hx => (hJ.coefficient (hk hx)).2.1,
      fun _ hx => (hJ.coefficient (hk hx)).2.2⟩
  obtain ⟨B,u,v,app,_⟩ :=
    step U R ho hk _ hA r b hr hb hb₁ k h hh hg a H ha₀ hH hB
  have sub : ball (0:TotalModel n m) r ⊆ closedBall 0 R :=
    (ball_subset_closedBall.trans (closedBall_subset_closedBall (by
      have := mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hh.le
      linarith)))
  have h₀ : 0 ≤ d := mul_nonneg (rate_nonneg hC (by linarith) hb m 2)
    (mul_nonneg (cost_nonneg hh hD k) ha₀)
  obtain ⟨e,image⟩ := controlled_image hs h₀ hsd hd ha₁
    (J := J) (fun y hy => hJ y (hk (sub hy))) app.vector.smooth
    (app.gain 1 a ha₀ sm) (fun y hy => sm y
      (sub (by rwa [mem_ball,dist_zero_right]))) app.residual
  exact ⟨B,u,v,e,app,image⟩


end NzLean.HolomorphicConnections.RealBundleTransport.Beltrami
