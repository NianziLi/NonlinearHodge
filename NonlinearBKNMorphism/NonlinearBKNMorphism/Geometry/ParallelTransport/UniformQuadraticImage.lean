import NonlinearBKNMorphism.Geometry.ParallelTransport.UniformVerticalInverse

/-! # One smooth transformed tensor on a common image -/

noncomputable section

open Set Filter Metric
open scoped ContDiff Topology

namespace NzLean.HolomorphicConnections.RealBundleTransport.Beltrami

variable {n m : ℕ} {s d r b ε : ℝ} {C : ℕ → ℝ} {J : Field n m}
    {u : TotalModel n m → Coord m}

def transported (J : Field n m) (u : TotalModel n m → Coord m)
    (e : OpenPartialHomeomorph (TotalModel n m) (TotalModel n m)) : Field n m :=
  fun y => push (-verticalD u (e.symm y)) (J (e.symm y))

private theorem inv_at (hu : ContDiff ℝ ∞ u)
    (hl : ∀ x, ‖x‖ ≤ r → ‖fderiv ℝ u x‖ ≤ 1/2)
    {x : TotalModel n m} (hx : ‖x‖ ≤ r) :
    (verticalD (corrected u) x).IsInvertible := by
  have hi := (shift_inverse (D := -verticalD u x)
    (by rw [norm_neg]; exact (norm_verticalD _ _).trans (hl _ hx))).1
  unfold corrected
  rw [vertical_minus (hu.differentiable (by simp) x)]
  exact hi

private theorem agree_near (hu : ContDiff ℝ ∞ u)
    (hl : ∀ x, ‖x‖ ≤ r → ‖fderiv ℝ u x‖ ≤ 1/2)
    {e : OpenPartialHomeomorph (TotalModel n m) (TotalModel n m)}
    (he : ⇑e = over (corrected u)) (hs : e.source = ball 0 r)
    {y : TotalModel n m} (hy : y ∈ e.target)
    {J' : Field n m}
    (hj : ∀ᶠ q in 𝓝 (e.symm y), ∀ v,
      J' (over (corrected u) q) (verticalD (corrected u) q v) =
      verticalD (corrected u) q (J q v)) :
    transported J u e =ᶠ[𝓝 y] J' := by
  filter_upwards [e.open_target.mem_nhds hy,(e.symm.continuousAt hy).eventually hj] with z hz hz'
  have hq := e.map_target hz
  rw [hs,mem_ball,dist_zero_right] at hq
  have hh := inv_at hu hl hq.le
  have eq : over (corrected u) (e.symm z) = z := by rw [← he,e.right_inv hz]
  have hd : verticalD (corrected u) (e.symm z) = shift (-verticalD u (e.symm z)) :=
    vertical_minus (hu.differentiable (by simp) _)
  apply ContinuousLinearMap.ext
  intro v
  obtain ⟨w,rfl⟩ := hh.surjective v
  have h := hz' w
  rw [eq] at h
  rw [hd] at hh
  unfold transported
  rw [h,hd,push_shift hh]

/-- The transformed field is a single smooth integrable tensor over the
whole image. Each local conjugated tensor agrees with it as a germ. -/
structure ImageData (C : ℕ → ℝ) (s d r b ε : ℝ) (J : Field n m)
    (u : TotalModel n m → Coord m)
    (e : OpenPartialHomeomorph (TotalModel n m) (TotalModel n m)) (J' : Field n m) : Prop where
  forward : ⇑e = over (corrected u)
  source : e.source = ball 0 r
  covered : closedBall 0 s ⊆ e.target
  displacement : ∀ y ∈ e.target, ‖e.symm y - y‖ ≤ d
  inverseLip : ∀ y ∈ e.target, ∀ z ∈ e.target, ‖e.symm y - e.symm z‖ ≤ 2 * ‖y-z‖
  inverseSmooth : ∀ y ∈ e.target, ContDiffAt ℝ ∞ e.symm y
  inverseBase : ∀ y ∈ e.target, (e.symm y).1 = y.1
  smooth : ∀ y ∈ e.target, ContDiffAt ℝ ∞ J' y
  change : ∀ x ∈ e.source, ∀ v,
    J' (e x) (verticalD (corrected u) x v) = verticalD (corrected u) x (J x v)
  square : ∀ y ∈ e.target, ∀ v, J' y (J' y v) = -v
  integrable : ∀ y ∈ e.target, ∀ v w, verticalNijenhuis J' y v w = 0
  invertible : ∀ y ∈ e.target, (frame (standard m) (J' y)).IsInvertible
  compatible : ∀ y ∈ e.target, Compatible (standard m) (coeff J') y
  bound : ∀ y ∈ e.target, ‖coeff J' y‖ ≤ quadraticRate C r b m * ε ^ 2

theorem uniform_image (hs : 0 ≤ s) (hd : 0 ≤ d) (hr : s+d < r)
    (hu : ContDiff ℝ ∞ u) (hb : ∀ x, ‖x‖ ≤ r → ‖u x‖ ≤ d)
    (hl : ∀ x, ‖x‖ ≤ r → ‖fderiv ℝ u x‖ ≤ 1/2)
    (hi : ∀ x, ‖x‖ ≤ r → ImprovesAt C r b ε J u x) :
    ∃ e J', ImageData C s d r b ε J u e J' := by
  obtain ⟨e,he,src,cov,ds,lip⟩ := vertical_uniform_inverse hs hd hr hu hb hl
  let J' := transported J u e
  have at_image (y : TotalModel n m) (hy : y ∈ e.target) :
      ContDiffAt ℝ ∞ e.symm y ∧ ContDiffAt ℝ ∞ J' y ∧
      (∀ v, J' y (J' y v) = -v) ∧ (∀ v w, verticalNijenhuis J' y v w = 0) ∧
      (frame (standard m) (J' y)).IsInvertible ∧
      ‖coeff J' y‖ ≤ quadraticRate C r b m * ε ^ 2 := by
    let x := e.symm y
    have hx : x ∈ e.source := e.map_target hy
    have hx' := hx
    rw [src,mem_ball,dist_zero_right] at hx'
    obtain ⟨g,hg,hg',hs',J'',sm,tr,sq,ni,inv,_,bd⟩ := hi x hx'.le
    have eq : over (corrected u) x = y := by rw [← he,e.right_inv hy]
    have germ : J' =ᶠ[𝓝 y] J'' := agree_near hu hl he src hy tr
    have gi : ⇑e.symm =ᶠ[𝓝 y] ⇑g.symm := by
      have tmp := local_inverse_germ he (show ⇑g = over (corrected u) from hg') hx hg
      rwa [eq] at tmp
    change ContDiffAt ℝ ∞ g.symm (over (corrected u) x) at hs'
    change ContDiffAt ℝ ∞ J'' (over (corrected u) x) at sm
    change ∀ v, J'' (over (corrected u) x) (J'' (over (corrected u) x) v) = -v at sq
    change ∀ v w, verticalNijenhuis J'' (over (corrected u) x) v w = 0 at ni
    change (frame (standard m) (J'' (over (corrected u) x))).IsInvertible at inv
    change ‖coeff J'' (over (corrected u) x)‖ ≤ _ at bd
    rw [eq] at hs' sm sq ni inv bd
    refine ⟨hs'.congr_of_eventuallyEq gi,sm.congr_of_eventuallyEq germ,?_,?_,?_,?_⟩
    · rwa [germ.eq_of_nhds]
    · intro v w
      unfold verticalNijenhuis
      rw [germ.eq_of_nhds,germ.fderiv_eq]
      exact ni v w
    · rwa [germ.eq_of_nhds]
    · unfold coeff
      rw [germ.eq_of_nhds]
      exact bd
  refine ⟨e,J',he,src,cov,ds,lip,fun y hy => (at_image y hy).1,?_,
    fun y hy => (at_image y hy).2.1,?_,fun y hy => (at_image y hy).2.2.1,
    fun y hy => (at_image y hy).2.2.2.1,fun y hy => (at_image y hy).2.2.2.2.1,
    ?_,fun y hy => (at_image y hy).2.2.2.2.2⟩
  · intro y hy
    have h := e.right_inv hy
    rw [show e (e.symm y) = over (corrected u) (e.symm y) by rw [he]] at h
    simpa only [over] using congrArg Prod.fst h
  · intro x hx v
    have h := hx
    rw [src,mem_ball,dist_zero_right] at h
    have hd' : verticalD (corrected u) x = shift (-verticalD u x) :=
      vertical_minus (hu.differentiable (by simp) _)
    have hv := inv_at hu hl h.le
    rw [hd'] at hv
    unfold J' transported
    rw [e.left_inv hx,hd',push_shift hv]
  · intro y hy
    obtain ⟨_,sm,sq,ni,inv,_⟩ := at_image y hy
    exact (compatible_iff standard_square sm sq inv).mpr ni

theorem uniformQuadraticImage :
    ∃ C : ℕ → ℝ, (∀ k, 1 ≤ C k) ∧
    ∀ (n m : ℕ) (U : Set (TotalModel n m)), IsOpen U → ∀ p ∈ U,
    ∀ J : Field n m, ContDiffOn ℝ ∞ J U → (∀ q ∈ U, ∀ v, J q (J q v) = -v) →
      (∀ q ∈ U, ∀ v w, verticalNijenhuis J q v w = 0) →
    ∀ (s r b : ℝ), 1/2 ≤ s → s < r → r < b → b < 1 → ∀ δ : ℝ, 0 < δ →
    ∃ (a : FiberEquiv m) (t ε : ℝ),
      0 < t ∧ 0 < ε ∧ ε < δ ∧ (∀ v, a (J p v) = Complex.I • a v) ∧
      (∀ x : TotalModel n m, ‖x‖ ≤ 1 → p + t • act a.symm x ∈ U) ∧
      let J₀ := fun x => rotate a J (act a p + t • x)
      let d := rate C r b m 1 * ε
      StandardGraph J₀ 1 ε ∧ s+d < r ∧
      ∃ u v e J', VectorApprox C r b (coeff J₀) u v ∧ ImageData C s d r b ε J₀ u e J' := by
  obtain ⟨C,hC,h⟩ := verticalQuadraticApproximation
  refine ⟨C,hC,?_⟩
  intro n m U ho p hp J hJ hj hn s r b hs hr hb ht δ hδ
  have hR := rate_nonneg hC (show 0 ≤ r by linarith) hb m 1
  have hR₁ := add_pos_of_nonneg_of_pos hR zero_lt_one
  have hpos := div_pos (sub_pos.mpr hr) hR₁
  obtain ⟨a,t,ε,h₁,h₂,h₃,he,sub,graph₀,u,v,hv,hi⟩ :=
    h n m U ho p hp J hJ hj hn r b (hs.trans hr.le) hb ht _ (lt_min hδ hpos)
  obtain ⟨h₃',hd⟩ := lt_min_iff.mp h₃
  have hsmall := (lt_div_iff₀ hR₁).mp hd
  let d := rate C r b m 1 * ε
  have hd₀ : 0 ≤ d := mul_nonneg hR h₂.le
  have hd₁ : s+d < r := by unfold d; linarith
  have hd₂ : d ≤ 1/2 := by linarith
  let J₀ := fun x => rotate a J (act a p + t • x)
  have ha (x : TotalModel n m) (hx : ‖x‖ ≤ b) : JetAt 1 ε (coeff J₀) x :=
    fun k hk => ((graph₀.2.1.2 x (hx.trans ht.le)).2.2.1 k hk).le
  have hb₁ (x : TotalModel n m) (hx : ‖x‖ ≤ r) : JetAt 1 d u x :=
    hv.potential 1 ε h₂.le ha x hx
  have hb₂ (x : TotalModel n m) (hx : ‖x‖ ≤ r) : ‖u x‖ ≤ d := by
    simpa only [norm_iteratedFDeriv_zero] using hb₁ x hx 0 (Nat.zero_le _)
  have hb₃ (x : TotalModel n m) (hx : ‖x‖ ≤ r) : ‖fderiv ℝ u x‖ ≤ 1/2 := by
    refine le_trans ?_ hd₂
    simpa only [norm_iteratedFDeriv_one] using hb₁ x hx 1 le_rfl
  obtain ⟨e,J',him⟩ := uniform_image (by linarith : 0 ≤ s) hd₀ hd₁ hv.smooth hb₂ hb₃ hi
  exact ⟨a,t,ε,h₁,h₂,h₃',he,sub,graph₀,hd₁,u,v,e,J',hv,him⟩


end NzLean.HolomorphicConnections.RealBundleTransport.Beltrami
