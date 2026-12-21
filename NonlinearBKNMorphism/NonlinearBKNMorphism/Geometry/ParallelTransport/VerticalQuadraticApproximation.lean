import NonlinearBKNMorphism.Geometry.ParallelTransport.VerticalVectorApprox

/-! # A quadratic approximation to the vertical Beltrami equation

Starting in an arbitrary real chart we choose a standard center and a
dilation. The first coordinate change is defined on the full inner ball,
with a local inverse at each point. Its transformed tensor has a graph
quadratically small in the original C¹ bound. No adapted chart is assumed.
-/

noncomputable section
open Complex Set Filter Metric ContinuousLinearMap
open scoped Topology ContDiff Manifold

namespace NzLean.HolomorphicConnections.RealBundleTransport.Beltrami

variable {n m : ℕ} {r b ε : ℝ} {C : ℕ → ℝ}
    {J : Field n m} {U : Set (TotalModel n m)} {p : TotalModel n m}

def quadraticRate (C : ℕ → ℝ) (r b : ℝ) (m : ℕ) :=
  4 * (m * rate C r b m 0 + rate C r b m 1)

def coeff (J : Field n m) : Field n m := fun x => graph (standard m) (J x)

/-- The local coordinate change and the new tensor over its image. -/
def ImprovesAt (C : ℕ → ℝ) (r b ε : ℝ) (J : Field n m)
    (u : TotalModel n m → Coord m) (x : TotalModel n m) : Prop :=
  let φ := fun z => z.2 - u z
  let y := over φ x
  ∃ e : OpenPartialHomeomorph (TotalModel n m) (TotalModel n m),
    x ∈ e.source ∧ (⇑e = over φ) ∧ ContDiffAt ℝ ∞ e.symm y ∧
    ∃ J' : Field n m, ContDiffAt ℝ ∞ J' y ∧
      (∀ᶠ q in 𝓝 x, ∀ v, J' (over φ q) (verticalD φ q v) =
        verticalD φ q (J q v)) ∧
      (∀ v, J' y (J' y v) = -v) ∧ (∀ v w, verticalNijenhuis J' y v w = 0) ∧
      (frame (standard m) (J' y)).IsInvertible ∧
      Compatible (standard m) (coeff J') y ∧
      ‖coeff J' y‖ ≤ quadraticRate C r b m * ε ^ 2

private theorem small_C1 (hj : StandardGraph J 1 ε) {x : TotalModel n m} (hx : ‖x‖ ≤ 1) :
    ‖coeff J x‖ ≤ ε ∧ ‖fderiv ℝ (coeff J) x‖ ≤ ε := by
  unfold coeff
  have ht := (hj.2.1.2 x hx).2.2.1
  exact ⟨by simpa only [norm_iteratedFDeriv_zero] using (ht 0 (Nat.zero_le _)).le,
    by simpa only [norm_iteratedFDeriv_one] using (ht 1 le_rfl).le⟩

theorem improve_standard (hC : ∀ k, 1 ≤ C k) (hr : 1/2 ≤ r) (hb : r < b) (hu : b < 1)
    (he : 0 < ε) (h₁ : ε ≤ 1) (h₂ : 2 * (rate C r b m 1 * ε) ≤ 1/2)
    (hj : StandardGraph J 1 ε) {u : TotalModel n m → Coord m}
    {v : Fin m → TotalModel n m → Coord m} (hv : VectorApprox C r b (coeff J) u v)
    {x : TotalModel n m} (hx : ‖x‖ ≤ r) :
    ImprovesAt C r b ε J u x := by
  have hx₁ := hx.trans (hb.trans hu).le
  obtain ⟨sm,sq,ni,inv,_⟩ := hj.2.2 x hx₁
  have ha := (small_C1 hj hx₁).1
  have hlow : ‖coeff J x + antiPart (standard m) (-verticalD u x)‖ ≤
      m * (rate C r b m 0 * (2 * ε * ε)) := by
    apply hv.quadratic hC (by linarith) hb he.le he.le _ hx
    intro y hy
    have hy₁ := hy.trans hu.le
    obtain ⟨sy,ay,_,cy,_⟩ := hj.2.1.2 y hy₁
    exact ⟨sy.differentiableAt (by simp),ay,(small_C1 hj hy₁).1,(small_C1 hj hy₁).2,cy⟩
  have hD : ‖-verticalD u x‖ ≤ rate C r b m 1 * ε := by
    rw [norm_neg]
    refine (norm_verticalD _ _).trans ?_
    have ha' (y : TotalModel n m) (hy : ‖y‖ ≤ b) : JetAt 1 ε (coeff J) y :=
      fun t ht => ((hj.2.1.2 y (hy.trans hu.le)).2.2.1 t ht).le
    simpa only [norm_iteratedFDeriv_one] using hv.potential 1 ε he.le ha' x hx 1 le_rfl
  have hpart : (1 + ‖standard m‖ ^ 2) * ‖-verticalD u x‖ ≤ 2 * (rate C r b m 1 * ε) := by
    have hn : 1 + ‖standard m‖ ^ 2 ≤ 2 := by
      have := pow_le_pow_left₀ (norm_nonneg _) (standard_norm m) 2
      linarith
    exact mul_le_mul hn hD (norm_nonneg _) zero_le_two
  have hhol : ‖holPart (standard m) (-verticalD u x)‖ ≤ 2 * (rate C r b m 1 * ε) :=
    (le_add_of_nonneg_right (norm_nonneg _)).trans ((parts_bound _ _).trans hpart)
  have change := verticalBeltramiStep standard_square sm sq ni inv (ha.trans h₁)
    (contDiffAt_snd.sub hv.smooth.contDiffAt)
    (vertical_minus (hv.smooth.differentiable (by simp) x)) (hpart.trans h₂)
  obtain ⟨e,mem,eq,si,J',sm',tr,sq',ni',inv',comp',_,_,_,bd⟩ := change
  refine ⟨e,mem,eq,si,J',sm',tr,sq',ni',inv',comp',bd.trans ?_⟩
  calc
    _ ≤ 2 * (m * (rate C r b m 0 * (2 * ε * ε)) + 2 * (rate C r b m 1 * ε) * ε) :=
      mul_le_mul_of_nonneg_left (add_le_add hlow
        (mul_le_mul hhol ha (norm_nonneg _) ((norm_nonneg _).trans hhol))) zero_le_two
    _ = _ := by unfold quadraticRate; ring

/-- Uniform bounds, one change on the entire ball, and a smooth
local inverse at each point. The normalized initial graph and the
vector homotopy include the real base parameters. -/
theorem verticalQuadraticApproximation :
    ∃ C : ℕ → ℝ, (∀ k, 1 ≤ C k) ∧
    ∀ (n m : ℕ) (U : Set (TotalModel n m)), IsOpen U → ∀ p ∈ U,
    ∀ J : Field n m, ContDiffOn ℝ ∞ J U → (∀ q ∈ U, ∀ v, J q (J q v) = -v) →
      (∀ q ∈ U, ∀ v w, verticalNijenhuis J q v w = 0) →
    ∀ (r b : ℝ), 1/2 ≤ r → r < b → b < 1 → ∀ δ : ℝ, 0 < δ →
    ∃ (e : FiberEquiv m) (s ε : ℝ),
      0 < s ∧ 0 < ε ∧ ε < δ ∧ (∀ v, e (J p v) = I • e v) ∧
      (∀ x : TotalModel n m, ‖x‖ ≤ 1 → p + s • act e.symm x ∈ U) ∧
      let J₀ := fun x => rotate e J (act e p + s • x)
      StandardGraph J₀ 1 ε ∧
      ∃ u v, VectorApprox C r b (coeff J₀) u v ∧
        ∀ x, ‖x‖ ≤ r → ImprovesAt C r b ε J₀ u x := by
  obtain ⟨C,hC,H⟩ := verticalVectorApprox
  refine ⟨C,hC,?_⟩
  intro n m U ho p hp J hJ hs hn r b hr hb hu δ hδ
  let R := rate C r b m 1
  have hR := rate_nonneg hC (show 0 ≤ r by linarith) hb m 1
  have hR₁ : 0 < 4 * (R+1) := by unfold R; positivity
  obtain ⟨ε,he,hle⟩ := exists_between
    (show 0 < min δ (min 1 (4 * (R+1))⁻¹) from
      lt_min hδ (lt_min zero_lt_one (inv_pos.mpr hR₁)))
  obtain ⟨heδ,he₁,he₂⟩ := (show ε < δ ∧ ε < 1 ∧ ε < (4 * (R+1))⁻¹ by
    simpa only [lt_min_iff] using hle)
  have hd : 2 * (rate C r b m 1 * ε) ≤ 1/2 := by
    have hmul : ε * (4 * (R+1)) < 1 := (lt_div_iff₀ hR₁).mp (by rwa [one_div])
    unfold R at hmul
    linarith
  obtain ⟨e,s,hpos,heq,sub,h₀⟩ := verticalStandardCoordinates ho hp hJ hs hn 1 he
  let J₀ := fun x => rotate e J (act e p + s • x)
  have sm : ContDiffOn ℝ ∞ (coeff J₀) (ball 0 1) := by
    apply isOpen_ball.contDiffOn_iff.mpr
    intro x hx
    rw [mem_ball,dist_zero_right] at hx
    exact (h₀.2.1.2 x hx.le).1
  obtain ⟨u,v,hv⟩ := H r b hr hb hu.le n m _ isOpen_ball (closedBall_subset_ball hu) _ sm
  exact ⟨e,s,ε,hpos,he,heδ,heq,sub,h₀,u,v,hv,
    fun _ hx => improve_standard hC hr hb hu he he₁.le hd h₀ hv hx⟩


end NzLean.HolomorphicConnections.RealBundleTransport.Beltrami
