import NonlinearBKNMorphism.Geometry.ParallelTransport.VerticalCoefficientJets

/-! # Smoothed correction of the vertical antiholomorphic derivative

The low C¹ error consists of a high-order smoothing error and a quadratic
term at cost 1/h. The estimates on the correction itself apply to every
higher derivative simultaneously and cost at most one power of 1/h.
-/

noncomputable section
open Complex Set Metric Filter ContinuousLinearMap MeasureTheory
open scoped ContDiff Topology
open NzLean.HolomorphicConnections.FiberHomotopy
open NzLean.HolomorphicConnections.FiberSmoothing

namespace NzLean.HolomorphicConnections.RealBundleTransport.Beltrami

variable {n m : ℕ} {k : ℕ} {r b R a H h D : ℝ} {C : ℕ → ℝ}
    {A B : Field n m} {U : Set (TotalModel n m)}
    {u : TotalModel n m → Coord m} {v : Fin m → TotalModel n m → Coord m}

def firstCost (C : ℕ → ℝ) (m k : ℕ) (r b h D a H : ℝ) :=
  m * (h^k * H + rate C r b m 1 * (smoothingCost h D k * (2 * a * a)))

/-- Input hypotheses evaluated on the same closed outer ball. -/
structure CoefficientBounds (k : ℕ) (R a H : ℝ) (A : Field n m) : Prop where
  small : ∀ x ∈ closedBall (0:TotalModel n m) R, JetAt 1 a A x
  high : ∀ x ∈ closedBall (0:TotalModel n m) R, JetAt (k+1) H A x
  anti : ∀ x ∈ closedBall (0:TotalModel n m) R, ∀ w, A x (I • w) = -(I • A x w)
  comp : ∀ x ∈ closedBall (0:TotalModel n m) R, Compatible (standard m) A x

structure SmoothedCorrection (C : ℕ → ℝ) (D : ℝ) (k : ℕ) (r b R h a H : ℝ)
    (A B : Field n m) (u : TotalModel n m → Coord m)
    (v : Fin m → TotalModel n m → Coord m) : Prop where
  smooth : ContDiff ℝ ∞ B
  vector : VectorApprox C r b B u v
  approx : ∀ x, ‖x‖ ≤ b → JetAt 1 (h^k * H) (A-B) x
  residual : ∀ x, ‖x‖ < r → JetAt 1 (firstCost C m k r b h D a H) (preError A u) x
  same : ∀ j M, 0 ≤ M → (∀ y ∈ closedBall (0:TotalModel n m) R, JetAt j M A y) →
    ∀ x, ‖x‖ ≤ r → JetAt j (rate C r b m j * ((1+2^k)*M)) u x
  gain : ∀ j M, 0 ≤ M → (∀ y ∈ closedBall (0:TotalModel n m) R, JetAt j M A y) →
    ∀ x, ‖x‖ ≤ r → JetAt (j+1) (rate C r b m (j+1) * (smoothingCost h D k * M)) u x

theorem make_smoothed_correction {κ χ : TotalModel n m → ℝ}
    {μ : Measure (TotalModel n m)}
    (hm : LocalSmoothing μ κ χ h D k (closedBall 0 R) U)
    (ho : IsOpen U) (hK : closedBall 0 R ⊆ U) (ha : ContDiffOn ℝ ∞ A U)
    (hC : ∀ j, 1 ≤ C j) (hD : 0 ≤ D) (hh : 0 < h)
    (hr : 0 ≤ r) (hb : r < b) (hg : b + k*h < R)
    (ha₀ : 0 ≤ a) (hH : 0 ≤ H) (bound : CoefficientBounds k R a H A)
    (hv : VectorApprox C r b (localS μ κ χ k A) u v) :
    SmoothedCorrection C D k r b R h a H A (localS μ κ χ k A) u v := by
  let B := localS μ κ χ k A
  have sm := hm.smooth A ha
  have est (x : TotalModel n m) (hx : ‖x‖ ≤ b) : SmoothBounds h D k A B x :=
    hm.estimates A ha x (local_ball hg hx)
  have h₀ (x : TotalModel n m) (hx : ‖x‖ ≤ b) : JetAt 1 (h^k * H) (A-B) x := by
    intro i hi
    exact (est x hx).error i H hH
      (fun y hy => bound.high y (local_ball hg hx hy) (k+i) (Nat.add_le_add_left hi k))
  have c₀ := cost_nonneg hh hD k
  refine ⟨sm,hv,h₀,?_,?_,?_⟩
  · intro x hx
    have hG (l i j : Fin m) (y : TotalModel n m) (hy : ‖y‖ ≤ b) :
        Jet 1 (smoothingCost h D k * (2*a*a)) (curl (box n m) (entry B l) i j) y :=
      curl_regularized_bound hm ho hK ha hh hD hg ha₀
        (fun z hz => ⟨bound.small z hz,bound.comp z hz⟩) l i j hy
    have hV := hv.error 1 _ (by positivity : 0 ≤ smoothingCost h D k * (2*a*a)) hG
    have hm' := rate_nonneg hC hr hb m 1
    have hx' : x ∈ ball (0:TotalModel n m) R := by
      rw [mem_ball,dist_zero_right]
      have := mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hh.le
      linarith
    have anti : ∀ᶠ y in 𝓝 x, ∀ w, A y (I • w) = -(I • A y w) := by
      filter_upwards [isOpen_ball.mem_nhds hx'] with y hy using bound.anti y (ball_subset_closedBall hy)
    have d := (ha.contDiffAt (ho.mem_nhds (hK (ball_subset_closedBall hx')))).differentiableAt (by simp)
    exact preError_jet hv hx d (sm.differentiable (by simp) x) anti
      (by positivity) (N := rate C r b m 1 * (smoothingCost h D k * (2*a*a)))
      (by positivity) (h₀ x (hx.trans hb).le) (fun i => hV i x (hx.trans hb).le)
  · intro j M hM hA
    refine hv.potential j ((1+2^k)*M) (by positivity) ?_
    intro y hy i hi
    exact (est y hy).same i M hM (fun z hz => hA z (local_ball hg hy hz) i hi)
  · intro j M hM hA
    refine hv.potential (j+1) (smoothingCost h D k * M) (by positivity) ?_
    intro y hy
    exact smooth_more hh hD hM (est y hy) (fun z hz => hA z (local_ball hg hy hz))

/-- Universal homotopy constants, and a kernel cost depending only on
the model, suffice for a smoothed correction at every admissible scale. -/
theorem verticalSmoothedCorrection :
    ∃ C : ℕ → ℝ, (∀ j, 1 ≤ C j) ∧
    ∀ n m : ℕ, ∃ D : ℝ, 0 ≤ D ∧
      ∀ (U : Set (TotalModel n m)) (R : ℝ), IsOpen U → closedBall 0 R ⊆ U →
      ∀ A : Field n m, ContDiffOn ℝ ∞ A U →
      ∀ (r b : ℝ), 1/2 ≤ r → r < b → b ≤ 1 →
      ∀ (k : ℕ) (h : ℝ), 0 < h → b + k*h < R →
      ∀ (a H : ℝ), 0 ≤ a → 0 ≤ H → CoefficientBounds k R a H A →
      ∃ B u v, SmoothedCorrection C D k r b R h a H A B u v ∧
        ∃ κ χ : TotalModel n m → ℝ, ContDiff ℝ ∞ χ ∧
          (∀ y, χ y ∈ Icc 0 1) ∧ HasCompactSupport χ ∧ tsupport χ ⊆ U ∧
          (∀ x ∈ closedBall (0:TotalModel n m) R, χ =ᶠ[𝓝 x] (fun _ => 1)) ∧
          Kernel Measure.addHaar h D κ ∧
          LocalSmoothing Measure.addHaar κ χ h D k (closedBall 0 R) U ∧
          B = localS Measure.addHaar κ χ k A := by
  obtain ⟨C,hC,hom⟩ := verticalVectorApprox
  refine ⟨C,hC,?_⟩
  intro n m
  let μ : Measure (TotalModel n m) := Measure.addHaar
  obtain ⟨D,hD,sm⟩ := fiberLocalSmoothing μ
  refine ⟨D,hD,?_⟩
  intro U R ho hK A ha r b hr hb h₁ k h hh hg a H ha₀ hH bound
  obtain ⟨χ,smχ,bχ,cχ,sχ,eχ,_,hχ⟩ := sm _ _ (isCompact_closedBall _ _) ho hK
  obtain ⟨κ,hκ,hk⟩ := hχ h hh
  obtain ⟨u,v,hv⟩ := hom r b hr hb h₁ n m univ isOpen_univ (subset_univ _)
    (localS μ κ χ k A) ((hk k).smooth A ha).contDiffOn
  exact ⟨_,u,v,make_smoothed_correction (hk k) ho hK ha hC hD hh
    (by linarith) hb hg ha₀ hH bound hv,κ,χ,smχ,bχ,cχ,sχ,eχ,hκ,hk k,rfl⟩


end NzLean.HolomorphicConnections.RealBundleTransport.Beltrami
