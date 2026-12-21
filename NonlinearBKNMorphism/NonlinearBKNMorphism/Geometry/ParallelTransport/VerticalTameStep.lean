import NonlinearBKNMorphism.Geometry.ParallelTransport.VerticalTameDerivatives

/-! # Simultaneous low and high derivative bounds on a common image

The smoothing order k fixes the gain in the low norm. The high estimate
works independently at every order j+1 ≥ 2 for the same change of
coordinates. Its dependence on the corresponding old norm is affine.
-/

noncomputable section
open Set Metric Filter
open scoped ContDiff Topology

namespace NzLean.HolomorphicConnections.RealBundleTransport.Beltrami

def interiorCost (j : ℕ) (s r d M N : ℝ) :=
  1 + ((j:ℝ)^2 / (r-(s+d)))^j + M + N

theorem interior_scale {j : ℕ} {s r d M N : ℝ} (hj : 0 < j) (hr : s+d < r)
    (hm : 0 ≤ M) (hn : 0 ≤ N) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ (j:ℝ)^2*t + (s+d) ≤ r ∧
      M ≤ 1/t^j ∧ N ≤ 1/t^j ∧ interiorCost j s r d M N = 1/t^j := by
  let q := (j:ℝ)^2/(r-(s+d))
  let B := interiorCost j s r d M N
  have hr' := sub_pos.mpr hr
  have hq : 0 ≤ q := by unfold q; positivity
  have h := pow_nonneg hq j
  have eb : B = 1 + q^j + M + N := rfl
  have hb : 1 ≤ B := by linarith
  have hb' : 0 < B := by linarith
  have hv : B⁻¹ ∈ Icc ((0:ℝ)^j) (1^j) := by
    rw [zero_pow hj.ne',one_pow]
    exact ⟨by positivity,inv_le_one_of_one_le₀ hb⟩
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc zero_le_one
    (show ContinuousOn (fun z : ℝ => z^j) (Icc 0 1) by fun_prop) hv
  change t^j = B⁻¹ at he
  have ht' : 0 < t := ht.1.lt_of_ne (by
    intro h
    rw [←h,zero_pow hj.ne'] at he
    exact (inv_pos.mpr hb').ne he)
  have htq : q*t ≤ 1 := by
    apply (pow_le_pow_iff_left₀ (mul_nonneg hq ht'.le) zero_le_one hj.ne').mp
    rw [one_pow,mul_pow,he,← div_eq_mul_inv]
    exact (div_le_one hb').mpr (by linarith)
  have hb'' : 1/t^j = B := by rw [he,one_div,inv_inv]
  refine ⟨t,ht',ht.2,?_,?_,?_,hb''.symm⟩
  · unfold q at htq
    rw [div_mul_eq_mul_div] at htq
    exact le_sub_iff_add_le.mp ((div_le_one hr').mp htq)
  · rw [hb'']; linarith
  · rw [hb'']; linarith

def highCost (C : ℕ → ℝ) (m k j : ℕ) (s r b h D d M : ℝ) :=
  interiorCost j s r d M (rate C r b m (j+2) * (smoothingCost h D k * M))

set_option maxHeartbeats 2400000

theorem verticalTameStep :
    ∃ C : ℕ → ℝ, (∀ j, 1 ≤ C j) ∧
    ∀ n m : ℕ, ∃ (D : ℝ) (P : ℕ → ℝ), 0 ≤ D ∧ (∀ j, 1 ≤ P j) ∧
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
        ControlledImage s r a d p J u e ∧
        ∀ j : ℕ, 0 < j → ∀ M : ℝ, 0 ≤ M →
        (∀ x ∈ closedBall (0:TotalModel n m) R, JetAt (j+1) M (coeff J) x) →
        ∀ x ∈ closedBall 0 s,
          JetAt (j+1) (P j * highCost C m k j s r b h D d M)
            (coeff (transported J u e)) x := by
  obtain ⟨C,hC,h⟩ := verticalControlledStep
  refine ⟨C,hC,?_⟩
  intro n m
  obtain ⟨D,hD,step⟩ := h n m
  choose P hP HP using vertical_at_scale n m
  refine ⟨D,P,hD,hP,?_⟩
  intro U R ho hk J hJ s r b hs hr hb hb₁ k h hh hg a H ha₀ ha₁ hH sm hi d p hd hsd
  obtain ⟨B,u,v,e,app,img⟩ :=
    step U R ho hk J hJ s r b hs hr hb hb₁ k h hh hg a H ha₀ ha₁ hH sm hi hd hsd
  refine ⟨B,u,v,e,app,img,?_⟩
  intro j hj M hm htop
  have sub : closedBall (0:TotalModel n m) r ⊆ closedBall 0 R :=
    closedBall_subset_closedBall (by
      have := mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hh.le
      linarith)
  have hA : ContDiffOn ℝ ∞ (coeff J) U :=
    ho.contDiffOn_iff.mpr fun _ hx => (hJ.coefficient hx).1
  have hN := mul_nonneg (rate_nonneg hC (by linarith) hb m (j+2))
    (mul_nonneg (cost_nonneg hh hD k) hm)
  obtain ⟨t,ht,ht',ht₀,h₁,h₂,h₃⟩ := interior_scale hj hsd hm hN
  have hy {x : TotalModel n m} (hx : x ∈ closedBall (0:TotalModel n m) r) : ‖x‖ ≤ r := by
    rwa [mem_closedBall,dist_zero_right] at hx
  unfold highCost
  rw [h₃,← mul_div_assoc,mul_one]
  exact HP j U J u e s r a d p t ho (sub.trans hk) hA app.vector.smooth img
    hd ha₁ ht ht' ht₀ (fun y hy => sm y (sub hy))
    (fun y h => app.gain 1 a ha₀ sm y (hy h))
    (fun y h => (htop y (sub h)).raise h₁)
    (fun y h => (app.gain (j+1) M hm htop y (hy h)).raise h₂)

end NzLean.HolomorphicConnections.RealBundleTransport.Beltrami
