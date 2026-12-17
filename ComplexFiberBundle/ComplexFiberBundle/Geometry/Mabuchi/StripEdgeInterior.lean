import ComplexFiberBundle.Geometry.Mabuchi.StripEdge
import ComplexFiberBundle.Geometry.Mabuchi.StripDomain
import ComplexFiberBundle.Geometry.Mabuchi.ShiftAxis
import ComplexFiberBundle.Geometry.Mabuchi.StripFactor

noncomputable section
open Filter Set Topology Metric Real
open scoped Manifold ContDiff
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
namespace ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
    [MeasurableSpace Y] {Ω : Forms n Y} {I : Type*} {U f g : ℝ → Y → ℝ}
    {M C ε S H K L D p : ℝ}

/-- At a positive maximum over the admissible pairs in all charts, the center
lies strictly inside its chart. Only the centered comparison requires spatial
Lipschitz control, since a one-sided transport preserves the center exactly. -/
theorem strip_edge_interior (c : I → Patch n Y) (z : I → Coord n) (r : I → ℝ)
    (β : I → Coord n → ℝ) (hr : ∀ i, 0 < r i) (hp : p=1 ∨ p=2)
    (hM : 1 ≤ M) (hC : 1 ≤ C) (hS : 0 ≤ S) (hH : 0 ≤ H)
    (hK : 0 < K) (hL : 0 < L) (hD : 0 ≤ D)
    (hgap : (C : ℝ)^2 * M^2 * exp 1 < exp D / 2) (hLT : 2*C*(1+H*M)*exp (K*S) < L)
    (htr : ∀ i, ∀ x ∈ closedBall (z i) (2*r i), ∀ h : Coord n, ‖h‖ ≤ ε →
      ∃ j, ∃ y w k : Coord n, y ∈ ball (z j) (r j) ∧ w ∈ closedBall (z j) (3*r j/2) ∧
        (c j).param y = (c i).param x ∧
        (c j).param (w+k) = (c i).param (x+h) ∧
        (p=1 → w=y) ∧ (p≠1 → (c j).param (w-k) = (c i).param (x-h)) ∧
        ‖k‖ ≤ M*‖h‖ ∧ ‖k‖ ≤ r j ∧ ‖w-y‖ ≤ M*‖h‖^2)
    (hβ₀ : ∀ i, ∀ w ∈ closedBall (z i) (3*r i/2), β i w = 0)
    (hβD : ∀ i w, dist w (z i) = 2*r i → β i w = D)
    (hb : ∀ i, ∀ x ∈ Icc (0:ℝ) 1 ×ˢ closedBall (z i) (2*r i), ∀ d : SpaceTime n,
      L*exp (β i x.2)*‖d‖^p/C ≤ stripFactor Ω (c i) (β i) p L x d ∧
      stripFactor Ω (c i) (β i) p L x d ≤ C*L*exp (β i x.2)*‖d‖^p)
    (hU : ∀ t ∈ Icc (0:ℝ) 1, ∀ y, |U t y| ≤ S)
    (hLip : p ≠ 1 → ∀ i, ∀ t ∈ Icc (0:ℝ) 1, ∀ y ∈ closedBall (z i) (2*r i),
      ∀ w ∈ closedBall (z i) (2*r i), |U t ((c i).param w)-U t ((c i).param y)| ≤ H*‖w-y‖)
    {i : I} {x d : SpaceTime n} (hx : (x,d) ∈ stripDomain (z i) (r i) p)
    (hdε : ‖d‖ ≤ ε) (hd : 0 < ‖d‖) (hd₁ : ‖d‖ ≤ 1) (hKT : K*(1+H*M)*‖d‖^2 ≤ 1)
    (hf : localPath (c i) U x + stripFactor Ω (c i) (β i) p L x d *
      exp (K * localPath (c i) U x) <
      pairedValue (1/p) (1-1/p) (localPath (c i) f) (localPath (c i) g) x d)
    (hw : ∀ j, ∀ q ∈ stripDomain (z j) (r j) p,
      weightRoot K (stripFactor Ω (c j) (β j) p L q.1 q.2)
        (pairedValue (1/p) (1-1/p) (localPath (c j) f) (localPath (c j) g) q.1 q.2) -
        localPath (c j) U q.1 ≤
      weightRoot K (stripFactor Ω (c i) (β i) p L x d)
        (pairedValue (1/p) (1-1/p) (localPath (c i) f) (localPath (c i) g) x d) -
        localPath (c i) U x) :
    dist x.2 (z i) < 2*r i := by
  by_contra! hge
  have hdist : dist x.2 (z i) = 2*r i := le_antisymm hx.1 hge
  have ht := stripDomain_time hx
  have hd' : ‖d.2‖ ≤ ‖d‖ := norm_snd_le d
  obtain ⟨j,y,w,k,hy,hwin,hmid,hplus,hfix,hminus,hk,hkr,hcenter⟩ :=
    htr i x.2 hx.1 d.2 (hd'.trans hdε)
  let X : SpaceTime n := (x.1,w)
  let E : SpaceTime n := (d.1,k)
  have hy' : y ∈ closedBall (z j) (2*r j) :=
    closedBall_subset_closedBall (by linarith [hr j]) (ball_subset_closedBall hy)
  have hw' : w ∈ closedBall (z j) (2*r j) :=
    closedBall_subset_closedBall (by linarith [hr j]) hwin
  have hmem : (X,E) ∈ stripDomain (z j) (r j) p :=
    ⟨hw',hx.2.1,hkr,hx.2.2.2⟩
  have hM' := zero_le_one.trans hM
  have he : ‖E‖ ≤ M*‖d‖ := by
    rw [Prod.norm_def]
    exact max_le ((norm_fst_le d).trans (le_mul_of_one_le_left (norm_nonneg _) hM))
      (hk.trans (mul_le_mul_of_nonneg_left hd' hM'))
  have hV : localPath (c j) U X - localPath (c i) U x ≤ (1+H*M)*‖d‖^2 := by
    change U x.1 ((c j).param w) - U x.1 ((c i).param x.2) ≤ _
    rw [← hmid]
    by_cases hp' : p = 1
    · rw [hfix hp',sub_self]
      positivity
    · have h₁ := (le_abs_self _).trans (hLip hp' j x.1 ht y hy' w hw')
      have h₂ := hcenter.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) hd' 2) hM')
      calc
        _ ≤ H * (M*‖d‖^2) := h₁.trans (mul_le_mul_of_nonneg_left h₂ hH)
        _ ≤ _ := by linarith only [sq_nonneg ‖d‖]
  have hval : pairedValue (1/p) (1-1/p) (localPath (c j) f) (localPath (c j) g) X E =
      pairedValue (1/p) (1-1/p) (localPath (c i) f) (localPath (c i) g) x d := by
    change 1/p * f (x.1+d.1) ((c j).param (w+k)) +
        (1-1/p) * g (x.1-d.1) ((c j).param (w-k)) =
      1/p * f (x.1+d.1) ((c i).param (x.2+d.2)) +
        (1-1/p) * g (x.1-d.1) ((c i).param (x.2-d.2))
    rw [hplus]
    by_cases hp' : p = 1
    · simp [hp']
    · rw [hminus hp']
  have hA := (hb i x ⟨ht,hx.1⟩ d).1
  rw [hβD i x.2 hdist] at hA
  have hB := (hb j X ⟨ht,hw'⟩ E).2
  have hβ : β j X.2 = 0 := hβ₀ j w hwin
  rw [hβ,Real.exp_zero,mul_one] at hB
  have hmax := hw j (X,E) hmem
  dsimp only at hmax
  rw [hval] at hmax
  have hC' := zero_lt_one.trans_le hC
  refine strip_edge_impossible hM hC hS hK hL hD hgap hp hd (norm_nonneg E) he
    (by positivity) hKT hLT hd₁ (abs_le.mp (hU x.1 ht ((c i).param x.2))).1
    hV hA hB ?_ ?_ hf hmax
  · exact le_trans (by positivity) hA
  · exact le_trans (by positivity) (hb j X ⟨ht,hw'⟩ E).1

end ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic
end
