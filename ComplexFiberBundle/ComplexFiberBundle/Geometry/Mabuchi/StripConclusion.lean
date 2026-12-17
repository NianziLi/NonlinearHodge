import ComplexFiberBundle.Geometry.Mabuchi.StripDomain
import ComplexFiberBundle.Geometry.Mabuchi.StripApproximation
import ComplexFiberBundle.Geometry.Mabuchi.ShiftAxis
import Mathlib

noncomputable section
open Filter Set Metric
open scoped Topology ContDiff Manifold

namespace ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback

variable {n m : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
    [MeasurableSpace Y]

/-- The uniform bound for the two independently chosen controlled competitors. -/
def ControlledPairEstimate (Ω : Forms n Y) (u v : Y → ℝ) (M : ℝ)
    (c : Fin m → Patch n Y) (z : Fin m → Coord n) (r : Fin m → ℝ) (p : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (f g : ℝ → Y → ℝ), Controlled Ω u v M f → Controlled Ω u v M g →
    ∀ i, ∀ (x d : SpaceTime n), (x,d) ∈ stripDomain (z i) (r i) p →
      pairedValue (1/p) (1-1/p) (localPath (c i) f) (localPath (c i) g) x d -
        localPath (c i) (envelope Ω u v) x ≤ C * ‖d‖^p

variable [CompactSpace Y] {Ω : Forms n Y} {u v : Y → ℝ} {M p : ℝ}
    {c : Fin m → Patch n Y} {z : Fin m → Coord n} {r : Fin m → ℝ}

/-- Approximate the two endpoint evaluations separately. No single smooth
competitor is required to approximate the envelope on a whole chart. -/
theorem envelope_paired_bound (hu : Endpoint Ω u) (hv : Endpoint Ω v)
    (hM : ∀ y, |u y - v y| + 2 ≤ M) (hp : p = 1 ∨ p = 2)
    (h : ControlledPairEstimate Ω u v M c z r p) :
    ∃ C : ℝ, 0 < C ∧ ∀ i, ∀ (x d : SpaceTime n), (x,d) ∈ stripDomain (z i) (r i) p →
      pairedValue (1/p) (1-1/p) (localPath (c i) (envelope Ω u v))
        (localPath (c i) (envelope Ω u v)) x d -
        localPath (c i) (envelope Ω u v) x ≤ C * ‖d‖^p := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨C,hC,?_⟩
  intro i x d hd
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨f,hf,h₁⟩ := controlled_approximation hu hv hM hε (x+d).1 ((c i).param (x+d).2)
  obtain ⟨g,hg,h₂⟩ := controlled_approximation hu hv hM hε (x-d).1 ((c i).param (x-d).2)
  have he := h f g hf hg i x d hd
  unfold pairedValue localPath at he ⊢
  rcases hp with rfl | rfl <;> norm_num at h₁ h₂ he ⊢ <;> linarith only [he,h₁,h₂]

theorem strip_spatial_input (hu : Endpoint Ω u) (hv : Endpoint Ω v)
    (hM : ∀ y, |u y - v y| + 2 ≤ M)
    (h : ControlledPairEstimate Ω u v M c z r 1) :
    ∀ i, ∃ L : ℝ, 0 ≤ L ∧ ∀ y ∈ ball (z i) (2*r i), ∀ y' ∈ ball (z i) (2*r i),
      ‖y-y'‖ ≤ r i → ∀ t ∈ Icc (0:ℝ) 1,
        |envelope Ω u v t ((c i).param y) - envelope Ω u v t ((c i).param y')| ≤
          L * ‖y-y'‖ := by
  obtain ⟨C,hC,H⟩ := envelope_paired_bound hu hv hM (.inl rfl) h
  intro i
  refine ⟨C,hC.le,?_⟩
  intro y hy y' hy' hh t ht
  have dir (a b : Coord n) (ha : a ∈ ball (z i) (2*r i)) (he : ‖b-a‖ ≤ r i) :
      envelope Ω u v t ((c i).param b) - envelope Ω u v t ((c i).param a) ≤ C * ‖b-a‖ := by
    have hd : ((t,a),(0,b-a)) ∈ stripDomain (z i) (r i) 1 :=
      ⟨ball_subset_closedBall ha,⟨by norm_num,by norm_num⟩,he,by simpa using ht,
        by simpa using ht,fun _ => rfl⟩
    have h₁ := H i (t,a) (0,b-a) hd
    simpa [pairedValue,localPath,Prod.norm_def] using h₁
  apply abs_sub_le_iff.mpr
  refine ⟨dir y' y hy' hh,?_⟩
  have e := dir y y' hy (by rwa [norm_sub_rev])
  rwa [norm_sub_rev y' y] at e

theorem strip_upper_input (hu : Endpoint Ω u) (hv : Endpoint Ω v)
    (hM : ∀ y, |u y - v y| + 2 ≤ M)
    (h : ControlledPairEstimate Ω u v M c z r 2) :
    ∀ i, ∃ U : ℝ, 0 ≤ U ∧ ∀ y ∈ ball (z i) (2*r i), ∀ k : Coord n,
      ‖k‖ ≤ r i → ∀ t τ : ℝ, y+k ∈ ball (z i) (2*r i) → y-k ∈ ball (z i) (2*r i) →
      t+τ ∈ Icc (0:ℝ) 1 → t-τ ∈ Icc (0:ℝ) 1 →
      envelope Ω u v (t+τ) ((c i).param (y+k)) +
        envelope Ω u v (t-τ) ((c i).param (y-k)) - 2*envelope Ω u v t ((c i).param y) ≤
          U * (τ^2 + ‖k‖^2) := by
  obtain ⟨C,hC,H⟩ := envelope_paired_bound hu hv hM (.inr rfl) h
  intro i
  refine ⟨2*C,by positivity,?_⟩
  intro y hy k hk t τ _ _ ha hb
  have hτ : τ ∈ Icc (-1:ℝ) 1 := ⟨by linarith [ha.1,hb.2],by linarith [ha.2,hb.1]⟩
  have hd : ((t,y),(τ,k)) ∈ stripDomain (z i) (r i) 2 :=
    ⟨ball_subset_closedBall hy,hτ,hk,ha,hb,fun h' => by norm_num at h'⟩
  have h₁ := H i (t,y) (τ,k) hd
  have hn : ‖(τ,k)‖^2 ≤ τ^2 + ‖k‖^2 := by
    rw [Prod.norm_def,Real.norm_eq_abs]
    rcases max_choice |τ| ‖k‖ with he | he <;> rw [he] <;>
      nlinarith [sq_abs τ,sq_nonneg τ,sq_nonneg ‖k‖]
  simp only [pairedValue,localPath,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub,
    Real.rpow_two] at h₁
  linarith only [h₁,mul_le_mul_of_nonneg_left hn hC.le]

end ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic
end
