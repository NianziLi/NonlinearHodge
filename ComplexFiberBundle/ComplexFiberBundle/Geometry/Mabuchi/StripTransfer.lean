import ComplexFiberBundle.Geometry.Mabuchi.StripTransferEstimates
import ComplexFiberBundle.Geometry.Mabuchi.StripCharts

noncomputable section
open Set Metric
open scoped Topology ContDiff Manifold
namespace ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
    [MeasurableSpace Y] [IsManifold 𝓘(ℂ,Coord n) ∞ Y] [T2Space Y]

/-- Shrink the step radius until both transported increments lie in
the inner half of the distance available for spatial comparison. -/
theorem strip_transfer_radius (c d : Patch n Y) (K : Set (Coord n))
    (hK : IsCompact K) (hsub : K ⊆ c.dom) (x : Coord n) (r : ℝ) (hr : 0 < r)
    (hd : closedBall x (8*r) ⊆ d.dom) :
    ∃ C ε : ℝ, 0 < C ∧ 0 < ε ∧ C * ε ≤ r/2 ∧
      ∀ z ∈ K, ∀ w ∈ ball x r, c.param z = d.param w →
      ∀ h : Coord n, ‖h‖ ≤ ε → ∃ k k' : Coord n,
        d.param (w+k) = c.param (z+h) ∧ d.param (w+k') = c.param (z-h) ∧
        ‖k‖ ≤ C*‖h‖ ∧ ‖k'‖ ≤ C*‖h‖ ∧ ‖k+k'‖ ≤ C*‖h‖^2 := by
  obtain ⟨C,δ,hC,hδ,hh⟩ := chart_centered_estimates c d hK
    (isCompact_closedBall x (8*r)) hsub hd
  refine ⟨C,min δ (r/2/C),hC,by positivity,
    (le_div_iff₀' hC).mp (min_le_right _ _),?_⟩
  intro z hz w hw he h hs
  have hm : w ∈ closedBall x (8*r) :=
    closedBall_subset_closedBall (by linarith : r ≤ 8*r) (ball_subset_closedBall hw)
  obtain ⟨k,_,hk,hk',k',_,hl,hl',hk₁⟩ := hh z hz w hm he h (hs.trans (min_le_left _ _))
  exact ⟨k,k',hk,hl,hk',hl',hk₁⟩

variable {m : ℕ} (a : ℝ → Y → ℝ) (d : Fin m → Patch n Y)
    (x : Fin m → Coord n) (r : Fin m → ℝ)
    (hr : ∀ i, 0 < r i) (hd : ∀ i, closedBall (x i) (8*r i) ⊆ (d i).dom)
    (hcov : ∀ y, ∃ i, y ∈ (d i).param '' ball (x i) (r i))
    (hb : ∃ M : ℝ, ∀ t ∈ Icc (0:ℝ) 1, ∀ y, |a t y| ≤ M)
    (hl : ∀ i, ∃ L : ℝ, 0 ≤ L ∧ ∀ z ∈ ball (x i) (2*r i), ∀ z' ∈ ball (x i) (2*r i),
      ‖z-z'‖ ≤ r i → ∀ t ∈ Icc (0:ℝ) 1, |a t ((d i).param z) - a t ((d i).param z')| ≤ L * ‖z-z'‖)

include hr hd hcov hb hl in
theorem transfer_spatial_lipschitz (c : Patch n Y) (K : Set (Coord n))
    (hK : IsCompact K) (hsub : K ⊆ c.dom) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ K, ∀ z' ∈ K, ∀ t ∈ Icc (0:ℝ) 1,
      |a t (c.param z) - a t (c.param z')| ≤ C * ‖z-z'‖ := by
  obtain ⟨M,hM⟩ := hb
  choose L hL h₁ using hl
  choose C ε hC hε hfit hstep using
    fun i => strip_transfer_radius c (d i) K hK hsub (x i) (r i) (hr i) (hd i)
  let B := fun i => max (L i*C i) (2*|M|/ε i)
  have hB (i) : 0 ≤ B i := le_max_of_le_left (mul_nonneg (hL i) (hC i).le)
  refine ⟨∑ i, B i,Finset.sum_nonneg fun i _ => hB i,?_⟩
  intro z hz z' _ t ht
  obtain ⟨i,w,hw,he⟩ := hcov (c.param z)
  have hW := patch_transfer_spatial (fun s hs y => (hM s hs y).trans (le_abs_self _))
    (h₁ i) (abs_nonneg M) (hL i) (hC i) (hε i) (hfit i) hw he.symm
    (hstep i z hz w hw he.symm) (z'-z) t ht
  rw [show z + (z'-z) = z' by abel, norm_sub_rev z' z] at hW
  exact hW.trans (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (f := B) (fun i _ => hB i) (Finset.mem_univ i)) (norm_nonneg _))

include hr hd hcov hb hl in
/-- Uniform upper bounds for the real space-time second differences pass
from the finite collection of local charts to every compact chart subset. -/
theorem transfer_strip_upper
    (hupp : ∀ i, ∃ U : ℝ, 0 ≤ U ∧ ∀ z ∈ ball (x i) (2*r i), ∀ h : Coord n,
      ‖h‖ ≤ r i → ∀ t τ : ℝ, z+h ∈ ball (x i) (2*r i) → z-h ∈ ball (x i) (2*r i) →
      t+τ ∈ Icc (0:ℝ) 1 → t-τ ∈ Icc (0:ℝ) 1 →
      a (t+τ) ((d i).param (z+h)) + a (t-τ) ((d i).param (z-h)) - 2*a t ((d i).param z) ≤
        U * (τ^2 + ‖h‖^2))
    (c : Patch n Y) (K : Set (Coord n)) (hK : IsCompact K) (hsub : K ⊆ c.dom) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ K, ∀ h : Coord n, ∀ t τ : ℝ, z+h ∈ K → z-h ∈ K →
      t+τ ∈ Icc (0:ℝ) 1 → t-τ ∈ Icc (0:ℝ) 1 →
      a (t+τ) (c.param (z+h)) + a (t-τ) (c.param (z-h)) - 2*a t (c.param z) ≤
        C * (τ^2 + ‖h‖^2) := by
  obtain ⟨M,hM⟩ := hb
  choose L hL h₁ using hl
  choose U hU h₂ using hupp
  choose C ε hC hε hfit hstep using
    fun i => strip_transfer_radius c (d i) K hK hsub (x i) (r i) (hr i) (hd i)
  let B := fun i => max (U i * (1+C i ^ 2)+L i*C i) (4*|M|/ε i ^ 2)
  have hB (i) : 0 ≤ B i := le_max_of_le_left
    (add_nonneg (mul_nonneg (hU i) (by positivity)) (mul_nonneg (hL i) (hC i).le))
  refine ⟨∑ i, B i,Finset.sum_nonneg fun i _ => hB i,?_⟩
  intro z hz h t τ _ _ hp hm
  obtain ⟨i,w,hw,he⟩ := hcov (c.param z)
  have hW := patch_transfer_upper (fun s hs y => (hM s hs y).trans (le_abs_self _))
    (h₁ i) (abs_nonneg M) (hL i) (hC i) (hε i) (hfit i) hw he.symm
    (hstep i z hz w hw he.symm) (hU i) (h₂ i) h t τ hp hm
  exact hW.trans (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (f := B) (fun i _ => hB i) (Finset.mem_univ i)) (by positivity))

end ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic
