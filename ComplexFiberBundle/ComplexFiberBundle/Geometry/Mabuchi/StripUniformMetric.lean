import ComplexFiberBundle.Geometry.Mabuchi.StripTransport
import ComplexFiberBundle.Geometry.Mabuchi.StripMetric
import ComplexFiberBundle.Geometry.Mabuchi.StripKahlerExpansion

noncomputable section
open Set Metric
open scoped Manifold ContDiff Topology
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
namespace ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
    [MeasurableSpace Y] {Ω : Forms n Y}

private theorem local_elliptic (hΩ : Kahler Ω) (c : Patch n Y)
    (K : Set (Coord n)) (hk : IsCompact K) (hs : K ⊆ c.dom) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ M ≥ C, ∀ y ∈ K,
      ‖Ω c y‖ ≤ M ∧
      (∀ w : Coord n, M⁻¹ * ‖w‖^2 ≤ Ω c y w (Complex.I • w)) ∧
      (∀ w : Coord n, Ω c y w (Complex.I • w) ≤ M * ‖w‖^2) ∧
      (∀ w : Coord n, ‖w‖^2 ≤ M * Ω c y w (Complex.I • w)) := by
  obtain ⟨C,hC,hb⟩ := stripMetric_bounds hΩ c hk hs
  have hcont : ContinuousOn (Ω c) K := (hΩ.1 c).1.continuousOn.mono hs
  obtain ⟨D,hD⟩ := hk.exists_bound_of_continuousOn (f := Ω c) hcont
  refine ⟨max C D,hC.le.trans (le_max_left _ _),?_⟩
  intro M hM y hy
  obtain ⟨hc,hd⟩ := max_le_iff.mp hM
  have hc' := zero_lt_one.trans hC
  have hM' := hc'.trans_le hc
  have hl (w : Coord n) : M⁻¹ * ‖w‖^2 ≤ Ω c y w (Complex.I • w) := by
    have hq := (hb y hy 0 w).1
    rw [stripMetric,zero_pow (by norm_num : (2:ℕ) ≠ 0),zero_add,zero_add] at hq
    exact (mul_le_mul_of_nonneg_right (inv_anti₀ hc' hc) (sq_nonneg ‖w‖)).trans hq
  refine ⟨(hD y hy).trans hd,hl,?_,fun w => (inv_mul_le_iff₀ hM').mp (hl w)⟩
  intro w
  have hq := (hb y hy 0 w).2.1
  rw [stripMetric,zero_pow (by norm_num : (2:ℕ) ≠ 0),zero_add,zero_add] at hq
  exact hq.trans (mul_le_mul_of_nonneg_right hc (sq_nonneg ‖w‖))

private theorem uniform_radii {I : Type*} [Finite I] (P : I → ℝ → ℝ → Prop)
    (h : ∀ i, ∃ W ε : ℝ, 0 < ε ∧ ∀ M ≥ W, ∀ e ≤ ε, P i M e) :
    ∃ W ε : ℝ, 1 ≤ W ∧ 0 < ε ∧ ∀ M ≥ W, ∀ i, P i M ε := by
  choose C δ hδ H using h
  obtain ⟨W,hW⟩ := (finite_range C).bddAbove
  obtain ⟨ε,hε,hδ'⟩ := (finite_range δ).isCompact.exists_forall_le' continuousOn_id
    (a := 0) (by rintro _ ⟨i,rfl⟩; exact hδ i)
  exact ⟨max 1 W,ε,le_max_left _ _,hε,fun M hM i =>
    H i M ((hW (mem_range_self i)).trans ((le_max_right _ _).trans hM)) ε
      (hδ' _ (mem_range_self i))⟩

/-- A common metric threshold and displacement radius for the whole
finite atlas. The bounds hold for every larger threshold as well. -/
theorem strip_uniform_metric (hΩ : Kahler Ω) {I : Type*} [Finite I]
    (c : I → Patch n Y) (z : I → Coord n) (r : I → ℝ) (hr : ∀ i, 0 < r i)
    (hd : ∀ i, closedBall (z i) (8*r i) ⊆ (c i).dom) :
    ∃ W ε : ℝ, 1 ≤ W ∧ 0 < ε ∧ ∀ M ≥ W, ∀ i,
      ∀ y ∈ closedBall (z i) (2*r i), ∀ h : Coord n, ‖h‖ ≤ ε →
      ‖Ω (c i) y‖ ≤ M ∧
      (∀ w : Coord n, M⁻¹ * ‖w‖^2 ≤ Ω (c i) y w (Complex.I • w)) ∧
      (∀ w : Coord n, Ω (c i) y w (Complex.I • w) ≤ M * ‖w‖^2) ∧
      (∀ w : Coord n, ‖w‖^2 ≤ M * Ω (c i) y w (Complex.I • w)) ∧
      (∀ w k : Coord n, Ω (c i) (y+h) (w+k) (Complex.I • (w+k)) +
        Ω (c i) (y-h) (w-k) (Complex.I • (w-k)) ≤
        2 * Ω (c i) y w (Complex.I • w) + M * (‖h‖^2*‖w‖^2 + ‖k‖^2)) ∧
      (∀ w : Coord n, Ω (c i) (y+h) w (Complex.I • w) ≤
        Ω (c i) y w (Complex.I • w) + M * ‖h‖ * ‖w‖^2) := by
  refine uniform_radii (I := I) (fun i M ε => ∀ y ∈ closedBall (z i) (2*r i), ∀ h : Coord n, ‖h‖ ≤ ε →
      ‖Ω (c i) y‖ ≤ M ∧
      (∀ w : Coord n, M⁻¹ * ‖w‖^2 ≤ Ω (c i) y w (Complex.I • w)) ∧
      (∀ w : Coord n, Ω (c i) y w (Complex.I • w) ≤ M * ‖w‖^2) ∧
      (∀ w : Coord n, ‖w‖^2 ≤ M * Ω (c i) y w (Complex.I • w)) ∧
      (∀ w k : Coord n, Ω (c i) (y+h) (w+k) (Complex.I • (w+k)) +
        Ω (c i) (y-h) (w-k) (Complex.I • (w-k)) ≤
        2 * Ω (c i) y w (Complex.I • w) + M * (‖h‖^2*‖w‖^2 + ‖k‖^2)) ∧
      (∀ w : Coord n, Ω (c i) (y+h) w (Complex.I • w) ≤
        Ω (c i) y w (Complex.I • w) + M * ‖h‖ * ‖w‖^2)) ?_
  intro i
  have hs : closedBall (z i) (2*r i) ⊆ (c i).dom :=
    (closedBall_subset_closedBall (by linarith [hr i])).trans (hd i)
  have hk := isCompact_closedBall (z i) (2*r i)
  obtain ⟨C,_,hq⟩ := local_elliptic hΩ (c i) _ hk hs
  obtain ⟨B,δ,_,hδ,he⟩ := strip_kahler_expansion hΩ (c i) _ hk hs
  refine ⟨max C B,δ,hδ,?_⟩
  intro M hM ε hε y hy h hh
  obtain ⟨hc,hb⟩ := max_le_iff.mp hM
  obtain ⟨h₀,h₁,h₂,h₃⟩ := hq M hc y hy
  obtain ⟨he₁,he₂⟩ := he y hy h (hh.trans hε)
  refine ⟨h₀,h₁,h₂,h₃,?_,?_⟩
  · intro w k
    have hnonneg : 0 ≤ ‖h‖^2 * ‖w‖^2 + ‖k‖^2 := by positivity
    exact (he₁ w k).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hb hnonneg))
  intro w
  exact (he₂ w).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hb (norm_nonneg h)) (sq_nonneg ‖w‖)))

variable [IsManifold 𝓘(ℂ,Coord n) ∞ Y] [T2Space Y]

theorem chart_transport_one {I : Type*} [Finite I] (c : I → Patch n Y)
    (z : I → Coord n) (r : I → ℝ) (hr : ∀ i, 0 < r i)
    (hd : ∀ i, closedBall (z i) (8*r i) ⊆ (c i).dom)
    (hcover : ∀ y, ∃ i, y ∈ (c i).param '' ball (z i) (r i)) :
    ∃ M ε : ℝ, 1 ≤ M ∧ 0 < ε ∧ ∀ (p : ℝ) i,
      ∀ x ∈ closedBall (z i) (2*r i), ∀ h : Coord n, ‖h‖ ≤ ε →
      ∃ j, ∃ y w k : Coord n, y ∈ ball (z j) (r j) ∧ w ∈ closedBall (z j) (3*r j/2) ∧
        (c j).param y = (c i).param x ∧
        (c j).param (w+k) = (c i).param (x+h) ∧
        (p=1 → w=y) ∧ (p≠1 → (c j).param (w-k) = (c i).param (x-h)) ∧
        ‖k‖ ≤ M*‖h‖ ∧ ‖k‖ ≤ r j ∧ ‖w-y‖ ≤ M*‖h‖^2 := by
  obtain ⟨M,ε,_,he,h⟩ := chart_transport c z r hr hd hcover
  refine ⟨max 1 M,ε,le_max_left _ _,he,?_⟩
  intro p i x hx h' hh'
  obtain ⟨j,y,w,k,hy,hw,heq,hplus,hfix,hminus,hk,hr',hdist⟩ := h p i x hx h' hh'
  exact ⟨j,y,w,k,hy,hw,heq,hplus,hfix,hminus,
    hk.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)),hr',
    hdist.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))⟩

end ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic
end
