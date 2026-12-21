import NonlinearBKNMorphism.Geometry.ParallelTransport.VerticalScalarBounds
noncomputable section
open Filter
open scoped Topology
namespace NzLean.HolomorphicConnections.RealBundleTransport.Beltrami
set_option maxHeartbeats 2400000

open Scale

theorem verticalScalarSchedule (C : ℕ → ℝ) (hC : ∀ j, 1 ≤ C j)
    (m : ℕ) (D : ℝ) (P : ℕ → ℝ) (hD : 0 ≤ D) (hP : ∀ j, 1 ≤ P j) :
    ∃ h a H, ScalarSchedule C m D P h a H := by
  obtain ⟨h,hpos,hsmall,hsum,he,hu⟩ := choose_scale (total_geo hC m hD hP)
  have budget (i : ℕ) :
      h i * (48 * (3 * (m:ℝ) + 4)) ≤ 1 ∧ h i * (32 * width i) ≤ 1 ∧
      h i * (rate C (innerRadius i) (outerRadius i) m 1 * cost D) ≤ 1 ∧
      h i * (rate C (innerRadius i) (outerRadius i) m 2 * cost D) ≤ 1 ∧
      h i * gate C m D P 16 i ≤ 1 := by
    have h₁ := mul_nonneg ((rate_geo hC m 1).1 i) (cost_nn hD)
    have h₂ := mul_nonneg ((rate_geo hC m 2).1 i) (cost_nn hD)
    have h₃ := (gate_geo hC m hD hP 16).1 i
    have h₄ := width_pos i
    have sub (x : ℝ) (hx : x ≤ total C m D P i) : h i * x ≤ 1 :=
      (mul_le_mul_of_nonneg_left hx (hpos i).le).trans (hu i)
    refine ⟨sub _ ?_,sub _ ?_,sub _ ?_,sub _ ?_,sub _ ?_⟩ <;> unfold total <;> linarith
  have gap (i : ℕ) : 32 * h i ≤ 1 / width i := by
    rw [le_div_iff₀ (width_pos i)]
    linarith only [(budget i).2.1]
  have hw (i : ℕ) : h i ≤ 1/4 := by
    have hw : 1 ≤ width i := by
      have hh : (1:ℝ) ≤ 2 ^ i := one_le_pow₀ (by norm_num)
      unfold width
      linarith
    linarith only [gap i,one_div_le_one_div_of_le zero_lt_one hw]
  have bounds (i : ℕ) :
      stepD C m D i (h i) (h i ^ 6) ≤ h i ^ 4 ∧
      48 * (stepP C m D i (h i) (h i ^ 6) (1 / h i ^ 4) +
        4 * stepD C m D i (h i) (h i ^ 6) * h i ^ 6) ≤ h (i+1)^6 := by
    obtain ⟨h₀,_,h₁,h₂,_⟩ := budget i
    rw [he i]
    exact lowBound (mul_nonneg ((rate_geo hC m 1).1 i) (cost_nn hD))
      (mul_nonneg ((rate_geo hC m 2).1 i) (cost_nn hD))
      (hpos i) (hsmall i) h₁ h₂ h₀ hD rfl rfl
  have move (i : ℕ) : stepD C m D i (h i) (h i ^ 6) ≤ h i :=
    (bounds i).1.trans (pow_le_of_le_one (hpos i).le (hsmall i) (by decide))
  refine ⟨h, fun i => h i ^ 6, fun i => 1 / h i ^ 4,
    hpos,hsmall,hsum,fun _ => rfl,fun _ => rfl,he,?_,fun i => (bounds i).1,
    fun i => (move i).trans (hw i),?_,fun i => (bounds i).2,?_⟩
  · intro i
    norm_num
    linarith only [gap i,(width_eq i).2.1,hpos i]
  · intro i
    linarith only [gap i,(width_eq i).2.2,hpos i,move i]
  · intro i
    have hv := highBound hC hP (hpos i) (hsmall i) (le_refl (1:ℝ))
      (budget i).2.1 (bounds i).1 (budget i).2.2.2.2
    rw [he i]
    simpa only [one_mul] using hv

theorem ScalarSchedule.eventual_high {C P h a H : ℕ → ℝ} {m : ℕ} {D : ℝ}
    (hs : ScalarSchedule C m D P h a H) (hC : ∀ j, 1 ≤ C j)
    (hD : 0 ≤ D) (hP : ∀ j, 1 ≤ P j) :
    ∀ j : ℕ, 0 < j → ∀ᶠ i in atTop, ∀ M : ℝ, 1 ≤ M →
      P j * highCost C m 16 j (radius (i+1)) (innerRadius i) (outerRadius i)
        (h i) D (stepD C m D i (h i) (a i)) (M * H i) ≤ M * H (i+1) := by
  intro j _
  have hw := eventual_scale ((Geometric.fixed 32 (by norm_num)).mul geometric_width)
    hs.pos hs.sum hs.ratio
  have hg := eventual_scale (gate_geo hC m hD hP j) hs.pos hs.sum hs.ratio
  filter_upwards [hw,hg] with i hi hi' M hm
  rw [hs.high i,hs.high (i+1),hs.ratio i]
  exact highBound hC hP (hs.pos i) (hs.small i) hm hi (hs.move i) hi'

/-- The same scales serve all orders. For fixed positive j, the starting
index may depend on j but is independent of the factor M. -/
theorem verticalScalarIteration (C : ℕ → ℝ) (hC : ∀ j, 1 ≤ C j)
    (m : ℕ) (D : ℝ) (P : ℕ → ℝ) (hD : 0 ≤ D) (hP : ∀ j, 1 ≤ P j) :
    ∃ h a H, ScalarSchedule C m D P h a H ∧
    ∀ j : ℕ, 0 < j → ∀ᶠ i in atTop, ∀ M : ℝ, 1 ≤ M →
      P j * highCost C m 16 j (radius (i+1)) (innerRadius i) (outerRadius i)
        (h i) D (stepD C m D i (h i) (a i)) (M * H i) ≤ M * H (i+1) := by
  obtain ⟨h,a,H,hs⟩ := verticalScalarSchedule C hC m D P hD hP
  exact ⟨h,a,H,hs,hs.eventual_high hC hD hP⟩

end NzLean.HolomorphicConnections.RealBundleTransport.Beltrami
