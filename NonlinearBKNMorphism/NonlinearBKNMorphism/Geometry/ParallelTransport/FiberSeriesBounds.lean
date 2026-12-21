import NonlinearBKNMorphism.Geometry.ParallelTransport.FiberScaledInverse
import Mathlib.Analysis.Calculus.SmoothSeries

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace NzLean.HolomorphicConnections.FiberSmoothing
set_option maxHeartbeats 2400000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace Series

theorem localize (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] :
    ∃ ρ : E → E, ContDiff ℝ ∞ ρ ∧ HasCompactSupport ρ ∧
      (∀ x, ‖ρ x‖ ≤ 1/8) ∧ ∀ x, ‖x‖ < 1/16 → ρ =ᶠ[𝓝 x] id := by
  have ht : closedBall (0:E) (1/16) ⊆ ball 0 (1/8) :=
    closedBall_subset_ball (by norm_num)
  obtain ⟨χ,_,hχ,h⟩ := FiberHomotopy.cutoff_extend_all
    (isCompact_closedBall _ _) isOpen_ball ht
  obtain ⟨hs,hc,hu,he⟩ := h (id : E → E) contDiffOn_id
  refine ⟨_,hs,hc,?_,fun x hx => he _ (by simpa using hx.le)⟩
  intro x
  by_cases hz : χ x • id x = 0
  · rw [hz,norm_zero]; norm_num
  have hm : x ∈ tsupport (fun y : E => χ y • id y) := subset_tsupport _ hz
  have hx : ‖x‖ < 1/8 := by simpa using hu hm
  rw [norm_smul,Real.norm_of_nonneg (hχ x).1,id_eq]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hχ x).2).trans hx.le

variable {h : ℕ → ℝ} {g Φ : ℕ → E → E}

theorem extend_bound [FiniteDimensional ℝ E] (hp : ∀ i, 0 < h i)
    (hg : ∀ i, ContDiff ℝ ∞ (g i)) (k : ℕ)
    (hj : ∀ᶠ i in atTop, ∀ y : E, ‖y‖ ≤ 3/8 → Jet (g i) y k (h i)) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ i y, ‖y‖ ≤ 3/8 → Jet (g i) y k (C * h i) := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 hj
  choose B _ hB using fun i => compact_jet (isCompact_closedBall (0:E) (3/8))
    (f := g i) (fun _ _ => (hg i).contDiffAt) k
  obtain ⟨C,hC⟩ := ((Set.finite_Iic N).image fun i => B i / h i).bddAbove
  refine ⟨max 1 C,le_max_left _ _,fun i x hx => ?_⟩
  rcases le_total N i with hi|hi
  · exact (hN i hi x hx).mono le_rfl (le_mul_of_one_le_left (hp i).le (le_max_left _ _))
  · have hb : B i ≤ max 1 C * h i := (div_le_iff₀ (hp i)).mp
      ((show B i / h i ≤ C from hC ⟨i,hi,rfl⟩).trans (le_max_right _ _))
    exact (hB i x (by simpa using hx)).mono le_rfl hb

/-- For each fixed order simultaneously control all lower derivatives by
the corresponding powers of a single number. -/
theorem uniform_compositions (hp : ∀ i, 0 < h i) (hs : Summable h)
    (hg : ∀ i, ContDiff ℝ ∞ (g i)) (hf : ∀ i, ContDiff ℝ ∞ (Φ i))
    (he : ∀ i, Φ (i+1) = Φ i - g i ∘ Φ i)
    (hc : HasCompactSupport (Φ 0)) (k : ℕ) {C : ℝ} (hC : 1 ≤ C)
    (hj : ∀ i x, Jet (g i) (Φ i x) k (C * h i)) :
    ∃ A : ℝ, ∀ i x, ‖iteratedFDeriv ℝ k (g i ∘ Φ i) x‖ ≤ A * h i := by
  obtain ⟨B,_,hB⟩ := hc.exists_bound_iteratedFDeriv (hf 0) k
  let M := max 1 B
  let R := (k.factorial : ℝ) * C
  let D := fun i : ℕ => M * Real.exp (R * ∑ j ∈ Finset.range i, h j)
  have hM : 1 ≤ M := le_max_left _ _
  have hM' : 0 < M := by linarith
  have hR : 0 ≤ R := mul_nonneg (by positivity) (zero_le_one.trans hC)
  have hD (i : ℕ) : 0 < D i := mul_pos hM' (Real.exp_pos _)
  have step (i : ℕ) (l : ℕ) (hl : 1 ≤ l) :
      (1 + R * h i) * D i ^ l ≤ D (i+1) ^ l := by
    have h₀ : 0 ≤ R * h i := mul_nonneg hR (hp i).le
    have hh : 1 + R * h i ≤ Real.exp (R * h i) := by
      rw [add_comm]; exact Real.add_one_le_exp _
    have heq : D (i+1) = Real.exp (R * h i) * D i := by
      unfold D
      rw [Finset.sum_range_succ,mul_add,Real.exp_add]
      ring
    rw [heq,mul_pow (Real.exp (R * h i)) (D i)]
    have hpow : Real.exp (R * h i) ≤ Real.exp (R * h i) ^ l :=
      le_self_pow₀ ((Real.one_le_exp_iff).mpr h₀) (by omega)
    exact mul_le_mul_of_nonneg_right (hh.trans hpow) (pow_nonneg (hD i).le l)
  have hbound (i : ℕ) (x : E) (l : ℕ) (hl : 1 ≤ l) (hk : l ≤ k) :
      ‖iteratedFDeriv ℝ l (Φ i) x‖ ≤ D i ^ l := by
    induction i generalizing l with
    | zero =>
      have e : D 0 = M := by simp [D]
      rw [e]
      exact (hB l hk x).trans ((le_max_right _ _).trans
        (le_self_pow₀ hM (by omega)))
    | succ i ih =>
      have ha := norm_iteratedFDeriv_comp_le (hg i) (hf i)
        (show (l:ℕ∞ω) ≤ ∞ by simp) x (D := D i)
        (fun j hj' => hj i x j (hj'.trans hk)) (fun j h₁ h₂ => ih j h₁ (h₂.trans hk))
      have hb : (l.factorial:ℝ) * (C * h i) ≤ R * h i := by
        unfold R
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.factorial_le hk)
          (mul_nonneg (zero_le_one.trans hC) (hp i).le)
      rw [he,iteratedFDeriv_sub_apply ((hf i).of_le (by simp)).contDiffAt
        (((hg i).comp (hf i)).of_le (by simp)).contDiffAt]
      refine (norm_sub_le _ _).trans ((add_le_add (ih l hl hk)
        (ha.trans (mul_le_mul_of_nonneg_right hb (pow_nonneg (hD i).le _)))).trans ?_)
      simpa only [add_mul,one_mul] using step i l hl
  let L := M * Real.exp (R * ∑' i, h i)
  have hup (i : ℕ) : D i ≤ L := by
    unfold D L
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (hs.sum_le_tsum _ (fun j _ => (hp j).le)) hR)) hM'.le
  refine ⟨R * L ^ k,fun i x => ?_⟩
  have b := norm_iteratedFDeriv_comp_le (hg i) (hf i) (show (k:ℕ∞ω) ≤ ∞ by simp)
    x (hj i x) (hbound i x)
  refine b.trans ?_
  change _ ≤ k.factorial * C * L ^ k * h i
  rw [mul_right_comm ((k.factorial:ℝ) * C) (L^k) (h i), mul_assoc (k.factorial:ℝ) C (h i)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hD i).le (hup i) k)
    (mul_nonneg (by positivity) (mul_nonneg (zero_le_one.trans hC) (hp i).le))

end Series

end NzLean.HolomorphicConnections.FiberSmoothing
