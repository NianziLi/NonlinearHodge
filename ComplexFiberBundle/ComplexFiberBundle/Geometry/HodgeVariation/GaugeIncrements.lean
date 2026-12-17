import ComplexFiberBundle.Geometry.HodgeVariation.ChartGeometricLimit
import ComplexFiberBundle.Geometry.HodgeVariation.GaugeDifferential
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import ComplexFiberBundle.Geometry.HodgeVariation.SemiharmonicBaseChange
noncomputable section
open Set Filter LieAlgebra MeasureTheory
open scoped Topology ContDiff
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault
namespace ComplexFiberBundle.Geometry.HodgeVariation.SmoothKernel
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {X ι L : Type*} [TopologicalSpace X]
    [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
    {j : CurveAtlas X ι} {J : AdjointFrames j L} {P : HiggsData J}



open LinearizedHodge RotateSemiharmonicLift.HiggsData



def increments (s : ℕ → Sec J) (n : ℕ) : Sec J :=
  ((((1/2:ℝ)^n : ℝ) : ℂ))⁻¹ • (s (n+1) - s n)

theorem lp_increment {W : Set ℂ} (n : ℕ) (f : ℂ → ℂ) {C : ℝ} (hC : 0 < C)
    (h : lpNorm f 2 (volume.restrict W) ≤ C * ((1/2:ℝ)^n)^2) :
    lpNorm (fun z => ((((1/2:ℝ)^n : ℝ) : ℂ))⁻¹ • f z) 2 (volume.restrict W) ≤ C := by
  let a := (1/2:ℝ)^n
  have hp : 0 < a := by unfold a; positivity
  have he : a ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  change lpNorm (((a : ℂ))⁻¹ • f) 2 (volume.restrict W) ≤ C
  rw [lpNorm_const_smul,coe_nnNorm,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp,
    inv_mul_eq_div,div_le_iff₀ hp]
  exact h.trans (mul_le_mul_of_nonneg_left (by rw [pow_two]; exact mul_le_of_le_one_right hp.le he) hC.le)

theorem gauge_increment_bounds (P : HiggsData J) (s : ℕ → Sec J) (i : ι) (K : Set ℂ)
    (l : L →ₗ[ℂ] ℂ) {C : ℝ} (hC : 0 < C)
    (h : ∀ n, lpNorm (fun z => l ((gaugeD P (s (n+1)-s n)).1.val i z))
      2 (volume.restrict K) ≤ C * ((1/2:ℝ)^n)^2 ∧
      lpNorm (fun z => l ((gaugeD P (s (n+1)-s n)).2.val i z))
      2 (volume.restrict K) ≤ C * ((1/2:ℝ)^n)^2) :
    ∀ n, lpNorm (fun z => l ((gaugeD P (increments s n)).1.val i z))
      2 (volume.restrict K) ≤ C ∧
      lpNorm (fun z => l ⁅higgsPart P i z,(increments s n).val i z⁆)
      2 (volume.restrict K) ≤ C := by
  intro n
  simp only [← gaugeD_bracket, increments,map_smul]
  let a := ((((1/2:ℝ)^n : ℝ) : ℂ))⁻¹
  let w := gaugeD P (s (n+1)-s n)
  change lpNorm (fun z => l (a • w.1.val i z)) 2 (volume.restrict K) ≤ C ∧
    lpNorm (fun z => l (a • w.2.val i z)) 2 (volume.restrict K) ≤ C
  simp only [map_smul]
  exact ⟨lp_increment n _ hC (h n).1,lp_increment n _ hC (h n).2⟩

theorem gauge_eq_of_test (P : HiggsData J) (t s : Sec J)
    (h : ∀ i z, z ∈ (j.e i).target →
      DbarAt (t.val i) z ((gaugeD P s).1.val i z) ∧
      ⁅higgsPart P i z,t.val i z⁆ = ⁅higgsPart P i z,s.val i z⁆) :
    gaugeD P t = gaugeD P s := by
  apply Prod.ext
  · apply Subtype.ext
    funext i z
    by_cases hz : z ∈ (j.e i).target
    · exact dbarUnique P (gaugeD_bar P t i z hz) (h i z hz).1
    exact (((gaugeD P t).1).property.1 i z hz).trans (((gaugeD P s).1).property.1 i z hz).symm
  · apply Subtype.ext
    funext i z
    by_cases hz : z ∈ (j.e i).target
    · rw [gaugeD_bracket,gaugeD_bracket]
      exact (h i z hz).2
    exact (((gaugeD P t).2).property.1 i z hz).trans (((gaugeD P s).2).property.1 i z hz).symm

def integrate_increments (s v : ℕ → Sec J) (n : ℕ) : Sec J :=
  s 0 + ∑ k ∈ Finset.range n, (((1/2:ℝ)^k : ℝ) : ℂ) • v k

omit [FiniteDimensional ℂ L] in
theorem integrated_diff (s v : ℕ → Sec J) (n : ℕ) :
    integrate_increments s v (n+1) - integrate_increments s v n =
      (((1/2:ℝ)^n : ℝ) : ℂ) • v n := by
  rw [integrate_increments,integrate_increments,Finset.sum_range_succ,
    ← add_assoc,add_sub_cancel_left]

theorem integrated_gauge (P : HiggsData J) (s v : ℕ → Sec J)
    (h : ∀ k, gaugeD P (v k) = gaugeD P (increments s k)) (n : ℕ) :
    gaugeD P (integrate_increments s v n) = gaugeD P (s n) := by
  induction n with
  | zero => simp [integrate_increments]
  | succ n ih =>
    have hp : (((1/2:ℝ)^n : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    rw [← sub_add_cancel (integrate_increments s v (n+1)) (integrate_increments s v n),
      integrated_diff,map_add,ih,map_smul,h,increments,map_smul,smul_inv_smul₀ hp,
      map_sub,sub_add_cancel]

omit [FiniteDimensional ℂ L] in
theorem integrated_bound (s v : ℕ → Sec J) (i : ι) (K : Set ℂ) (l : L →ₗ[ℂ] ℂ)
    {C : ℝ} (h : ∀ n, lpNorm (fun z => l ((v n).val i z)) 2 (volume.restrict K) ≤ C) :
    ∃ B : ℝ, 0 < B ∧ ∀ n, lpNorm (fun z => l ((integrate_increments s v (n+1)).val i z -
      (integrate_increments s v n).val i z)) 2 (volume.restrict K) ≤ B * (1/2:ℝ)^n := by
  refine ⟨max 1 C,lt_of_lt_of_le zero_lt_one (le_max_left _ _),?_⟩
  intro n
  let a := (1/2:ℝ)^n
  change lpNorm (fun z => l ((integrate_increments s v (n+1) -
    integrate_increments s v n).val i z)) 2 (volume.restrict K) ≤ max 1 C * a
  rw [integrated_diff]
  change lpNorm (fun z => l ((a:ℂ) • (v n).val i z)) 2 (volume.restrict K) ≤ _
  simp only [map_smul]
  have he := lpNorm_const_smul (a:ℂ) (fun z => l ((v n).val i z)) (volume.restrict K) (p := 2)
  rw [coe_nnNorm,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ a by unfold a; positivity),mul_comm] at he
  exact he.trans_le (mul_le_mul_of_nonneg_right ((h n).trans (le_max_right _ _)) (by unfold a; positivity))


theorem integrated_limits (P : HiggsData J) (s v : ℕ → Sec J)
    (hd : ∀ i K, IsCompact K → K ⊆ (j.e i).target → ∀ r,
      ∃ C : ℝ, 0 < C ∧ ∀ n,
      lpNorm (fun z => (Module.finBasis ℂ L).coord r ((gaugeD P (s (n+1)-s n)).1.val i z))
        2 (volume.restrict K) ≤ C * ((1/2:ℝ)^n)^2 ∧
      lpNorm (fun z => (Module.finBasis ℂ L).coord r ((gaugeD P (s (n+1)-s n)).2.val i z))
        2 (volume.restrict K) ≤ C * ((1/2:ℝ)^n)^2)
    (he : ∀ n, gaugeD P (v n) = gaugeD P (increments s n))
    (hv : ∀ i K, IsCompact K → K ⊆ (j.e i).target → ∀ r, ∃ C : ℝ, ∀ n,
      lpNorm (fun z => (Module.finBasis ℂ L).coord r ((v n).val i z))
        2 (volume.restrict K) ≤ C) :
    ∃ t : ℕ → Sec J, (∀ n, gaugeD P (t n) = gaugeD P (s n)) ∧
      ∀ i, ∃ S A : ℂ → L, ChartL2Limit (j.e i).target (fun n => (t n).val i) S ∧
        ChartL2Limit (j.e i).target (fun n => (gaugeD P (t n)).1.val i) A := by
  let t := integrate_increments s v
  have ht (n) : gaugeD P (t n) = gaugeD P (s n) := integrated_gauge P s v he n
  refine ⟨t,ht,?_⟩
  intro i
  obtain ⟨S,hS⟩ := chart_limit_of_geometric _ (j.e i).open_target (fun n => (t n).val i)
    (fun n l z hz => ((t n).property.2.1 _ z hz l).continuousAt.continuousWithinAt)
    (by
      intro K hK hi r
      obtain ⟨C,hC⟩ := hv i K hK hi r
      exact integrated_bound s v i K ((Module.finBasis ℂ L).coord r) hC)
  obtain ⟨A,hA⟩ := chart_limit_of_geometric _ (j.e i).open_target
    (fun n => (gaugeD P (t n)).1.val i)
    (fun n l z hz =>
      ((gaugeD P (t n)).1.property.2.1 _ z hz l).continuousAt.continuousWithinAt)
    (by
      intro K hK hi r
      obtain ⟨C,hC,h₁⟩ := hd i K hK hi r
      refine ⟨C,hC,?_⟩
      intro n
      simp only [ht]
      have h_ := (h₁ n).1
      rw [map_sub] at h_
      have h₂ : (1/2:ℝ)^n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      exact h_.trans (mul_le_mul_of_nonneg_left (by
        rw [pow_two]
        exact mul_le_of_le_one_right (by positivity) h₂) hC.le))
  exact ⟨S,A,hS,hA⟩

end ComplexFiberBundle.Geometry.HodgeVariation.SmoothKernel
end
