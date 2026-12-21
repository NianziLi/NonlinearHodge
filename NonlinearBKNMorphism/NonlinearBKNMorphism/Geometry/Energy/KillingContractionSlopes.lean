import NonlinearBKNMorphism.Geometry.Energy.FixedCurveHiggsJets
import Mathlib.Tactic.Ring

/-!
Li–Sheng, arXiv 2602.13838v3, Lemma 6.24, near line 2749.
This file proves the product rule for the unintegrated Killing contraction
in the topology of uniform convergence on compact coordinate sets.
The input is the smooth section derivative of FixedCurveHiggsJets.
-/

noncomputable section

open Complex LieAlgebra Filter Set
open scoped Topology ContDiff Classical

namespace ComplexFiberBundle.Geometry.Energy.HiggsJets.QuadraticInvariant

open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L] {n : ℕ}

theorem killingSwap (x y : L) :
    killingForm ℂ L x y = killingForm ℂ L y x := by
  change LinearMap.trace ℂ L (ad ℂ L x * ad ℂ L y) =
    LinearMap.trace ℂ L (ad ℂ L y * ad ℂ L x)
  rw [LinearMap.trace_mul_comm]

theorem killingExpansion (B : Module.Basis (Fin n) ℂ L) (x y : L) :
    killingForm ℂ L x y =
      ∑ k, B.coord k x * killingForm ℂ L (B k) y :=
  basis_eval B ((killingForm ℂ L).flip y) x

private def UniformLimit (K : Set ℂ) (F : ℝ → ℂ → ℂ) (f : ℂ → ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ t in 𝓝[≠] (0 : ℝ), ∀ z ∈ K,
    ‖F t z - f z‖ < ε

private abbrev UniformSlope (K : Set ℂ) (F : ℝ → ℂ → ℂ) (f : ℂ → ℂ) : Prop :=
  UniformLimit K (fun t z => slope (fun s => F s z) 0 t) f

section Limits

variable {K : Set ℂ} {F G : ℝ → ℂ → ℂ} {f g : ℂ → ℂ}

private theorem limitFixed (K : Set ℂ) (f : ℂ → ℂ) :
    UniformLimit K (fun _ => f) f := by
  intro ε he
  refine Filter.Eventually.of_forall ?_
  intro t z hz
  simpa only [sub_self, norm_zero] using he

private theorem limitTime (K : Set ℂ) :
    UniformLimit K (fun t _ => (t : ℂ)) (fun _ => 0) := by
  intro ε he
  have hn : ∀ᶠ t in 𝓝 (0 : ℝ), dist t 0 < ε := Metric.ball_mem_nhds _ he
  have hp : ∀ᶠ t in 𝓝[≠] (0 : ℝ), dist t 0 < ε :=
    hn.filter_mono nhdsWithin_le_nhds
  filter_upwards [hp] with t ht
  intro z hz
  simpa using ht

private theorem limitAdd (hF : UniformLimit K F f) (hG : UniformLimit K G g) :
    UniformLimit K (fun t z => F t z + G t z) (fun z => f z + g z) := by
  intro ε he
  filter_upwards [hF (ε / 2) (half_pos he), hG (ε / 2) (half_pos he)] with t ht hu
  intro z hz
  have e : F t z + G t z - (f z + g z) =
      (F t z - f z) + (G t z - g z) := by ring
  rw [e]
  calc
    _ ≤ ‖F t z - f z‖ + ‖G t z - g z‖ := norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add (ht z hz) (hu z hz)
    _ = ε := by ring

private theorem limitMul (hK : IsCompact K)
    (hF : UniformLimit K F f) (hG : UniformLimit K G g)
    (hf : ContinuousOn f K) (hg : ContinuousOn g K) :
    UniformLimit K (fun t z => F t z * G t z) (fun z => f z * g z) := by
  obtain ⟨A, hA⟩ := hK.exists_bound_of_continuousOn hf
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hg
  let m := max (max (1 + A) B) 1
  have hmax : max (1 + A) B ≤ m := le_max_left _ _
  have hm : 0 < m := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  intro ε he
  let δ := ε / 2 / m
  have hd : 0 < δ := div_pos (half_pos he) hm
  have hd' : δ * m = ε / 2 := div_mul_cancel₀ _ hm.ne'
  filter_upwards [hF 1 zero_lt_one, hF δ hd, hG δ hd] with t h1 ht hu
  intro z hz
  have hFt : ‖F t z‖ ≤ m := by
    calc
      ‖F t z‖ = ‖(F t z - f z) + f z‖ := by rw [sub_add_cancel]
      _ ≤ ‖F t z - f z‖ + ‖f z‖ := norm_add_le _ _
      _ ≤ 1 + A := add_le_add (h1 z hz).le (hA z hz)
      _ ≤ m := (le_max_left _ _).trans hmax
  have hgz : ‖g z‖ ≤ m :=
    (hB z hz).trans ((le_max_right _ _).trans hmax)
  have e : F t z * G t z - f z * g z =
      F t z * (G t z - g z) + (F t z - f z) * g z := by ring
  rw [e]
  calc
    _ ≤ ‖F t z * (G t z - g z)‖ + ‖(F t z - f z) * g z‖ := norm_add_le _ _
    _ = ‖F t z‖ * ‖G t z - g z‖ + ‖F t z - f z‖ * ‖g z‖ := by
      rw [norm_mul, norm_mul]
    _ ≤ m * ‖G t z - g z‖ + ‖F t z - f z‖ * m :=
      add_le_add (mul_le_mul_of_nonneg_right hFt (norm_nonneg _))
        (mul_le_mul_of_nonneg_left hgz (norm_nonneg _))
    _ < m * δ + δ * m :=
      add_lt_add (mul_lt_mul_of_pos_left (hu z hz) hm)
        (mul_lt_mul_of_pos_right (ht z hz) hm)
    _ = ε := by
      rw [mul_comm m δ, hd']
      ring

private theorem slopeAdd (a b : ℝ → ℂ) (t : ℝ) :
    slope (fun s => a s + b s) 0 t = slope a 0 t + slope b 0 t := by
  change (t - 0)⁻¹ • (a t + b t - (a 0 + b 0)) =
    (t - 0)⁻¹ • (a t - a 0) + (t - 0)⁻¹ • (b t - b 0)
  have e : a t + b t - (a 0 + b 0) = (a t - a 0) + (b t - b 0) := by ring
  rw [e, smul_add]

private theorem slopeProduct (a b : ℝ → ℂ) (t : ℝ) :
    slope (fun s => a s * b s) 0 t =
      slope a 0 t * b 0 + a 0 * slope b 0 t +
        (t : ℂ) * (slope a 0 t * slope b 0 t) := by
  have h : (t : ℂ) * slope b 0 t + b 0 = b t := by
    change algebraMap ℝ ℂ t * slope b 0 t + b 0 = b t
    rw [← Algebra.smul_def]
    change t • ((t - 0)⁻¹ • (b t - b 0)) + b 0 = b t
    by_cases ht : t = 0
    · subst t
      rw [zero_smul, zero_add]
    · rw [sub_zero, smul_smul, mul_inv_cancel₀ ht, one_smul, sub_add_cancel]
  calc
    slope (fun s => a s * b s) 0 t =
        slope a 0 t * b t + a 0 * slope b 0 t := by
      change (t - 0)⁻¹ • (a t * b t - a 0 * b 0) =
        ((t - 0)⁻¹ • (a t - a 0)) * b t + a 0 * ((t - 0)⁻¹ • (b t - b 0))
      have e : a t * b t - a 0 * b 0 =
          (a t - a 0) * b t + a 0 * (b t - b 0) := by ring
      rw [e, smul_add, smul_mul_assoc, mul_smul_comm]
    _ = _ := by
      rw [← h]
      ring

private theorem slopeMul (hK : IsCompact K)
    (hF : UniformSlope K F f) (hG : UniformSlope K G g)
    (hF0 : ContinuousOn (F 0) K) (hG0 : ContinuousOn (G 0) K)
    (hf : ContinuousOn f K) (hg : ContinuousOn g K) :
    UniformSlope K (fun t z => F t z * G t z)
      (fun z => f z * G 0 z + F 0 z * g z) := by
  have h₁ := limitMul hK hF (limitFixed K (G 0)) hf hG0
  have h₂ := limitMul hK (limitFixed K (F 0)) hG hF0 hg
  have h₃ := limitMul hK (limitTime K) (limitMul hK hF hG hf hg)
    continuousOn_const (hf.mul hg)
  have h := limitAdd (limitAdd h₁ h₂) h₃
  intro ε he
  filter_upwards [h ε he] with t ht
  intro z hz
  rw [slopeProduct]
  simpa only [zero_mul, add_zero] using ht z hz

private theorem slopeSum (a : Fin n → ℝ → ℂ → ℂ) (b : Fin n → ℂ → ℂ)
    (h : ∀ k, UniformSlope K (a k) (b k)) (s : Finset (Fin n)) :
    UniformSlope K (fun t z => ∑ k ∈ s, a k t z) (fun z => ∑ k ∈ s, b k z) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    intro ε he
    refine Filter.Eventually.of_forall ?_
    intro t z hz
    change ‖(t - 0)⁻¹ • ((0 : ℂ) - 0) - 0‖ < ε
    simpa only [sub_zero, smul_zero, norm_zero] using he
  | @insert k s hk ih =>
    simp only [Finset.sum_insert hk]
    have u := limitAdd (h k) ih
    intro ε he
    filter_upwards [u ε he] with t ht
    intro z hz
    rw [slopeAdd]
    exact ht z hz

end Limits

variable {G : Type*} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
  {X ι Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  {j : CurveAtlas X ι} {C : GroupFrame G L n} {P : Principal C j Y}

private theorem chartContinuous {a : Table ι L} (ha : ∀ x, FormAt P id a x)
    (i : ι) {K : Set ℂ} (hK : K ⊆ (j.e i).target) (l : L →ₗ[ℂ] ℂ) :
    ContinuousOn (fun z => l (a i z)) K := by
  intro z hz
  have h := (ha ((j.e i).symm z)).smooth i ((j.e i).map_target (hK hz)) l
  rw [(j.e i).right_inv (hK hz)] at h
  exact h.continuousAt.continuousWithinAt

/-- The derivative of the Killing square, uniformly on every compact
coordinate set. No constancy of the principal operator is required. -/
theorem contractionSlope {a : ℝ → Table ι L} {v : Table ι L}
    (ha : HasSectionDeriv j a v 0) (h0 : ∀ x, FormAt P id (a 0) x)
    (hv : ∀ x, FormAt P id v x) (i : ι) (K : Set ℂ)
    (hK : IsCompact K) (hsub : K ⊆ (j.e i).target) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ t in 𝓝[≠] (0 : ℝ), ∀ z ∈ K,
      ‖slope (fun s => killingForm ℂ L (a s i z) (a s i z)) 0 t -
        (2 : ℂ) * killingForm ℂ L (v i z) (a 0 i z)‖ < ε := by
  change UniformSlope K (fun t z => killingForm ℂ L (a t i z) (a t i z))
    (fun z => (2 : ℂ) * killingForm ℂ L (v i z) (a 0 i z))
  have test (l : L →ₗ[ℂ] ℂ) :
      UniformSlope K (fun t z => l (a t i z)) (fun z => l (v i z)) := by
    intro ε he
    filter_upwards [ha i K hK hsub [] l ε he] with t ht
    intro z hz
    rw [← dist_eq_norm]
    exact ht z hz
  let B := C.B
  let F (k : Fin n) (t : ℝ) (z : ℂ) :=
    B.coord k (a t i z) * killingForm ℂ L (B k) (a t i z)
  let D (k : Fin n) (z : ℂ) :=
    B.coord k (v i z) * killingForm ℂ L (B k) (a 0 i z) +
    B.coord k (a 0 i z) * killingForm ℂ L (B k) (v i z)
  have hprod (k : Fin n) : UniformSlope K (F k) (D k) := by
    let l := killingForm ℂ L (B k)
    exact slopeMul hK (test (B.coord k)) (test l)
      (chartContinuous h0 i hsub (B.coord k)) (chartContinuous h0 i hsub l)
      (chartContinuous hv i hsub (B.coord k)) (chartContinuous hv i hsub l)
  have e₀ : (fun t z => killingForm ℂ L (a t i z) (a t i z)) =
      (fun t z => ∑ k, F k t z) := by
    funext t z
    exact killingExpansion B _ _
  have e₁ : (fun z => (2 : ℂ) * killingForm ℂ L (v i z) (a 0 i z)) =
      (fun z => ∑ k, D k z) := by
    funext z
    dsimp only [D]
    rw [Finset.sum_add_distrib, ← killingExpansion B (v i z) (a 0 i z),
      ← killingExpansion B (a 0 i z) (v i z), killingSwap (a 0 i z) (v i z), two_mul]
  rw [e₀, e₁]
  exact slopeSum F D hprod Finset.univ

end ComplexFiberBundle.Geometry.Energy.HiggsJets.QuadraticInvariant

end