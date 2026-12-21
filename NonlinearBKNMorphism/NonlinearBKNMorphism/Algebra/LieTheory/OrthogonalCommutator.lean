import Mathlib.Algebra.Lie.Killing
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace ComplexFiberBundle.Algebra.LieGroups

noncomputable section

open LieAlgebra

/- Li–Sheng, Associated bundles, Definition 2.34, line 1051.
The orthogonal expansion below retains the squared lengths of the basis
vectors. This gives the trace formula without choosing a new norm on the
underlying Lie algebra. -/

lemma traceBasisSum {𝕜 : Type*} [Field 𝕜] {V : Type*} [AddCommGroup V]
    [Module 𝕜 V] [FiniteDimensional 𝕜 V] {ι : Type*} [Fintype ι]
    (b : Module.Basis ι 𝕜 V) (T : Module.End 𝕜 V) :
    LinearMap.trace 𝕜 V T = ∑ i, b.repr (T (b i)) i := by
  classical
  have h : LinearMap.trace 𝕜 V T = Matrix.trace (LinearMap.toMatrix b b T) := by
    apply LinearMap.trace_eq_matrix_trace
  rw [h]
  simp [Matrix.trace, LinearMap.toMatrix_apply]

section Orthogonal

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

private def HasExpansion (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (W : Submodule ℝ V) : Prop :=
  ∃ s : Finset V, (∀ u ∈ s, u ∈ W ∧ u ≠ 0) ∧
    ∀ x ∈ W, (∑ u ∈ s, ((B u u)⁻¹ * B u x) • u) = x

private lemma orthogonalExpansion (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (hsym : ∀ x y, B x y = B y x) (hp : ∀ x, x ≠ 0 → 0 < B x x)
    (W : Submodule ℝ V) : HasExpansion B W := by
  classical
  suffices aux : ∀ n : ℕ, ∀ U : Submodule ℝ V,
      Module.finrank ℝ U < n → HasExpansion B U by
    exact aux _ W (Nat.lt_succ_self _)
  intro n
  induction n with
  | zero =>
    intro U hU
    exact (Nat.not_lt_zero _ hU).elim
  | succ n ih =>
    intro U hU
    by_cases hn : ∃ a ∈ U, a ≠ (0 : V)
    · obtain ⟨a, ha, ha0⟩ := hn
      let T := U ⊓ LinearMap.ker (B a)
      have hne := (hp a ha0).ne'
      have hlt : T < U := by
        refine lt_of_le_not_ge inf_le_left ?_
        intro h
        exact hne (show B a a = 0 from (h ha).2)
      have hd : Module.finrank ℝ T < n :=
        lt_of_lt_of_le (Submodule.finrank_lt_finrank_of_lt hlt) (Nat.le_of_lt_succ hU)
      obtain ⟨s, hs, hrep⟩ := ih T hd
      have hnot : a ∉ s := by
        intro h
        exact hne (show B a a = 0 from (hs a h).1.2)
      refine ⟨insert a s, ?_, ?_⟩
      · intro u hu
        rcases Finset.mem_insert.mp hu with rfl | h
        · exact ⟨ha, ha0⟩
        · exact ⟨(hs u h).1.1, (hs u h).2⟩
      · intro x hx
        let t := (B a a)⁻¹ * B a x
        have hv : x - t • a ∈ T := by
          refine ⟨U.sub_mem hx (U.smul_mem t ha), ?_⟩
          change B a (x - t • a) = 0
          rw [map_sub, map_smul, smul_eq_mul]
          dsimp only [t]
          rw [mul_comm ((B a a)⁻¹ * B a x), ← mul_assoc, mul_inv_cancel₀ hne,
            one_mul, sub_self]
        have he : (∑ u ∈ s, ((B u u)⁻¹ * B u x) • u) = x - t • a := by
          refine Eq.trans ?_ (hrep _ hv)
          apply Finset.sum_congr rfl
          intro u hu
          have ho : B u a = 0 := (hsym u a).trans (show B a u = 0 from (hs u hu).1.2)
          rw [map_sub, map_smul, ho, smul_zero, sub_zero]
        rw [Finset.sum_insert hnot, he]
        change t • a + (x - t • a) = x
        rw [add_comm, sub_add_cancel]
    · refine ⟨∅, by simp, ?_⟩
      intro x hx
      have hz : x = 0 := by
        by_contra h
        exact hn ⟨x, hx, h⟩
      rw [Finset.sum_empty, hz]

private lemma orthogonalProjection (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (hsym : ∀ x y, B x y = B y x) (hp : ∀ x, x ≠ 0 → 0 < B x x)
    (W : Submodule ℝ V) (x : V) :
    ∃ y ∈ W, ∀ z ∈ W, B (x - y) z = 0 := by
  classical
  obtain ⟨s, hs, hrep⟩ := orthogonalExpansion B hsym hp W
  let y := ∑ u ∈ s, ((B u u)⁻¹ * B u x) • u
  have hy : y ∈ W := W.sum_mem fun u hu => W.smul_mem _ (hs u hu).1
  refine ⟨y, hy, ?_⟩
  intro z hz
  have he : B z y = B x z := by
    calc
      B z y = ∑ u ∈ s, ((B u u)⁻¹ * B u x) * B z u := by
        simp only [y, map_sum, map_smul, smul_eq_mul]
      _ = ∑ u ∈ s, ((B u u)⁻¹ * B u z) * B x u := by
        apply Finset.sum_congr rfl
        intro u _
        rw [hsym z u, hsym x u]
        ring
      _ = B x z := by
        simpa only [map_sum, map_smul, smul_eq_mul] using congrArg (B x) (hrep z hz)
  rw [map_sub, LinearMap.sub_apply, hsym y z, he, sub_self]

private lemma traceFromExpansion (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (s : Finset V)
    (h : ∀ x : V, (∑ u ∈ s, ((B u u)⁻¹ * B u x) • u) = x)
    (T : Module.End ℝ V) :
    LinearMap.trace ℝ V T = ∑ u ∈ s, (B u u)⁻¹ * B u (T u) := by
  classical
  let a := Module.finBasis ℝ V
  rw [traceBasisSum a]
  trans ∑ i, ∑ u ∈ s, ((B u u)⁻¹ * B u (a i)) * a.repr (T u) i
  · apply Finset.sum_congr rfl
    intro i _
    have hi := congrArg (a.coord i) (congrArg T (h (a i)))
    simp only [map_sum, map_smul, smul_eq_mul] at hi
    exact hi.symm
  · rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro u _
    have hu := congrArg (B u) (a.sum_repr (T u))
    simp only [map_sum, map_smul, smul_eq_mul] at hu
    rw [← hu, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring

private lemma skewSquareTrace (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (hsym : ∀ x y, B x y = B y x) (hp : ∀ x, x ≠ 0 → 0 < B x x)
    (T : Module.End ℝ V) (hsk : ∀ x y, B (T x) y + B x (T y) = 0)
    (hne : ∃ x, T x ≠ 0) : LinearMap.trace ℝ V (T * T) < 0 := by
  classical
  obtain ⟨s, hs, he⟩ := orthogonalExpansion B hsym hp ⊤
  have hrep (x : V) : (∑ u ∈ s, ((B u u)⁻¹ * B u x) • u) = x :=
    he x (Submodule.mem_top)
  have hw : ∃ u ∈ s, T u ≠ 0 := by
    by_contra h
    obtain ⟨x, hx⟩ := hne
    apply hx
    have ht := congrArg T (hrep x)
    rw [map_sum] at ht
    refine ht.symm.trans (Finset.sum_eq_zero ?_)
    intro u hu
    have hz : T u = 0 := by
      by_contra hn
      exact h ⟨u, hu, hn⟩
    rw [map_smul, hz, smul_zero]
  have hsq (u : V) : B u ((T * T) u) = -B (T u) (T u) := by
    change B u (T (T u)) = _
    linarith only [hsk u (T u)]
  rw [traceFromExpansion B s hrep, ← neg_pos, ← Finset.sum_neg_distrib]
  simp only [hsq, mul_neg, neg_neg]
  apply Finset.sum_pos'
  · intro u hu
    have h : 0 ≤ B (T u) (T u) := by
      by_cases heq : T u = 0
      · simp only [heq, map_zero, LinearMap.zero_apply, le_refl]
      · exact (hp _ heq).le
    exact mul_nonneg (inv_pos.mpr (hp u (hs u hu).2)).le h
  · obtain ⟨u, hu, htu⟩ := hw
    exact ⟨u, hu, mul_pos (inv_pos.mpr (hp u (hs u hu).2)) (hp _ htu)⟩

private def pullForm {U : Type*} [AddCommGroup U] [Module ℝ U]
    (f : U →ₗ[ℝ] V) (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) : U →ₗ[ℝ] U →ₗ[ℝ] ℝ where
  toFun x := (B (f x)).comp f
  map_add' := by
    intro x y
    apply LinearMap.ext
    intro z
    change B (f (x + y)) (f z) = B (f x) (f z) + B (f y) (f z)
    rw [map_add, map_add, LinearMap.add_apply]
  map_smul' := by
    intro r x
    apply LinearMap.ext
    intro z
    change B (f (r • x)) (f z) = r • B (f x) (f z)
    rw [map_smul, map_smul, LinearMap.smul_apply]

end Orthogonal

/-- The ideal spanned over the ground field by all brackets. -/
def commutatorIdeal (V : Type*) [LieRing V] [LieAlgebra ℝ V] : LieIdeal ℝ V :=
  ⟨Submodule.span ℝ (Set.range fun p : V × V => ⁅p.1, p.2⁆), by
    intro x y _
    exact Submodule.subset_span ⟨(x, y), rfl⟩⟩

/-- The two ideals form an internal direct sum. The Killing form here
is computed on the commutator ideal itself. -/
theorem orthogonalCommutator {V : Type*} [LieRing V] [LieAlgebra ℝ V]
    [FiniteDimensional ℝ V] (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (hsym : ∀ x y, B x y = B y x) (hp : ∀ x, x ≠ 0 → 0 < B x x)
    (hsk : ∀ x y z : V, B ⁅x, y⁆ z + B y ⁅x, z⁆ = 0) :
    IsCompl (center ℝ V) (commutatorIdeal V) ∧
      ∀ x : commutatorIdeal V, x ≠ 0 → killingForm ℝ (commutatorIdeal V) x x < 0 := by
  let M := commutatorIdeal V
  let Z := center ℝ V
  have hm (x y : V) : ⁅x, y⁆ ∈ M := by
    change ⁅x, y⁆ ∈ Submodule.span ℝ (Set.range fun p : V × V => ⁅p.1, p.2⁆)
    exact Submodule.subset_span ⟨(x, y), rfl⟩
  have ho (z : V) : z ∈ Z ↔ ∀ y ∈ M, B z y = 0 := by
    constructor
    · intro hz
      change ∀ x : V, ⁅x, z⁆ = 0 at hz
      have hle : Submodule.span ℝ (Set.range fun p : V × V => ⁅p.1, p.2⁆) ≤
          LinearMap.ker (B z) := by
        apply Submodule.span_le.mpr
        rintro _ ⟨⟨a, b⟩, rfl⟩
        change B z ⁅a, b⁆ = 0
        simpa only [hz a, map_zero, LinearMap.zero_apply, zero_add] using hsk a z b
      exact fun y hy => hle hy
    · intro hz
      change ∀ x : V, ⁅x, z⁆ = 0
      intro x
      by_contra hn
      have h := hsk x z ⁅x, z⁆
      rw [hz _ (hm x ⁅x, z⁆), add_zero] at h
      exact (hp _ hn).ne' h
  have hboth (x : V) (hz : x ∈ Z) (hx : x ∈ M) : x = 0 := by
    by_contra hn
    exact (hp x hn).ne' ((ho x).mp hz x hx)
  have hsplit (x : V) : ∃ y ∈ M, x - y ∈ Z := by
    obtain ⟨y, hy, he⟩ := orthogonalProjection B hsym hp M.toSubmodule x
    exact ⟨y, hy, (ho (x - y)).mpr he⟩
  have hd : Disjoint Z M := by
    apply disjoint_iff.mpr
    apply bot_unique
    intro x hx
    exact hboth x hx.1 hx.2
  have hc : Codisjoint Z M := by
    apply codisjoint_iff.mpr
    apply top_unique
    intro x _
    obtain ⟨y, hy, hz⟩ := hsplit x
    have h₁ : Z ≤ Z ⊔ M := le_sup_left
    have h₂ : M ≤ Z ⊔ M := le_sup_right
    have h : x - y + y ∈ Z ⊔ M := (Z ⊔ M).add_mem (h₁ hz) (h₂ hy)
    simpa only [sub_add_cancel] using h
  refine ⟨⟨hd, hc⟩, ?_⟩
  intro x hx
  let T : Module.End ℝ M := LieModule.toEnd ℝ M M x
  have hT : ∃ y : M, T y ≠ 0 := by
    by_contra hall
    have hz : (x : V) ∈ Z := by
      change ∀ y : V, ⁅y, (x : V)⁆ = 0
      intro y
      obtain ⟨v, hv, hcv⟩ := hsplit y
      have ht : T (⟨v, hv⟩ : M) = 0 := by
        by_contra hn
        exact hall ⟨_, hn⟩
      have hval : ⁅(x : V), v⁆ = 0 := congrArg (fun a : M => (a : V)) ht
      have hcent : ∀ a : V, ⁅a, y - v⁆ = 0 := hcv
      have hy := hcent (x : V)
      rw [lie_sub, hval, sub_zero] at hy
      have he := lie_self (y + (x : V))
      rw [add_lie, lie_add, lie_add] at he
      simpa only [lie_self, hy, zero_add, add_zero] using he
    exact hx (Subtype.ext (hboth (x : V) hz x.property))
  let j : M →ₗ[ℝ] V := M.toSubmodule.subtype
  let b := pullForm j B
  have hpb (y : M) (hy : y ≠ 0) : 0 < b y y :=
    hp (y : V) (fun h => hy (Subtype.ext h))
  have hsb (y z : M) : b (T y) z + b y (T z) = 0 :=
    hsk (x : V) (y : V) (z : V)
  exact skewSquareTrace b (fun y z => hsym (y : V) (z : V)) hpb T hsb hT

end

end ComplexFiberBundle.Algebra.LieGroups
