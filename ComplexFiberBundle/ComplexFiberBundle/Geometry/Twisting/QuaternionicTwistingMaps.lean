import ComplexFiberBundle.Geometry.Hitchin.Variation.HitchinTwist
import Mathlib.Geometry.Manifold.MFDeriv.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-
Li–Sheng, arXiv:2602.13838v3, Lemma 6.12, line 2358.
This is the twisting-map calculation for Theorem 1.16 (= Theorem 6.32).
The construction of the moduli spaces and the nonabelian Hodge comparison
for arbitrary curve families remains a separate geometric problem.

We use the real tangent spaces of a smooth manifold. The metric is given
by its positive definite real inner products on those spaces. Only the
pointwise quaternionic and metric identities of the hyperkähler structure
are needed, so the calculation also holds without parallelism assumptions.
-/

namespace NzLean.VariationNonabelianHodgeStructure

open NonlinearHodge.PaperGeometry
open scoped Manifold ContDiff

set_option maxHeartbeats 2700000

private theorem spanFour {M : Type*} [AddCommGroup M] [Module ℝ M]
    {e i j k z : M} (hz : z ∈ Submodule.span ℝ ({e, i, j, k} : Set M)) :
    ∃ a b c d : ℝ, z = a • e + b • i + c • j + d • k := by
  induction hz using Submodule.span_induction with
  | mem x hx =>
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact ⟨1, 0, 0, 0, by simp⟩
    · exact ⟨0, 1, 0, 0, by simp⟩
    · exact ⟨0, 0, 1, 0, by simp⟩
    · exact ⟨0, 0, 0, 1, by simp⟩
  | zero => exact ⟨0, 0, 0, 0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, b, c, d, rfl⟩ := hx
    obtain ⟨a', b', c', d', rfl⟩ := hy
    refine ⟨a + a', b + b', c + c', d + d', ?_⟩
    simp only [add_smul]
    abel
  | smul t x _ hx =>
    obtain ⟨a, b, c, d, rfl⟩ := hx
    exact ⟨t * a, t * b, t * c, t * d, by simp only [smul_add, smul_smul]⟩

section Fiber

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

private theorem selfPairNonzero {v : V} (hv : v ≠ 0) :
    @inner ℝ V _ v v ≠ 0 := by
  intro h
  rw [inner_self_eq_zero] at h
  exact hv h

private theorem skewPair (J : V →ₗ[ℝ] V)
    (hJ : ∀ v, J (J v) = -v)
    (oJ : ∀ u v, @inner ℝ V _ (J u) (J v) = @inner ℝ V _ u v)
    (u v : V) : @inner ℝ V _ (J u) v = -(@inner ℝ V _ u (J v)) := by
  have h := oJ u (J v)
  rw [hJ, inner_neg_right] at h
  exact neg_eq_iff_eq_neg.mp h

private theorem diagonalZero (J : V →ₗ[ℝ] V)
    (hJ : ∀ v, J (J v) = -v)
    (oJ : ∀ u v, @inner ℝ V _ (J u) (J v) = @inner ℝ V _ u v)
    (v : V) : @inner ℝ V _ (J v) v = 0 := by
  have hs : @inner ℝ V _ v (J v) = @inner ℝ V _ (J v) v :=
    real_inner_comm _ _
  linarith only [skewPair J hJ oJ v v, hs]

-- Pair the intertwining identity with v and A v. Orthogonality of the
-- quaternionic translates of v extracts the two coefficient equalities.
private theorem readCoefficients (A B T : V →ₗ[ℝ] V)
    (hA : ∀ v, A (A v) = -v) (hB : ∀ v, B (B v) = -v)
    (anti : ∀ v, B (A v) = -(A (B v)))
    (oA : ∀ u v, @inner ℝ V _ (A u) (A v) = @inner ℝ V _ u v)
    (oB : ∀ u v, @inner ℝ V _ (B u) (B v) = @inner ℝ V _ u v)
    (a b c d : ℝ)
    (rep : ∀ w, T w = a • w + b • A w + c • B w + d • A (B w))
    (ht : ∀ w, T (A w) = B (T w))
    (v : V) (hv : v ≠ 0) : a = d ∧ b = c := by
  have ha := diagonalZero A hA oA v
  have hb := diagonalZero B hB oB v
  have hva : @inner ℝ V _ v (A v) = 0 := by
    rw [real_inner_comm, ha]
  have hba : @inner ℝ V _ (B v) (A v) = 0 := by
    have h₁ := skewPair A hA oA v (B v)
    have h₂ := skewPair B hB oB v (A v)
    rw [anti v, inner_neg_right, neg_neg] at h₂
    have h₃ : @inner ℝ V _ (A v) (B v) = @inner ℝ V _ (B v) (A v) :=
      real_inner_comm _ _
    linarith only [h₁, h₂, h₃]
  have hc : @inner ℝ V _ (A (B v)) v = 0 := by
    rw [skewPair A hA oA (B v) v, hba, neg_zero]
  have p := congrArg (fun z : V => @inner ℝ V _ z v) (ht v)
  have q := congrArg (fun z : V => @inner ℝ V _ z (A v)) (ht v)
  simp only [rep, map_add, map_smul, anti, map_neg, hA, hB, neg_neg,
    inner_add_left, real_inner_smul_left, inner_neg_left, oA,
    ha, hb, hc, hva, hba, neg_zero, mul_zero, zero_add, add_zero] at p q
  have nz := selfPairNonzero hv
  exact ⟨mul_right_cancel₀ nz q, mul_right_cancel₀ (neg_ne_zero.mpr nz) p⟩

-- The second identity is the bilinear form of the adjoint product in the
-- paper. Factoring through the existing normalized Hitchin twist also
-- establishes intertwining for every pair of real coefficients.
private theorem combinationLaws (A B : V →ₗ[ℝ] V)
    (hA : ∀ v, A (A v) = -v) (hB : ∀ v, B (B v) = -v)
    (anti : ∀ v, B (A v) = -(A (B v)))
    (oA : ∀ u v, @inner ℝ V _ (A u) (A v) = @inner ℝ V _ u v)
    (oB : ∀ u v, @inner ℝ V _ (B u) (B v) = @inner ℝ V _ u v)
    (a b : ℝ) :
    let F : V →ₗ[ℝ] V := a • (LinearMap.id + A.comp B) + b • (A + B)
    (∀ v, F (A v) = B (F v)) ∧
      ∀ u v, @inner ℝ V _ (F u) (F v) =
        2 * (a ^ 2 + b ^ 2) * @inner ℝ V _ u v := by
  intro F
  have fac (v : V) :
      F v = Real.sqrt 2 • HitchinTwist.twist A B (a • v + b • A v) := by
    change a • (v + A (B v)) + b • (A v + B v) =
      Real.sqrt 2 • ((Real.sqrt 2)⁻¹ •
        ((a • v + b • A v) + A (B (a • v + b • A v))))
    rw [smul_smul, mul_inv_cancel₀ (by positivity : Real.sqrt (2 : ℝ) ≠ 0),
      one_smul]
    simp only [map_add, map_smul, anti, map_neg, hA, neg_neg, smul_add]
    abel
  constructor
  · intro v
    have hlin : A (a • v + b • A v) = a • A v + b • A (A v) := by
      simp only [map_add, map_smul]
    rw [fac (A v), fac v, map_smul, ← hlin,
      HitchinTwist.twist_intertwines A B (hA := hA) (hB := hB) (anti := anti)]
  · intro u v
    rw [fac u, fac v, real_inner_smul_left, real_inner_smul_right,
      ← mul_assoc, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2),
      HitchinTwist.twist_preserves_inner A B hA hB anti oA oB]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, oA, skewPair A hA oA u v]
    ring

end Fiber

-- Equip a real tangent fibre with the norm induced by its given metric.
-- This keeps the original addition and scalar multiplication on the fibre.
private theorem metricFiberLaws {V : Type*} [AddCommGroup V] [Module ℝ V]
    (g : InnerProductSpace.Core ℝ V) (A B : V →ₗ[ℝ] V)
    (hA : ∀ v, A (A v) = -v) (hB : ∀ v, B (B v) = -v)
    (anti : ∀ v, B (A v) = -(A (B v)))
    (oA : ∀ u v, g.inner (A u) (A v) = g.inner u v)
    (oB : ∀ u v, g.inner (B u) (B v) = g.inner u v) :
    (∀ a b : ℝ,
      let F : V →ₗ[ℝ] V := a • (LinearMap.id + A.comp B) + b • (A + B)
      (∀ v, F (A v) = B (F v)) ∧
        ∀ u v, g.inner (F u) (F v) = 2 * (a ^ 2 + b ^ 2) * g.inner u v) ∧
    (∀ v : V, v ≠ 0 → g.inner v v ≠ 0 ∧
      ∀ (T : V →ₗ[ℝ] V) (a b c d : ℝ),
        (∀ w, T w = a • w + b • A w + c • B w + d • A (B w)) →
        (∀ w, T (A w) = B (T w)) → a = d ∧ b = c) := by
  let pre : PreInnerProductSpace.Core ℝ V := { g with }
  letI : NormedAddCommGroup V := g.toNormedAddCommGroup
  letI : InnerProductSpace ℝ V := InnerProductSpace.ofCore pre
  constructor
  · intro a b
    exact combinationLaws A B hA hB anti oA oB a b
  · intro v hv
    refine ⟨selfPairNonzero hv, ?_⟩
    intro T a b c d rep ht
    exact readCoefficients A B T hA hB anti oA oB a b c d rep ht v hv

-- Select the angle in the half-open interval, reflecting the arccosine
-- angle for points in the lower semicircle.
private theorem unitCircleAngle (x y : ℝ) (h : x ^ 2 + y ^ 2 = 1) :
    ∃ θ ∈ Set.Ico (0 : ℝ) (2 * Real.pi),
      Real.cos θ = x ∧ Real.sin θ = y := by
  have hl : -1 ≤ x := by
    nlinarith only [h, sq_nonneg y, sq_nonneg (x + 1)]
  have hr : x ≤ 1 := by
    nlinarith only [h, sq_nonneg y, sq_nonneg (x - 1)]
  let t := Real.arccos x
  have h0 : 0 ≤ t := by apply Real.arccos_nonneg
  have hp : t ≤ Real.pi := by apply Real.arccos_le_pi
  have hc : Real.cos t = x := Real.cos_arccos hl hr
  have hs : 0 ≤ Real.sin t := Real.sin_nonneg_of_nonneg_of_le_pi h0 hp
  have trig := Real.sin_sq_add_cos_sq t
  rw [hc] at trig
  have hz : (Real.sin t - y) * (Real.sin t + y) = 0 := by
    nlinarith only [h, trig]
  have sides := mul_eq_zero.mp hz
  rcases le_or_gt 0 y with hy | hy
  · refine ⟨t, ⟨h0, ?_⟩, hc, ?_⟩
    · linarith only [hp, Real.pi_pos]
    · rcases sides with h' | h' <;> linarith only [h', hs, hy]
  · have hn : Real.sin t = -y := by
      rcases sides with h' | h' <;> linarith only [h', hs, hy]
    have ht : 0 < t := by
      apply lt_of_le_of_ne h0
      intro he
      rw [← he, Real.sin_zero] at hn
      linarith only [hn, hy]
    refine ⟨2 * Real.pi - t, ⟨?_, ?_⟩, ?_, ?_⟩
    · linarith only [hp, Real.pi_pos]
    · linarith only [ht]
    · rw [Real.cos_sub, Real.cos_two_pi, Real.sin_two_pi, hc]
      ring
    · rw [Real.sin_sub, Real.sin_two_pi, Real.cos_two_pi, hn]
      ring

private theorem angleOfNorm (a b : ℝ) (h : 2 * (a ^ 2 + b ^ 2) = 1) :
    ∃ θ ∈ Set.Ico (0 : ℝ) (2 * Real.pi),
      a = (Real.sqrt 2)⁻¹ * Real.cos θ ∧
      b = (Real.sqrt 2)⁻¹ * Real.sin θ := by
  have hu : (Real.sqrt 2 * a) ^ 2 + (Real.sqrt 2 * b) ^ 2 = 1 := by
    rw [mul_pow, mul_pow, ← mul_add,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    exact h
  obtain ⟨θ, hθ, hc, hs⟩ := unitCircleAngle _ _ hu
  have nz : Real.sqrt 2 ≠ 0 := by positivity
  refine ⟨θ, hθ, ?_, ?_⟩
  · rw [hc, ← mul_assoc, inv_mul_cancel₀ nz, one_mul]
  · rw [hs, ← mul_assoc, inv_mul_cancel₀ nz, one_mul]

private theorem angleNorm (θ : ℝ) :
    2 * (((Real.sqrt 2)⁻¹ * Real.cos θ) ^ 2 +
      ((Real.sqrt 2)⁻¹ * Real.sin θ) ^ 2) = 1 := by
  rw [mul_pow, mul_pow, ← mul_add, inv_pow,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
    add_comm (Real.cos θ ^ 2) (Real.sin θ ^ 2), Real.sin_sq_add_cos_sq]
  norm_num

/-- Lemma 6.12 on the real tangent bundle. The third complex structure is
C = A composed with B. The span is taken over the real numbers in the
space of endomorphism fields, so both coefficients and the angle are
global. The final conjunct verifies the entire parametrized family.
In rank zero the normalized coefficients are chosen existentially because
the representation of the zero endomorphism is nonunique. -/
theorem lemma612QuaternionicTwistingMaps
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace H Y] [IsManifold I ∞ Y]
    (g : (x : Y) → InnerProductSpace.Core ℝ (TangentSpace I x))
    (A B β : (x : Y) → TangentSpace I x →ₗ[ℝ] TangentSpace I x)
    (hA : ∀ (x : Y) (v : TangentSpace I x), A x (A x v) = -v)
    (hB : ∀ (x : Y) (v : TangentSpace I x), B x (B x v) = -v)
    (anti : ∀ (x : Y) (v : TangentSpace I x), B x (A x v) = -(A x (B x v)))
    (oA : ∀ (x : Y) (u v : TangentSpace I x),
      (g x).inner (A x u) (A x v) = (g x).inner u v)
    (oB : ∀ (x : Y) (u v : TangentSpace I x),
      (g x).inner (B x u) (B x v) = (g x).inner u v) :
    let e : (x : Y) → TangentSpace I x →ₗ[ℝ] TangentSpace I x :=
      fun _ => LinearMap.id
    let C : (x : Y) → TangentSpace I x →ₗ[ℝ] TangentSpace I x :=
      fun x => (A x).comp (B x)
    let S := Submodule.span ℝ ({e, A, B, C} :
      Set ((x : Y) → TangentSpace I x →ₗ[ℝ] TangentSpace I x))
    let inter := fun (F : (x : Y) → TangentSpace I x →ₗ[ℝ] TangentSpace I x) =>
      ∀ (x : Y) (v : TangentSpace I x), F x (A x v) = B x (F x v)
    let iso := fun (F : (x : Y) → TangentSpace I x →ₗ[ℝ] TangentSpace I x) =>
      ∀ (x : Y) (u v : TangentSpace I x),
        (g x).inner (F x u) (F x v) = (g x).inner u v
    let family := fun θ : ℝ => (Real.sqrt 2)⁻¹ •
      (Real.cos θ • (e + C) + Real.sin θ • (A + B))
    (β ∈ S → inter β →
      ∃ c₁ c₂ : ℝ, β = c₁ • (e + C) + c₂ • (A + B) ∧
        (iso β → 2 * (c₁ ^ 2 + c₂ ^ 2) = 1 ∧
          ∃ θ ∈ Set.Ico (0 : ℝ) (2 * Real.pi),
            c₁ = (Real.sqrt 2)⁻¹ * Real.cos θ ∧
            c₂ = (Real.sqrt 2)⁻¹ * Real.sin θ ∧ β = family θ)) ∧
    (∀ θ ∈ Set.Ico (0 : ℝ) (2 * Real.pi),
      family θ ∈ S ∧ inter (family θ) ∧ iso (family θ)) := by
  intro e C S inter iso family
  have laws (x : Y) :=
    metricFiberLaws (g x) (A x) (B x) (hA x) (hB x) (anti x) (oA x) (oB x)
  have familyEq (θ : ℝ) : family θ =
      ((Real.sqrt 2)⁻¹ * Real.cos θ) • (e + C) +
      ((Real.sqrt 2)⁻¹ * Real.sin θ) • (A + B) := by
    change (Real.sqrt 2)⁻¹ • (Real.cos θ • (e + C) + Real.sin θ • (A + B)) = _
    rw [smul_add, smul_smul, smul_smul]
  constructor
  · intro hmem hi
    have reduced : ∃ p q : ℝ, β = p • (e + C) + q • (A + B) ∧
        (iso β → 2 * (p ^ 2 + q ^ 2) = 1) := by
      by_cases h : ∃ (x : Y) (v : TangentSpace I x), v ≠ 0
      · obtain ⟨x, v, hv⟩ := h
        obtain ⟨nz, extract⟩ := (laws x).2 v hv
        obtain ⟨a, b, c, d, hr⟩ :=
          spanFour (e := e) (i := A) (j := B) (k := C) (z := β) hmem
        have hrv (w : TangentSpace I x) :
            β x w = a • w + b • A x w + c • B x w + d • A x (B x w) := by
          rw [hr] <;> rfl
        obtain ⟨had, hbc⟩ := extract (β x) a b c d hrv (hi x)
        have form : β = a • (e + C) + b • (A + B) := by
          rw [hr, ← had, ← hbc]
          simp only [smul_add]
          abel
        refine ⟨a, b, form, ?_⟩
        intro hg
        have hp := hg x v v
        rw [form] at hp
        have hs := ((laws x).1 a b).2 v v
        apply mul_right_cancel₀ nz
        rw [one_mul]
        exact hs.symm.trans hp
      · -- Every tangent vector is zero, including the empty-base case.
        have zero (x : Y) (v : TangentSpace I x) : v = 0 := by
          by_contra hv
          exact h ⟨x, v, hv⟩
        refine ⟨(Real.sqrt 2)⁻¹, 0, ?_, ?_⟩
        · funext x
          apply LinearMap.ext
          intro v
          exact (zero x (β x v)).trans (zero x _).symm
        · intro _
          simpa only [Real.cos_zero, Real.sin_zero, mul_one, mul_zero]
            using angleNorm 0
    obtain ⟨p, q, form, norm⟩ := reduced
    refine ⟨p, q, form, ?_⟩
    intro hg
    have hn := norm hg
    obtain ⟨θ, hθ, hp, hq⟩ := angleOfNorm p q hn
    refine ⟨hn, θ, hθ, hp, hq, ?_⟩
    rw [form, familyEq θ, hp, hq]
  · intro θ _
    let p := (Real.sqrt 2)⁻¹ * Real.cos θ
    let q := (Real.sqrt 2)⁻¹ * Real.sin θ
    have hf : family θ = p • (e + C) + q • (A + B) := familyEq θ
    rw [hf]
    refine ⟨?_, ?_, ?_⟩
    · have inc : ({e, A, B, C} :
          Set ((x : Y) → TangentSpace I x →ₗ[ℝ] TangentSpace I x)) ⊆ S :=
        Submodule.subset_span
      have he : e ∈ S := inc (by simp)
      have ha : A ∈ S := inc (by simp)
      have hb : B ∈ S := inc (by simp)
      have hc : C ∈ S := inc (by simp)
      exact S.add_mem (S.smul_mem p (S.add_mem he hc))
        (S.smul_mem q (S.add_mem ha hb))
    · intro x v
      exact ((laws x).1 p q).1 v
    · intro x u v
      have hn : 2 * (p ^ 2 + q ^ 2) = 1 := angleNorm θ
      have hs := ((laws x).1 p q).2 u v
      rw [hn, one_mul] at hs
      exact hs

end NzLean.VariationNonabelianHodgeStructure
