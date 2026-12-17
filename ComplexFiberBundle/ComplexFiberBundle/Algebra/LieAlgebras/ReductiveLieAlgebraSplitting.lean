import Mathlib.Algebra.Lie.Semisimple.Defs
import Mathlib.Algebra.Lie.Weights.Linear
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

namespace NzLean.HolomorphicConnections

open LieAlgebra

noncomputable section

/- Nonlinear Riemann-Hilbert correspondence, proof of Lemma 3.23,
near line 1455. We establish the central-radical case of Levi
splitting using the adjoint trace pairing. Perfectness of the
semisimple complement and centrality identify it with the derived
ideal. Addition then gives the required Lie algebra isomorphism. -/

section Linear

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

private def nilSpace (T : Module.End ℂ V) : Submodule ℂ V where
  carrier := {x | ∃ n : ℕ, (T ^ n) x = 0}
  zero_mem' := ⟨0, map_zero (T ^ 0)⟩
  add_mem' := by
    rintro x y ⟨m, hx⟩ ⟨n, hy⟩
    refine ⟨m + n, ?_⟩
    have hx' : (T ^ (m + n)) x = 0 := by
      rw [Nat.add_comm m n, pow_add]
      change (T ^ n) ((T ^ m) x) = 0
      rw [hx, map_zero]
    rw [map_add, hx', zero_add, pow_add]
    change (T ^ m) ((T ^ n) y) = 0
    rw [hy, map_zero]
  smul_mem' := by
    rintro c x ⟨n, hx⟩
    refine ⟨n, ?_⟩
    rw [map_smul, hx, smul_zero]

private lemma nilRec {T : Module.End ℂ V} {x : V} (hx : x ∈ nilSpace T)
    (P : V → Prop) (h0 : P 0)
    (step : ∀ y, y ∈ nilSpace T → P (T y) → P y) : P x := by
  have aux : ∀ n : ℕ, ∀ y : V, (T ^ n) y = 0 → P y := by
    intro n
    induction n with
    | zero =>
      intro y hy
      rw [pow_zero] at hy
      change y = 0 at hy
      rw [hy]
      exact h0
    | succ n ih =>
      intro y hy
      apply step y ⟨n + 1, hy⟩
      rw [pow_succ] at hy
      exact ih (T y) hy
  obtain ⟨n, hn⟩ := hx
  exact aux n x hn

private lemma nilPreimage {T : Module.End ℂ V} {x : V}
    (hx : T x ∈ nilSpace T) : x ∈ nilSpace T := by
  obtain ⟨n, hn⟩ := hx
  refine ⟨n + 1, ?_⟩
  rw [pow_succ]
  exact hn

private def shiftOp (A : Module.End ℂ V) (a : ℂ) : Module.End ℂ V :=
  A - a • (1 : Module.End ℂ V)

private lemma shiftVal (A : Module.End ℂ V) (a : ℂ) (x : V) :
    shiftOp A a x = A x - a • x := rfl

private def rootSpan (A : Module.End ℂ V) : Submodule ℂ V :=
  Submodule.span ℂ {x : V | ∃ a : ℂ, x ∈ nilSpace (shiftOp A a)}

private lemma oldPlus {W : Submodule ℂ V} {v x : V}
    (hx : x ∈ W ⊔ Submodule.span ℂ ({v} : Set V)) :
    ∃ w ∈ W, ∃ c : ℂ, w + c • v = x := by
  obtain ⟨w, hw, z, hz, rfl⟩ := Submodule.mem_sup.mp hx
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hz
  exact ⟨w, hw, c, rfl⟩

private lemma newIn (W : Submodule ℂ V) (v : V) :
    v ∈ W ⊔ Submodule.span ℂ ({v} : Set V) := by
  have h : Submodule.span ℂ ({v} : Set V) ≤
      W ⊔ Submodule.span ℂ ({v} : Set V) := le_sup_right
  apply h
  apply Submodule.subset_span
  rfl

private lemma outside {U W : Submodule ℂ V} (h : U < W) :
    ∃ x ∈ W, x ∉ U := by
  classical
  by_contra hn
  apply h.not_ge
  intro x hx
  by_contra hx'
  exact hn ⟨x, hx, hx'⟩

private lemma shiftOff {A : Module.End ℂ V} {a b : ℂ}
    {W U : Submodule ℂ V} (hWU : W ≤ U)
    (hs : ∀ x ∈ U, shiftOp A a x ∈ W) (hne : a ≠ b)
    {x : V} (hg : x ∈ nilSpace (shiftOp A b)) (hx : x ∈ U) : x ∈ W := by
  refine nilRec hg (fun z => z ∈ U → z ∈ W) (fun _ => W.zero_mem) ?_ hx
  intro z _ ih hz
  have he : shiftOp A b z = shiftOp A a z + (a - b) • z := by
    rw [shiftVal, shiftVal, sub_smul, sub_add_sub_cancel]
  have h : shiftOp A b z ∈ W := by
    apply ih
    rw [he]
    exact U.add_mem (hWU (hs z hz)) (U.smul_mem (a - b) hz)
  rw [he] at h
  have hc := W.sub_mem h (hs z hz)
  rw [add_sub_cancel_left] at hc
  have ht := W.smul_mem (a - b)⁻¹ hc
  rw [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hne), one_smul] at ht
  exact ht

variable [FiniteDimensional ℂ V]

private lemma maximalSpace (P : Submodule ℂ V → Prop) (h0 : P ⊥) :
    ∃ U, P U ∧ ∀ W, P W → U ≤ W → W ≤ U := by
  classical
  by_contra hn
  have grow : ∀ n : ℕ, ∃ U, P U ∧ n ≤ Module.finrank ℂ U := by
    intro n
    induction n with
    | zero => exact ⟨⊥, h0, Nat.zero_le _⟩
    | succ n ih =>
      obtain ⟨U, hU, hdim⟩ := ih
      have hex : ∃ W, P W ∧ U < W := by
        by_contra h
        apply hn
        refine ⟨U, hU, ?_⟩
        intro W hW hle
        by_contra hne
        exact h ⟨W, hW, lt_of_le_not_ge hle hne⟩
      obtain ⟨W, hW, hlt⟩ := hex
      exact ⟨W, hW, Nat.succ_le_of_lt (lt_of_le_of_lt hdim
        (Submodule.finrank_lt_finrank_of_lt hlt))⟩
  obtain ⟨U, _, hu⟩ := grow (Module.finrank ℂ V + 1)
  exact Nat.not_succ_le_self _ (hu.trans (Submodule.finrank_le U))

private lemma dualZero {v : V}
    (h : ∀ f : Module.Dual ℂ V, f v = 0) : v = 0 := by
  first
  | apply (Module.evalEquiv ℂ V).injective
    rw [map_zero]
    apply LinearMap.ext
    intro f
    exact h f
  | let b := Module.finBasis ℂ V
    apply b.repr.injective
    rw [map_zero]
    apply Finsupp.ext
    intro i
    exact h (b.coord i)

private lemma quotientZero (W : Submodule ℂ V) (x : V) :
    W.mkQ x = 0 ↔ x ∈ W := by
  rw [← LinearMap.mem_ker, Submodule.ker_mkQ]

private lemma memByDual {U : Submodule ℂ V} {v : V}
    (h : ∀ f : Module.Dual ℂ V, (∀ u ∈ U, f u = 0) → f v = 0) : v ∈ U := by
  apply (quotientZero U v).mp
  apply dualZero
  intro f
  apply h (f.comp U.mkQ)
  intro u hu
  change f (U.mkQ u) = 0
  rw [(quotientZero U u).mpr hu, map_zero]

private lemma evaluationPoint (g : Module.Dual ℂ (Module.Dual ℂ V)) :
    ∃ x : V, ∀ f : Module.Dual ℂ V, g f = f x := by
  classical
  first
  | obtain ⟨x, rfl⟩ := (Module.evalEquiv ℂ V).surjective g
    exact ⟨x, fun _ => rfl⟩
  | let b := Module.finBasis ℂ V
    refine ⟨∑ i, g (b.coord i) • b i, ?_⟩
    intro f
    have he : (∑ i, f (b i) • b.coord i) = f := by
      apply b.ext
      intro j
      simp [LinearMap.sum_apply, Module.Basis.coord_apply, Finsupp.single_apply]
    calc
      g f = g (∑ i, f (b i) • b.coord i) := congrArg g he.symm
      _ = f (∑ i, g (b.coord i) • b i) := by
        rw [map_sum, map_sum]
        apply Finset.sum_congr rfl
        intro i _
        simp only [map_smul, smul_eq_mul, mul_comm]

private lemma rangeByTranspose (B : V →ₗ[ℂ] Module.Dual ℂ V)
    (f : Module.Dual ℂ V)
    (h : ∀ x : V, (∀ y : V, B y x = 0) → f x = 0) :
    f ∈ LinearMap.range B := by
  apply memByDual
  intro g hg
  obtain ⟨x, hx⟩ := evaluationPoint g
  rw [hx f]
  apply h x
  intro y
  exact (hx (B y)).symm.trans (hg (B y) (LinearMap.mem_range.mpr ⟨y, rfl⟩))

private lemma separatingUnit {W : Submodule ℂ V} {v : V} (hv : v ∉ W) :
    ∃ f : Module.Dual ℂ V, (∀ w ∈ W, f w = 0) ∧ f v = 1 := by
  classical
  have hex : ∃ f : Module.Dual ℂ V, (∀ w ∈ W, f w = 0) ∧ f v ≠ 0 := by
    by_contra hn
    apply hv
    apply memByDual
    intro f hf
    by_contra h
    exact hn ⟨f, hf, h⟩
  obtain ⟨f, hf, hfv⟩ := hex
  refine ⟨(f v)⁻¹ • f, ?_, ?_⟩
  · intro w hw
    change (f v)⁻¹ * f w = 0
    rw [hf w hw, mul_zero]
  · exact inv_mul_cancel₀ hfv

/- Stabilization of the images on W lifts an eigenvector modulo W
 to a generalized eigenvector in the original space. -/
private lemma adjustVector (W : Submodule ℂ V) (B : Module.End ℂ V)
    (hs : ∀ w ∈ W, B w ∈ W) {x : V} (hx : B x ∈ W) :
    ∃ w ∈ W, x - w ∈ nilSpace B := by
  classical
  let p : ℕ → Prop := fun d => ∃ n : ℕ, Module.finrank ℂ (W.map (B ^ n)) = d
  have hp : ∃ d, p d := ⟨Module.finrank ℂ (W.map (B ^ 0)), 0, rfl⟩
  obtain ⟨n, hn⟩ := Nat.find_spec hp
  have hmin : Module.finrank ℂ (W.map (B ^ n)) ≤
      Module.finrank ℂ (W.map (B ^ (n + 1))) := by
    rw [hn]
    exact Nat.find_min' hp (show p (Module.finrank ℂ (W.map (B ^ (n + 1)))) from
      ⟨n + 1, rfl⟩)
  have hle : W.map (B ^ (n + 1)) ≤ W.map (B ^ n) := by
    intro z hz
    obtain ⟨w, hw, rfl⟩ := Submodule.mem_map.mp hz
    exact Submodule.mem_map.mpr ⟨B w, hs w hw, by rw [pow_succ] <;> rfl⟩
  have hrev : W.map (B ^ n) ≤ W.map (B ^ (n + 1)) := by
    by_contra h
    exact (not_lt_of_ge hmin) (Submodule.finrank_lt_finrank_of_lt
      (lt_of_le_not_ge hle h))
  have hm : (B ^ n) (B x) ∈ W.map (B ^ (n + 1)) :=
    hrev (Submodule.mem_map.mpr ⟨B x, hx, rfl⟩)
  obtain ⟨w, hw, he⟩ := Submodule.mem_map.mp hm
  refine ⟨w, hw, n + 1, ?_⟩
  rw [map_sub, he, sub_eq_zero, pow_succ] <;> rfl

private lemma eigenLift (A : Module.End ℂ V) (W : Submodule ℂ V)
    (hs : ∀ w ∈ W, A w ∈ W) (hne : W ≠ ⊤) :
    ∃ a : ℂ, ∃ v : V, v ∉ W ∧ shiftOp A a v ∈ W ∧
      v ∈ nilSpace (shiftOp A a) := by
  classical
  obtain ⟨z, _, hz⟩ := outside (lt_of_le_of_ne (show W ≤ ⊤ from le_top) hne)
  let Q : Module.End ℂ (V ⧸ W) := W.mapQ W A (by
    intro w hw
    exact hs w hw)
  letI : Nontrivial (V ⧸ W) :=
    ⟨⟨W.mkQ z, 0, fun e => hz ((quotientZero W z).mp e)⟩⟩
  obtain ⟨a, ha⟩ := Module.End.exists_eigenvalue Q
  have hex : ∃ ξ : V ⧸ W, Q ξ = a • ξ ∧ ξ ≠ 0 := by
    have hneQ : Module.End.eigenspace Q a ≠ ⊥ := by
      first
      | exact ha
      | exact Module.End.hasEigenvalue_iff.mp ha
      | rwa [Module.End.hasEigenvalue_iff] at ha
    by_contra hn
    apply hneQ
    apply bot_unique
    intro ξ hξ
    change ξ = 0
    by_contra hξ0
    exact hn ⟨ξ, Module.End.mem_eigenspace_iff.mp hξ, hξ0⟩
  obtain ⟨ξ, hξ, hξ0⟩ := hex
  obtain ⟨x, rfl⟩ := W.mkQ_surjective ξ
  have hx : x ∉ W := fun h => hξ0 ((quotientZero W x).mpr h)
  have hd : shiftOp A a x ∈ W := by
    apply (quotientZero W _).mp
    rw [shiftVal, map_sub, map_smul, sub_eq_zero]
    exact hξ
  have hstable (w : V) (hw : w ∈ W) : shiftOp A a w ∈ W :=
    W.sub_mem (hs w hw) (W.smul_mem a hw)
  obtain ⟨w, hw, hwx⟩ := adjustVector W (shiftOp A a) hstable hd
  refine ⟨a, x - w, ?_, ?_, hwx⟩
  · intro h
    have ht := W.add_mem h hw
    rw [sub_add_cancel] at ht
    exact hx ht
  · rw [map_sub]
    exact W.sub_mem hd (hstable w hw)

private lemma traceSimple (f : Module.Dual ℂ V) (v : V) :
    LinearMap.trace ℂ V (f.smulRight v) = f v := by
  classical
  first
  | (simp <;> done)
  | let j : ℂ →ₗ[ℂ] V := (LinearMap.id : ℂ →ₗ[ℂ] ℂ).smulRight v
    change LinearMap.trace ℂ V (j.comp f) = f v
    rw [LinearMap.trace_comp_comm]
    have he : f.comp j = f v • (LinearMap.id : ℂ →ₗ[ℂ] ℂ) := by
      apply LinearMap.ext
      intro c
      change f (c • v) = f v * c
      rw [map_smul, smul_eq_mul, mul_comm]
    rw [he, map_smul]
    simp [LinearMap.trace_id] <;> done
  | let b := Module.finBasis ℂ V
    first
    | rw [LinearMap.trace_eq_matrix_trace ℂ b]
    | rw [LinearMap.trace_eq_matrix_trace b]
    change (∑ i, b.repr (f (b i) • v) i) = f v
    have hv := congrArg f (b.sum_repr v)
    rw [map_sum] at hv
    refine Eq.trans ?_ hv
    apply Finset.sum_congr rfl
    intro i _
    simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, mul_comm]

private lemma traceUpdate (A D : Module.End ℂ V) (f : Module.Dual ℂ V) (v : V) :
    LinearMap.trace ℂ V (A * (D + f.smulRight v)) =
      LinearMap.trace ℂ V (A * D) + f (A v) := by
  have he : A * f.smulRight v = f.smulRight (A v) := by
    apply LinearMap.ext
    intro w
    exact map_smul A (f w) v
  rw [mul_add, he, map_add, traceSimple]

private lemma conjPositive (a : ℂ) :
    0 ≤ (starRingEnd ℂ a * a).re ∧ ((starRingEnd ℂ a * a).re = 0 → a = 0) := by
  have he : (starRingEnd ℂ a * a).re = a.re * a.re + a.im * a.im := by
    change a.re * a.re - (-a.im) * a.im = _
    rw [neg_mul, sub_neg_eq_add]
  rw [he]
  refine ⟨add_nonneg (mul_self_nonneg _) (mul_self_nonneg _), ?_⟩
  intro h
  have hh := (add_eq_zero_iff_of_nonneg (mul_self_nonneg a.re)
    (mul_self_nonneg a.im)).mp h
  apply Complex.ext
  · exact (mul_eq_zero.mp hh.1).elim id id
  · exact (mul_eq_zero.mp hh.2).elim id id

/- On each generalized eigenspace the auxiliary operator acts by
 the conjugate eigenvalue. Extending an invariant flag adds the
 squared absolute value of the new eigenvalue to the trace. -/
private def traceStage (A D : Module.End ℂ V) (W : Submodule ℂ V) : Prop :=
  (∀ w ∈ W, A w ∈ W) ∧ W ≤ rootSpan A ∧ (∀ x, D x ∈ W) ∧
  (∀ a : ℂ, ∀ x ∈ W, x ∈ nilSpace (shiftOp A a) → D x = starRingEnd ℂ a • x) ∧
  0 ≤ (LinearMap.trace ℂ V (A * D)).re ∧
  ((LinearMap.trace ℂ V (A * D)).re = 0 → W ≤ nilSpace A)

private lemma extendStage {A D : Module.End ℂ V} {W : Submodule ℂ V}
    (h : traceStage A D W) (hne : W ≠ ⊤) :
    ∃ U, W < U ∧ ∃ E, traceStage A E U := by
  classical
  obtain ⟨hs, hr, hd, ha, ht, hz⟩ := h
  obtain ⟨a, v, hv, hshift, hgen⟩ := eigenLift A W hs hne
  obtain ⟨f, hf, hfv⟩ := separatingUnit hv
  let U := W ⊔ Submodule.span ℂ ({v} : Set V)
  have hWU : W ≤ U := le_sup_left
  have hvU : v ∈ U := newIn W v
  have hdU (x : V) (hx : x ∈ U) : shiftOp A a x ∈ W := by
    obtain ⟨w, hw, c, rfl⟩ := oldPlus hx
    rw [map_add, map_smul]
    exact W.add_mem (W.sub_mem (hs w hw) (W.smul_mem a hw)) (W.smul_mem c hshift)
  have hsU (x : V) (hx : x ∈ U) : A x ∈ U := by
    have he := U.add_mem (hWU (hdU x hx)) (U.smul_mem a hx)
    rw [shiftVal, sub_add_cancel] at he
    exact he
  have hrU : U ≤ rootSpan A := by
    have hv' : v ∈ rootSpan A := by
      unfold rootSpan
      apply Submodule.subset_span
      exact ⟨a, hgen⟩
    intro x hx
    obtain ⟨w, hw, c, rfl⟩ := oldPlus hx
    exact (rootSpan A).add_mem (hr hw) ((rootSpan A).smul_mem c hv')
  let t := starRingEnd ℂ a • v - D v
  let E : Module.End ℂ V := D + f.smulRight t
  have hE (x : V) : E x = D x + f x • t := rfl
  have hEW (w : V) (hw : w ∈ W) : E w = D w := by
    rw [hE, hf w hw, zero_smul, add_zero]
  have hEv : E v = starRingEnd ℂ a • v := by
    rw [hE, hfv, one_smul, add_comm]
    exact sub_add_cancel _ _
  have hEU (x : V) : E x ∈ U := by
    rw [hE]
    exact U.add_mem (hWU (hd x)) (U.smul_mem (f x)
      (U.sub_mem (U.smul_mem (starRingEnd ℂ a) hvU) (hWU (hd v))))
  have hact (b : ℂ) (x : V) (hx : x ∈ U)
      (hg : x ∈ nilSpace (shiftOp A b)) : E x = starRingEnd ℂ b • x := by
    by_cases e : a = b
    · subst b
      obtain ⟨w, hw, c, rfl⟩ := oldPlus hx
      have hwg := (nilSpace (shiftOp A a)).sub_mem hg
        ((nilSpace (shiftOp A a)).smul_mem c hgen)
      rw [add_sub_cancel_right] at hwg
      rw [map_add, map_smul, hEW w hw, ha a w hw hwg, hEv,
        smul_add, smul_comm c (starRingEnd ℂ a) v]
    · have hxW := shiftOff hWU hdU e hg hx
      exact (hEW x hxW).trans (ha b x hxW hg)
  have hfA : f (A v) = a := by
    have he := hf _ hshift
    rw [shiftVal, map_sub, map_smul, hfv, smul_eq_mul, mul_one, sub_eq_zero] at he
    exact he
  have htr : LinearMap.trace ℂ V (A * E) =
      LinearMap.trace ℂ V (A * D) + starRingEnd ℂ a * a := by
    change LinearMap.trace ℂ V (A * (D + f.smulRight (starRingEnd ℂ a • v - D v))) = _
    rw [traceUpdate]
    simp only [map_sub, map_smul, hfA, hf (A (D v)) (hs _ (hd v)),
      sub_zero, smul_eq_mul]
  refine ⟨U, lt_of_le_not_ge hWU (fun hle => hv (hle hvU)), E,
    hsU, hrU, hEU, hact, ?_, ?_⟩
  · rw [htr, Complex.add_re]
    exact add_nonneg ht (conjPositive a).1
  · intro he
    rw [htr, Complex.add_re] at he
    have hh := (add_eq_zero_iff_of_nonneg ht (conjPositive a).1).mp he
    have hvn : v ∈ nilSpace A := by
      have hg := hgen
      rw [(conjPositive a).2 hh.2] at hg
      simpa only [shiftOp, zero_smul, sub_zero] using hg
    intro x hx
    obtain ⟨w, hw, c, rfl⟩ := oldPlus hx
    exact (nilSpace A).add_mem (hz hh.1 hw) ((nilSpace A).smul_mem c hvn)

private lemma spectralOperator (A : Module.End ℂ V) :
    ∃ D : Module.End ℂ V, rootSpan A = ⊤ ∧
      (∀ a : ℂ, ∀ x ∈ nilSpace (shiftOp A a), D x = starRingEnd ℂ a • x) ∧
      (LinearMap.trace ℂ V (A * D) = 0 → ∀ x, x ∈ nilSpace A) := by
  classical
  have hb : ∃ D, traceStage A D ⊥ := by
    refine ⟨0, ?_, bot_le, ?_, ?_, ?_, fun _ => bot_le⟩
    · intro x hx
      have he : x = 0 := hx
      rw [he, map_zero]
      exact Submodule.zero_mem _
    · intro x
      exact Submodule.zero_mem _
    · intro a x hx _
      have he : x = 0 := hx
      rw [he, map_zero, smul_zero]
    · simp
  obtain ⟨W, ⟨D, hD⟩, hm⟩ := maximalSpace (fun W => ∃ D, traceStage A D W) hb
  have htop : W = ⊤ := by
    by_contra hn
    obtain ⟨U, hlt, E, he⟩ := extendStage hD hn
    exact hlt.not_ge (hm U ⟨E, he⟩ hlt.le)
  subst W
  obtain ⟨_, hs, _, ha, _, hz⟩ := hD
  refine ⟨D, top_unique hs, fun a x hx => ha a x (by trivial) hx, ?_⟩
  intro he x
  exact hz (by rw [he] <;> rfl) (show x ∈ (⊤ : Submodule ℂ V) from trivial)

end Linear

/- Writing the adjoint action explicitly makes its evaluation
 definitionally equal to the original Lie bracket. -/
private def adjointLinear (L : Type*) [LieRing L] [LieAlgebra ℂ L] :
    L →ₗ[ℂ] Module.End ℂ L where
  toFun := fun x =>
    { toFun := fun y => ⁅x, y⁆
      map_add' := by
        intro y z
        change ⁅x, y + z⁆ = ⁅x, y⁆ + ⁅x, z⁆
        rw [lie_add]
      map_smul' := by
        intro c y
        change ⁅x, c • y⁆ = c • ⁅x, y⁆
        rw [lie_smul] }
  map_add' := by
    intro x y
    apply LinearMap.ext
    intro z
    change ⁅x + y, z⁆ = ⁅x, z⁆ + ⁅y, z⁆
    rw [add_lie]
  map_smul' := by
    intro c x
    apply LinearMap.ext
    intro y
    change ⁅c • x, y⁆ = c • ⁅x, y⁆
    rw [smul_lie]

private def adPair (L : Type*) [LieRing L] [LieAlgebra ℂ L] :
    L →ₗ[ℂ] Module.Dual ℂ L :=
  ((LinearMap.mul _ _).compl₁₂ (adjointLinear L) (adjointLinear L)).compr₂
    (LinearMap.trace ℂ L)

private lemma reverseBracket {M : Type*} [LieRing M] (x y : M) :
    ⁅x, y⁆ = -⁅y, x⁆ := by
  rw [lie_skew]

private lemma centralR {R M : Type*} [CommRing R] [LieRing M] [LieAlgebra R M]
    {z : M} (hz : z ∈ center R M) (x : M) : ⁅x, z⁆ = 0 := by
  exact hz x

section Adjoint

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L]

private lemma centralL {z : L} (hz : z ∈ center ℂ L) (x : L) : ⁅z, x⁆ = 0 := by
  rw [reverseBracket z x, centralR hz x, neg_zero]

private lemma leftMem (I : LieIdeal ℂ L) {x : L} (hx : x ∈ I) (y : L) :
    ⁅x, y⁆ ∈ I := by
  rw [reverseBracket x y]
  exact I.toSubmodule.neg_mem (I.lie_mem hx)

private lemma sumBracket {z t : L} (hz : z ∈ center ℂ L)
    (ht : t ∈ center ℂ L) (x y : L) : ⁅z + x, t + y⁆ = ⁅x, y⁆ := by
  rw [add_lie, centralL hz, zero_add, lie_add, centralR ht, zero_add]

private lemma centralAd {z : L} (hz : z ∈ center ℂ L) :
    adjointLinear L z = 0 := by
  apply LinearMap.ext
  intro y
  exact centralL hz y

/- Engel's fixed-vector argument is formulated for invariant
 subquotients. It also supplies a normalizing vector for a proper
 subalgebra of adjoint-nilpotent elements. -/
private def stableFor (P U : Submodule ℂ L) : Prop :=
  ∀ p ∈ P, ∀ u ∈ U, ⁅p, u⁆ ∈ U

private def fixedVector (P : Submodule ℂ L) : Prop :=
  ∀ U W : Submodule ℂ L, U < W → stableFor P U → stableFor P W →
    ∃ x ∈ W, x ∉ U ∧ ∀ p ∈ P, ⁅p, x⁆ ∈ U

private lemma extendStable {P : Submodule ℂ L} {a : L}
    (hp : stableFor P P) (hn : ∀ p ∈ P, ⁅p, a⁆ ∈ P) :
    stableFor (P ⊔ Submodule.span ℂ ({a} : Set L))
      (P ⊔ Submodule.span ℂ ({a} : Set L)) := by
  have hle : P ≤ P ⊔ Submodule.span ℂ ({a} : Set L) := le_sup_left
  intro x hx y hy
  obtain ⟨p, hp', c, rfl⟩ := oldPlus hx
  obtain ⟨q, hq, d, rfl⟩ := oldPlus hy
  have haq : ⁅a, q⁆ ∈ P := by
    rw [reverseBracket a q]
    exact P.neg_mem (hn q hq)
  have haa : ⁅a, a⁆ ∈ P := by
    rw [lie_self]
    exact P.zero_mem
  apply hle
  rw [add_lie, smul_lie]
  apply P.add_mem
  · rw [lie_add, lie_smul]
    exact P.add_mem (hp p hp' q hq) (P.smul_mem d (hn p hp'))
  · apply P.smul_mem
    rw [lie_add, lie_smul]
    exact P.add_mem haq (P.smul_mem d haa)

private lemma extendFixed {P : Submodule ℂ L} {a : L}
    (hp : fixedVector P) (hn : ∀ p ∈ P, ⁅p, a⁆ ∈ P)
    (hnil : ∀ x, x ∈ nilSpace (adjointLinear L a)) :
    fixedVector (P ⊔ Submodule.span ℂ ({a} : Set L)) := by
  classical
  let Q := P ⊔ Submodule.span ℂ ({a} : Set L)
  have hPQ : P ≤ Q := le_sup_left
  have haQ : a ∈ Q := newIn P a
  intro U W hlt hu hw
  obtain ⟨x, hx, hnot, hfix⟩ := hp U W hlt
    (fun p h => hu p (hPQ h)) (fun p h => hw p (hPQ h))
  let C : L → Prop := fun y => y ∈ W → y ∉ U → (∀ p ∈ P, ⁅p, y⁆ ∈ U) →
    ∃ z ∈ W, z ∉ U ∧ ∀ q ∈ Q, ⁅q, z⁆ ∈ U
  refine nilRec (hnil x) C ?_ ?_ hx hnot hfix
  · intro _ h
    exact (h U.zero_mem).elim
  · intro y _ ih hy hny hk
    by_cases ht : ⁅a, y⁆ ∈ U
    · refine ⟨y, hy, hny, ?_⟩
      intro q hq
      obtain ⟨p, hpp, c, rfl⟩ := oldPlus hq
      rw [add_lie, smul_lie]
      exact U.add_mem (hk p hpp) (U.smul_mem c ht)
    · refine ih (hw a haQ y hy) ht ?_
      intro p hpp
      change ⁅p, ⁅a, y⁆⁆ ∈ U
      rw [leibniz_lie]
      exact U.add_mem (hk _ (hn p hpp)) (hu a haQ _ (hk p hpp))

private lemma twoStepSolvable (I : LieIdeal ℂ L)
    (h : ∀ x y : I, ⁅(x : L), (y : L)⁆ ∈ center ℂ L) :
    LieAlgebra.IsSolvable I := by
  let D : LieIdeal ℤ I := ⁅(⊤ : LieIdeal ℤ I), (⊤ : LieIdeal ℤ I)⁆
  have hd : D ≤ center ℤ I := by
    change ⁅(⊤ : LieIdeal ℤ I), (⊤ : LieIdeal ℤ I)⁆ ≤ center ℤ I
    rw [LieSubmodule.lie_le_iff]
    intro x _ y _ z
    exact Subtype.ext (centralR (h x y) (z : L))
  have he : ⁅D, D⁆ = (⊥ : LieIdeal ℤ I) := by
    apply bot_unique
    rw [LieSubmodule.lie_le_iff]
    intro x _ y hy
    change ⁅x, y⁆ = 0
    exact centralR (hd hy) x
  constructor
  exact ⟨2, he⟩

/- The inverse image of the center of an ideal modulo the ambient
 center is a two-step solvable ideal. The radical hypothesis puts
 this inverse image in the ambient center. -/
private lemma centralRelative (hr : radical ℂ L = center ℂ L)
    (I : LieIdeal ℂ L) {x : L} (hx : x ∈ I)
    (hc : ∀ y ∈ I, ⁅y, x⁆ ∈ center ℂ L) : x ∈ center ℂ L := by
  let Z := center ℂ L
  let U : Submodule ℂ L :=
    { carrier := {v | v ∈ I ∧ ∀ y ∈ I, ⁅y, v⁆ ∈ Z}
      zero_mem' := by
        refine ⟨I.toSubmodule.zero_mem, ?_⟩
        intro y _
        rw [lie_zero]
        exact Z.toSubmodule.zero_mem
      add_mem' := by
        rintro v w ⟨hv, hv'⟩ ⟨hw, hw'⟩
        refine ⟨I.toSubmodule.add_mem hv hw, ?_⟩
        intro y hy
        rw [lie_add]
        exact Z.toSubmodule.add_mem (hv' y hy) (hw' y hy)
      smul_mem' := by
        rintro c v ⟨hv, hv'⟩
        refine ⟨I.toSubmodule.smul_mem c hv, ?_⟩
        intro y hy
        rw [lie_smul]
        exact Z.toSubmodule.smul_mem c (hv' y hy) }
  let J : LieIdeal ℂ L :=
    { toSubmodule := U
      lie_mem := by
        intro a v hv
        have hv' : v ∈ I ∧ ∀ y ∈ I, ⁅y, v⁆ ∈ Z := hv
        refine ⟨I.lie_mem hv'.1, ?_⟩
        intro y hy
        rw [leibniz_lie]
        exact Z.toSubmodule.add_mem (hv'.2 _ (leftMem I hy a))
          (Z.lie_mem (hv'.2 y hy)) }
  have hs : LieAlgebra.IsSolvable J := by
    apply twoStepSolvable
    intro v w
    have hv : (v : L) ∈ I ∧ ∀ y ∈ I, ⁅y, (v : L)⁆ ∈ Z := v.property
    have hw : (w : L) ∈ I ∧ ∀ y ∈ I, ⁅y, (w : L)⁆ ∈ Z := w.property
    exact hw.2 _ hv.1
  have hm : J ∈ {K : LieIdeal ℂ L | LieAlgebra.IsSolvable K} := hs
  have hle : J ≤ radical ℂ L := le_sSup hm
  rw [hr] at hle
  exact hle (show x ∈ J from ⟨hx, hc⟩)

variable [FiniteDimensional ℂ L]

private lemma engelFixed (B : Submodule ℂ L) (hb : stableFor B B)
    (hnil : ∀ b ∈ B, ∀ x, x ∈ nilSpace (adjointLinear L b)) : fixedVector B := by
  classical
  let P : Submodule ℂ L → Prop := fun E => E ≤ B ∧ stableFor E E ∧ fixedVector E
  have h0 : P ⊥ := by
    refine ⟨bot_le, ?_, ?_⟩
    · intro x hx y _
      have he : x = 0 := hx
      rw [he, zero_lie]
      exact Submodule.zero_mem _
    · intro U W hlt _ _
      obtain ⟨x, hx, hn⟩ := outside hlt
      refine ⟨x, hx, hn, ?_⟩
      intro p hp
      have he : p = 0 := hp
      rw [he, zero_lie]
      exact U.zero_mem
  obtain ⟨E, ⟨hle, he, hf⟩, hm⟩ := maximalSpace P h0
  have hrev : B ≤ E := by
    by_contra hn
    have hEB : stableFor E B := fun e h => hb e (hle h)
    obtain ⟨a, ha, hout, hnorm⟩ := hf E B (lt_of_le_not_ge hle hn) he hEB
    let Q := E ⊔ Submodule.span ℂ ({a} : Set L)
    have hEQ : E ≤ Q := le_sup_left
    have hQ : Q ≤ B := by
      intro v hv
      obtain ⟨w, hw, c, rfl⟩ := oldPlus hv
      exact B.add_mem (hle hw) (B.smul_mem c ha)
    have hpQ : P Q := ⟨hQ, extendStable he hnorm,
      extendFixed hf hnorm (hnil a ha)⟩
    exact hout (hm Q hpQ hEQ (newIn E a))
  rw [le_antisymm hrev hle]
  exact hf

private def trFunctional (T : Module.End ℂ L) : Module.Dual ℂ L where
  toFun x := LinearMap.trace ℂ L (adjointLinear L x * T)
  map_add' := by
    intro x y
    rw [map_add, add_mul, map_add]
  map_smul' := by
    intro c x
    change LinearMap.trace ℂ L (adjointLinear L (c • x) * T) =
      c • LinearMap.trace ℂ L (adjointLinear L x * T)
    rw [map_smul, smul_mul_assoc, map_smul]

private def derivationMod (T : Module.End ℂ L) : Prop :=
  ∀ x y : L, T ⁅x, y⁆ - ⁅x, T y⁆ - ⁅T x, y⁆ ∈ center ℂ L

private lemma innerDer (a : L) : derivationMod (adjointLinear L a) := by
  intro x y
  change ⁅a, ⁅x, y⁆⁆ - ⁅x, ⁅a, y⁆⁆ - ⁅⁅a, x⁆, y⁆ ∈ center ℂ L
  rw [leibniz_lie a x y, add_sub_cancel_right, sub_self]
  exact (center ℂ L).toSubmodule.zero_mem

private lemma trCentral (T : Module.End ℂ L) {z : L} (hz : z ∈ center ℂ L) :
    trFunctional T z = 0 := by
  change LinearMap.trace ℂ L (adjointLinear L z * T) = 0
  rw [centralAd hz, zero_mul, map_zero]

private lemma pairApply (x y : L) :
    adPair L x y = LinearMap.trace ℂ L (adjointLinear L x * adjointLinear L y) := rfl

private lemma pairSymm (x y : L) : adPair L x y = adPair L y x := by
  rw [pairApply x y, pairApply y x, LinearMap.trace_mul_comm]

private lemma trBracket {T : Module.End ℂ L} (hT : derivationMod T) (x y : L) :
    trFunctional T ⁅x, y⁆ = adPair L y (T x) := by
  let A := adjointLinear L
  have he : A y * A (T x) = A y * T * A x - A y * A x * T := by
    apply LinearMap.ext
    intro z
    have h : A y (T ⁅x, z⁆ - ⁅x, T z⁆ - ⁅T x, z⁆) = 0 := centralR (hT x z) y
    rw [map_sub, map_sub, sub_eq_zero] at h
    exact h.symm
  have hxy : A ⁅x, y⁆ = A x * A y - A y * A x := by
    apply LinearMap.ext
    intro z
    change ⁅⁅x, y⁆, z⁆ = ⁅x, ⁅y, z⁆⁆ - ⁅y, ⁅x, z⁆⁆
    exact eq_sub_iff_add_eq.mpr (leibniz_lie x y z).symm
  have hcyc : LinearMap.trace ℂ L (A y * T * A x) =
      LinearMap.trace ℂ L (A x * (A y * T)) := by
    rw [LinearMap.trace_mul_comm]
  rw [pairApply]
  change LinearMap.trace ℂ L (A ⁅x, y⁆ * T) = LinearMap.trace ℂ L (A y * A (T x))
  rw [hxy, sub_mul, he, map_sub, map_sub, hcyc, mul_assoc (A x) (A y) T]

private lemma pairInvariant (x y z : L) :
    adPair L ⁅x, y⁆ z = adPair L x ⁅y, z⁆ := by
  calc
    adPair L ⁅x, y⁆ z = adPair L z ⁅x, y⁆ := pairSymm _ _
    _ = trFunctional (adjointLinear L x) ⁅y, z⁆ := (trBracket (innerDer x) y z).symm
    _ = adPair L ⁅y, z⁆ x := (pairApply ⁅y, z⁆ x).symm
    _ = adPair L x ⁅y, z⁆ := pairSymm _ _

/- Jacobi adds generalized eigenvalues under brackets. Thus the
 auxiliary spectral operator is a complex-linear derivation. -/
private lemma rootBracket {u x y : L} {a b : ℂ}
    (hx : x ∈ nilSpace (shiftOp (adjointLinear L u) a))
    (hy : y ∈ nilSpace (shiftOp (adjointLinear L u) b)) :
    ⁅x, y⁆ ∈ nilSpace (shiftOp (adjointLinear L u) (a + b)) := by
  let A := adjointLinear L u
  let C := nilSpace (shiftOp A (a + b))
  refine nilRec hx (fun v => ∀ w ∈ nilSpace (shiftOp A b), ⁅v, w⁆ ∈ C) ?_ ?_ y hy
  · intro w _
    rw [zero_lie]
    exact C.zero_mem
  · intro v _ ihv w hw
    refine nilRec hw (fun t => ⁅v, t⁆ ∈ C) ?_ ?_
    · rw [lie_zero]
      exact C.zero_mem
    · intro t ht iht
      refine nilPreimage (T := shiftOp A (a + b)) ?_
      have he : shiftOp A (a + b) ⁅v, t⁆ =
          ⁅shiftOp A a v, t⁆ + ⁅v, shiftOp A b t⁆ := by
        have hA : A ⁅v, t⁆ = ⁅A v, t⁆ + ⁅v, A t⁆ := leibniz_lie u v t
        simp only [shiftVal, hA, add_smul, sub_lie, smul_lie, lie_sub, lie_smul]
        exact add_sub_add_comm _ _ _ _
      rw [he]
      exact C.add_mem (ihv t ht) iht

private lemma flipDerivation {D : Module.End ℂ L} {x y : L}
    (h : D ⁅x, y⁆ = ⁅D x, y⁆ + ⁅x, D y⁆) :
    D ⁅y, x⁆ = ⁅D y, x⁆ + ⁅y, D x⁆ := by
  rw [reverseBracket y x, map_neg, h, reverseBracket (D y) x,
    reverseBracket y (D x)]
  exact neg_add_rev _ _

private lemma extendDerivation {A : Module.End ℂ L} (hs : rootSpan A = ⊤)
    (D : Module.End ℂ L) (x : L)
    (h : ∀ a : ℂ, ∀ y ∈ nilSpace (shiftOp A a),
      D ⁅x, y⁆ = ⁅D x, y⁆ + ⁅x, D y⁆) (y : L) :
    D ⁅x, y⁆ = ⁅D x, y⁆ + ⁅x, D y⁆ := by
  let F := D * adjointLinear L x - (adjointLinear L (D x) + adjointLinear L x * D)
  have hle : rootSpan A ≤ LinearMap.ker F := by
    unfold rootSpan
    apply Submodule.span_le.mpr
    rintro z ⟨a, hz⟩
    apply LinearMap.mem_ker.mpr
    exact sub_eq_zero.mpr (h a z hz)
  rw [hs] at hle
  apply sub_eq_zero.mp
  exact LinearMap.mem_ker.mp (hle (show y ∈ (⊤ : Submodule ℂ L) from trivial))

private lemma nilAdjoint (u : L)
    (h : ∀ D : Module.End ℂ L, derivationMod D → trFunctional D u = 0) :
    ∀ v, v ∈ nilSpace (adjointLinear L u) := by
  obtain ⟨D, hs, hD, hn⟩ := spectralOperator (adjointLinear L u)
  have hroot (a : ℂ) (x : L) (hx : x ∈ nilSpace (shiftOp (adjointLinear L u) a)) :
      ∀ y : L, D ⁅x, y⁆ = ⁅D x, y⁆ + ⁅x, D y⁆ := by
    apply extendDerivation hs D x
    intro b y hy
    rw [hD (a + b) _ (rootBracket hx hy), hD a x hx, hD b y hy,
      map_add, add_smul, smul_lie, lie_smul]
  have hd : derivationMod D := by
    intro x y
    have he := flipDerivation (extendDerivation hs D y
      (fun b z hz => flipDerivation (hroot b z hz y)) x)
    rw [he, add_sub_cancel_right, sub_self]
    exact (center ℂ L).toSubmodule.zero_mem
  exact hn (h D hd)

/- The trace annihilator of derivations modulo the center is an
 ideal of adjoint-nilpotent elements. Engel's argument puts this
 ideal in the center. Bracketing an element in the kernel of the
 adjoint trace pairing gives an element of this annihilator. -/
private lemma centralOfPair (hr : radical ℂ L = center ℂ L)
    {x : L} (hx : ∀ y : L, adPair L x y = 0) : x ∈ center ℂ L := by
  classical
  let W : Submodule ℂ L :=
    { carrier := {v | ∀ D : Module.End ℂ L, derivationMod D → trFunctional D v = 0}
      zero_mem' := by
        intro D _
        exact map_zero (trFunctional D)
      add_mem' := by
        intro v w hv hw D hd
        rw [map_add, hv D hd, hw D hd, zero_add]
      smul_mem' := by
        intro c v hv D hd
        rw [map_smul, hv D hd, smul_zero] }
  let N : LieIdeal ℂ L :=
    { toSubmodule := W
      lie_mem := by
        intro a v hv D hd
        rw [trBracket hd a v, pairApply]
        exact hv (adjointLinear L (D a)) (innerDer (D a)) }
  have hzn : (center ℂ L).toSubmodule ≤ N.toSubmodule := by
    intro z hz D _
    exact trCentral D hz
  have hstable : stableFor N.toSubmodule N.toSubmodule :=
    fun _ _ _ hv => N.lie_mem hv
  have hnil : ∀ v ∈ N.toSubmodule, ∀ y, y ∈ nilSpace (adjointLinear L v) :=
    fun v hv => nilAdjoint v hv
  have hnz : N.toSubmodule ≤ (center ℂ L).toSubmodule := by
    by_contra hn
    obtain ⟨v, hv, hvn, hfix⟩ := engelFixed N.toSubmodule hstable hnil
      (center ℂ L).toSubmodule N.toSubmodule (lt_of_le_not_ge hzn hn)
      (fun _ _ _ hz => (center ℂ L).lie_mem hz) hstable
    exact hvn (centralRelative hr N hv hfix)
  apply centralRelative hr (⊤ : LieIdeal ℂ L) (show x ∈ (⊤ : LieIdeal ℂ L) from trivial)
  intro y _
  change ⁅y, x⁆ ∈ (center ℂ L).toSubmodule
  apply hnz
  intro D hd
  exact (trBracket hd y x).trans (hx (D y))

private lemma representDual (hr : radical ℂ L = center ℂ L)
    (f : Module.Dual ℂ L) (hf : ∀ z ∈ center ℂ L, f z = 0) :
    f ∈ LinearMap.range (adPair L) := by
  apply rangeByTranspose
  intro x hx
  apply hf x
  apply centralOfPair hr
  intro y
  exact (pairSymm x y).trans (hx y)

private lemma liftBracket (hr : radical ℂ L = center ℂ L)
    (f : Module.Dual ℂ L) :
    ∃ T : Module.End ℂ L, ∀ x y : L, adPair L (T x) y = f ⁅x, y⁆ := by
  let K : L →ₗ[ℂ] Module.Dual ℂ L := adPair L
  let F : L →ₗ[ℂ] Module.Dual ℂ L :=
    { toFun := fun x => f.comp (adjointLinear L x)
      map_add' := by
        intro x y
        apply LinearMap.ext
        intro z
        change f ⁅x + y, z⁆ = f ⁅x, z⁆ + f ⁅y, z⁆
        rw [add_lie, map_add]
      map_smul' := by
        intro c x
        apply LinearMap.ext
        intro z
        change f ⁅c • x, z⁆ = c • f ⁅x, z⁆
        rw [smul_lie, map_smul] }
  have hv (x : L) : ∃ t : L, K t = F x := by
    have hm : F x ∈ LinearMap.range K := by
      apply representDual hr
      intro z hz
      change f ⁅x, z⁆ = 0
      rw [centralR hz x, map_zero]
    exact LinearMap.mem_range.mp hm
  let b := Module.finBasis ℂ L
  let v := fun i => (hv (b i)).choose
  let T : Module.End ℂ L := b.constr ℂ v
  have he : K.comp T = F := by
    apply b.ext
    intro i
    have ht : T (b i) = v i := by simp [T]
    rw [LinearMap.comp_apply, ht]
    exact (hv (b i)).choose_spec
  refine ⟨T, ?_⟩
  intro x y
  exact DFunLike.congr_fun (DFunLike.congr_fun he x) y

private lemma derivationError (hr : radical ℂ L = center ℂ L)
    {f : Module.Dual ℂ L} {T : Module.End ℂ L}
    (hT : ∀ x y : L, adPair L (T x) y = f ⁅x, y⁆) : derivationMod T := by
  intro x y
  apply centralOfPair hr
  intro z
  rw [map_sub, LinearMap.sub_apply, map_sub, LinearMap.sub_apply,
    hT, reverseBracket x (T y), map_neg, LinearMap.neg_apply,
    pairInvariant (T y) x z, pairInvariant (T x) y z,
    hT, hT, leibniz_lie x y z, map_add, sub_neg_eq_add, sub_self]

/- Every linear functional agrees on brackets with a functional
 vanishing on the center. This proves directness of the summands. -/
private lemma traceExtension (hr : radical ℂ L = center ℂ L)
    (f : Module.Dual ℂ L) :
    ∃ g : Module.Dual ℂ L, (∀ z ∈ center ℂ L, g z = 0) ∧
      ∀ x y : L, f ⁅x, y⁆ = g ⁅x, y⁆ := by
  obtain ⟨T, hT⟩ := liftBracket hr f
  refine ⟨trFunctional T, fun _ hz => trCentral T hz, ?_⟩
  intro x y
  exact (hT x y).symm.trans ((pairSymm (T x) y).trans
    (trBracket (derivationError hr hT) x y).symm)

private lemma trivialIntersection (hr : radical ℂ L = center ℂ L)
    {u : L} (hu : u ∈ center ℂ L)
    (hd : u ∈ Submodule.span ℂ {w : L | ∃ x y : L, ⁅x, y⁆ = w}) : u = 0 := by
  apply dualZero
  intro f
  obtain ⟨g, hg, hfg⟩ := traceExtension hr f
  have h : Submodule.span ℂ {w : L | ∃ x y : L, ⁅x, y⁆ = w} ≤
      LinearMap.ker (f - g) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x, y, rfl⟩
    exact LinearMap.mem_ker.mpr (sub_eq_zero.mpr (hfg x y))
  have he : f u - g u = 0 := LinearMap.mem_ker.mp (h hd)
  exact (sub_eq_zero.mp he).trans (hg u hu)

private lemma sumOfParts (hr : radical ℂ L = center ℂ L)
    (S : LieIdeal ℂ L) (hS : ∀ x y : L, ⁅x, y⁆ ∈ S) (x : L) :
    ∃ z ∈ center ℂ L, ∃ d ∈ S, z + d = x := by
  let U := (center ℂ L).toSubmodule ⊔ S.toSubmodule
  have hzU : (center ℂ L).toSubmodule ≤ U := le_sup_left
  have hsU : S.toSubmodule ≤ U := le_sup_right
  have hx : x ∈ U := by
    apply memByDual
    intro f hf
    have hz : ∀ z ∈ center ℂ L, f z = 0 := fun z h => hf z (hzU h)
    obtain ⟨t, rfl⟩ := LinearMap.mem_range.mp (representDual hr f hz)
    have ht (y : L) : ⁅t, y⁆ ∈ center ℂ L := by
      apply centralOfPair hr
      intro z
      rw [pairInvariant]
      exact hf _ (hsU (hS y z))
    have hzero : adjointLinear L x * adjointLinear L t = 0 := by
      apply LinearMap.ext
      intro y
      exact centralR (ht y) x
    rw [pairSymm, pairApply, hzero, map_zero]
  obtain ⟨z, hz, d, hd, rfl⟩ := Submodule.mem_sup.mp hx
  exact ⟨z, hz, d, hd, rfl⟩

end Adjoint

private lemma bracketInSpan {L : Type*} [LieRing L] [LieAlgebra ℂ L] (x y : L) :
    ⁅x, y⁆ ∈ Submodule.span ℂ {w : L | ∃ a b : L, ⁅a, b⁆ = w} := by
  apply Submodule.subset_span
  exact ⟨x, y, rfl⟩

private def bracketIdeal (L : Type*) [LieRing L] [LieAlgebra ℂ L] :
    LieIdeal ℂ L where
  toSubmodule := Submodule.span ℂ {w : L | ∃ x y : L, ⁅x, y⁆ = w}
  lie_mem := by
    intro x y _
    exact bracketInSpan x y

section Atoms

open LieModule

variable {M : Type*} [LieRing M] [LieAlgebra ℂ M]

/- Orthogonal complements of ideals are ideals by invariance. -/
private def orthIdeal (B : M →ₗ[ℂ] Module.Dual ℂ M)
    (hi : ∀ x y z : M, B ⁅x, y⁆ z = B x ⁅y, z⁆)
    (I : LieIdeal ℂ M) : LieIdeal ℂ M where
  carrier := {x | ∀ y ∈ I, B x y = 0}
  zero_mem' := by
    intro y _
    rw [map_zero] <;> rfl
  add_mem' := by
    intro x z hx hz y hy
    rw [map_add, LinearMap.add_apply, hx y hy, hz y hy, zero_add]
  smul_mem' := by
    intro c x hx y hy
    rw [map_smul, LinearMap.smul_apply, hx y hy, smul_zero]
  lie_mem := by
    intro a x hx y hy
    rw [reverseBracket a x, map_neg, LinearMap.neg_apply, hi,
      hx ⁅a, y⁆ (I.lie_mem hy), neg_zero]

private lemma atomPerfect
    (hab : ∀ K : LieIdeal ℂ M,
      (∀ x ∈ K, ∀ y ∈ K, ⁅x, y⁆ = 0) → K = ⊥)
    {I : LieIdeal ℂ M} (hI : IsAtom I) : I ≤ ⁅I, I⁆ := by
  by_contra h
  have he : ⁅I, I⁆ = (⊥ : LieIdeal ℂ M) := by
    apply hI.2
    exact lt_of_le_not_ge (LieSubmodule.lie_le_right I I) h
  have hle : ⁅I, I⁆ ≤ (⊥ : LieIdeal ℂ M) := he.le
  rw [LieSubmodule.lie_le_iff] at hle
  exact hI.1 (hab I (fun x hx y hy => hle x hx y hy))

private lemma otherAtomOrthogonal (B : M →ₗ[ℂ] Module.Dual ℂ M)
    (hi : ∀ x y z : M, B ⁅x, y⁆ z = B x ⁅y, z⁆)
    (hab : ∀ K : LieIdeal ℂ M,
      (∀ x ∈ K, ∀ y ∈ K, ⁅x, y⁆ = 0) → K = ⊥)
    {I J : LieIdeal ℂ M} (hI : IsAtom I) (hJ : IsAtom J) (hne : J ≠ I) :
    J ≤ orthIdeal B hi I := by
  classical
  have hbot : J ⊓ I = ⊥ := by
    by_contra h
    have hj : J ≤ J ⊓ I := by
      by_contra hn
      apply h
      apply hJ.2
      exact lt_of_le_not_ge inf_le_left hn
    have hi' : I ≤ J ⊓ I := by
      by_contra hn
      apply h
      apply hI.2
      exact lt_of_le_not_ge inf_le_right hn
    exact hne (le_antisymm (hj.trans inf_le_right) (hi'.trans inf_le_left))
  have hcomm : ⁅J, I⁆ ≤ (⊥ : LieIdeal ℂ M) := by
    refine le_trans ?_ hbot.le
    apply LieSubmodule.lie_le_inf
  rw [LieSubmodule.lie_le_iff] at hcomm
  refine le_trans (atomPerfect hab hJ) ?_
  rw [LieSubmodule.lie_le_iff]
  intro x _ y hy z hz
  have he : ⁅y, z⁆ = 0 := hcomm y hy z hz
  rw [hi, he, map_zero]

/- The atoms of a semisimple algebra span it. Each nonabelian
 atom is perfect by its minimality. -/
private lemma perfectOfAtoms (hM : LieAlgebra.IsSemisimple ℂ M)
    (hab : ∀ K : LieIdeal ℂ M,
      (∀ x ∈ K, ∀ y ∈ K, ⁅x, y⁆ = 0) → K = ⊥) :
    Submodule.span ℂ {w : M | ∃ x y : M, ⁅x, y⁆ = w} = ⊤ := by
  obtain ⟨ht, _, _⟩ := hM
  have h : (⊤ : LieIdeal ℂ M) ≤ bracketIdeal M := by
    rw [← ht]
    apply sSup_le
    intro I hI
    refine le_trans (atomPerfect hab (I := I) hI) ?_
    rw [LieSubmodule.lie_le_iff]
    intro x _ y _
    exact bracketInSpan x y
  apply top_unique
  intro x _
  exact h (show x ∈ (⊤ : LieIdeal ℂ M) from trivial)

variable [FiniteDimensional ℂ M]

private lemma atomBelow (U : LieIdeal ℂ M) (hu : U ≠ ⊥) :
    ∃ I : LieIdeal ℂ M, IsAtom I ∧ I ≤ U := by
  classical
  let P : ℕ → Prop := fun n => ∃ I : LieIdeal ℂ M,
    I ≠ ⊥ ∧ I ≤ U ∧ Module.finrank ℂ I.toSubmodule = n
  have hp : ∃ n, P n := ⟨Module.finrank ℂ U.toSubmodule, U, hu, le_rfl, rfl⟩
  obtain ⟨I, hI, hIU, hd⟩ := Nat.find_spec hp
  refine ⟨I, ⟨hI, ?_⟩, hIU⟩
  intro J hJ
  by_contra hn
  have hlt : J.toSubmodule < I.toSubmodule := by
    apply lt_of_le_not_ge
    · exact hJ.le
    · exact fun h => hJ.not_ge h
  have hmin : Nat.find hp ≤ Module.finrank ℂ J.toSubmodule :=
    Nat.find_min' hp (show P (Module.finrank ℂ J.toSubmodule) from
      ⟨J, hn, hJ.le.trans hIU, rfl⟩)
  have hf := Submodule.finrank_lt_finrank_of_lt hlt
  rw [hd] at hf
  exact (not_lt_of_ge hmin) hf

/- A nondegenerate invariant symmetric pairing and absence of
 nonzero abelian ideals give the three defining properties of
 semisimplicity. The orthogonal of the sum of the atoms is zero. -/
private lemma semisimpleOfPair (B : M →ₗ[ℂ] Module.Dual ℂ M)
    (hs : ∀ x y : M, B x y = B y x)
    (hi : ∀ x y z : M, B ⁅x, y⁆ z = B x ⁅y, z⁆)
    (hn : ∀ x : M, (∀ y : M, B x y = 0) → x = 0)
    (hab : ∀ I : LieIdeal ℂ M,
      (∀ x ∈ I, ∀ y ∈ I, ⁅x, y⁆ = 0) → I = ⊥) :
    LieAlgebra.IsSemisimple ℂ M := by
  classical
  have hd (I : LieIdeal ℂ M) : Disjoint I (orthIdeal B hi I) := by
    rw [disjoint_iff]
    apply hab
    intro x hx y hy
    have hx' : x ∈ orthIdeal B hi I :=
      (show I ⊓ orthIdeal B hi I ≤ orthIdeal B hi I from inf_le_right) hx
    have hy' : y ∈ I :=
      (show I ⊓ orthIdeal B hi I ≤ I from inf_le_left) hy
    apply hn
    intro z
    rw [hi]
    exact hx' _ (leftMem I hy' z)
  refine ⟨?_, ?_, ?_⟩
  · let T : LieIdeal ℂ M := sSup {I : LieIdeal ℂ M | IsAtom I}
    have hp : orthIdeal B hi T = ⊥ := by
      by_contra h
      obtain ⟨J, hJ, hjp⟩ := atomBelow (orthIdeal B hi T) h
      have hjt : J ≤ T :=
        le_sSup (show J ∈ {I : LieIdeal ℂ M | IsAtom I} from hJ)
      have hle : J ≤ T ⊓ orthIdeal B hi T := le_inf hjt hjp
      rw [disjoint_iff.mp (hd T)] at hle
      exact hJ.1 (bot_unique hle)
    apply top_unique
    intro x _
    change x ∈ T.toSubmodule
    apply memByDual
    intro f hf
    have hm : f ∈ LinearMap.range B := by
      apply rangeByTranspose
      intro y hy
      have he : y = 0 := hn y (fun z => (hs y z).trans (hy z))
      rw [he, map_zero]
    obtain ⟨y, rfl⟩ := LinearMap.mem_range.mp hm
    have hy : y ∈ orthIdeal B hi T := fun z hz => hf z hz
    rw [hp] at hy
    have he : y = 0 := hy
    rw [he, map_zero] <;> rfl
  · intro I hI
    apply (hd I).mono_right
    apply sSup_le
    intro J hJ
    exact otherAtomOrthogonal B hi hab hI hJ.1 hJ.2
  · intro I hI ha
    apply hI.1
    apply hab
    intro x hx y hy
    have hz : ∀ u v : I, ⁅u, v⁆ = 0 := by
      first
      | exact ha
      | rcases ha with ⟨h⟩
        exact h
      | letI : IsLieAbelian I := ha
        intro u v
        rw [trivial_lie_zero]
    exact congrArg (fun v : I => (v : M)) (hz ⟨x, hx⟩ ⟨y, hy⟩)

end Atoms

section Splitting

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L]

/- An ideal of a complementary summand is an ideal of the whole
 algebra because the other summand is central. In particular,
 every abelian ideal of the complementary summand is zero. -/
private lemma noAbelianPart (hr : radical ℂ L = center ℂ L)
    (S : LieIdeal ℂ L)
    (hsum : ∀ x : L, ∃ z ∈ center ℂ L, ∃ d ∈ S, z + d = x)
    (hdis : ∀ x : L, x ∈ center ℂ L → x ∈ S → x = 0)
    (I : LieIdeal ℂ S) (hc : ∀ x ∈ I, ∀ y ∈ I, ⁅x, y⁆ = 0) : I = ⊥ := by
  let U := I.toSubmodule.map S.toSubmodule.subtype
  have memU (w : L) : w ∈ U ↔ ∃ v : S, v ∈ I ∧ (v : L) = w := by
    change w ∈ I.toSubmodule.map S.toSubmodule.subtype ↔ _
    rw [Submodule.mem_map] <;> rfl
  let J : LieIdeal ℂ L :=
    { toSubmodule := U
      lie_mem := by
        intro a w hw
        obtain ⟨v, hv, rfl⟩ := (memU w).mp hw
        obtain ⟨z, hz, t, ht, rfl⟩ := hsum a
        refine (memU _).mpr ⟨⁅(⟨t, ht⟩ : S), v⁆, I.lie_mem hv, ?_⟩
        change ⁅t, (v : L)⁆ = ⁅z + t, (v : L)⁆
        rw [add_lie, centralL hz, zero_add] }
  apply bot_unique
  intro x hx
  change x = 0
  apply Subtype.ext
  have hj : (x : L) ∈ J := (memU _).mpr ⟨x, hx, rfl⟩
  refine hdis (x : L) (centralRelative hr J hj ?_) x.property
  intro y hy
  obtain ⟨v, hv, rfl⟩ := (memU y).mp hy
  have he : ⁅(v : L), (x : L)⁆ = 0 :=
    congrArg (fun t : S => (t : L)) (hc v hv x hx)
  rw [he]
  exact (center ℂ L).toSubmodule.zero_mem

private lemma semisimplePart [FiniteDimensional ℂ L]
    (hr : radical ℂ L = center ℂ L) (S : LieIdeal ℂ L)
    (hsum : ∀ x : L, ∃ z ∈ center ℂ L, ∃ d ∈ S, z + d = x)
    (hdis : ∀ x : L, x ∈ center ℂ L → x ∈ S → x = 0) :
    LieAlgebra.IsSemisimple ℂ S := by
  letI : FiniteDimensional ℂ S := inferInstanceAs (FiniteDimensional ℂ S.toSubmodule)
  let B : S →ₗ[ℂ] Module.Dual ℂ S :=
    (adPair L).compl₁₂ S.toSubmodule.subtype S.toSubmodule.subtype
  have hnd (x : S) (hk : ∀ y : S, B x y = 0) : x = 0 := by
    have hxc : (x : L) ∈ center ℂ L := by
      apply centralOfPair hr
      intro y
      obtain ⟨z, hz, d, hd, rfl⟩ := hsum y
      have hzero : adPair L (x : L) z = 0 := by
        rw [pairApply, centralAd hz, mul_zero, map_zero]
      rw [map_add, hzero, zero_add]
      exact hk ⟨d, hd⟩
    exact Subtype.ext (hdis (x : L) hxc x.property)
  apply semisimpleOfPair B
  · intro x y
    exact pairSymm (x : L) (y : L)
  · intro x y z
    exact pairInvariant (x : L) (y : L) (z : L)
  · exact hnd
  · exact noAbelianPart hr S hsum hdis

/- The central-radical instance of Levi decomposition. The trace
 argument constructs a complement and proves nondegeneracy of
 the restricted pairing, giving its semisimplicity. -/
private lemma centralLevi [FiniteDimensional ℂ L]
    (hr : radical ℂ L = center ℂ L) :
    ∃ S : LieIdeal ℂ L, LieAlgebra.IsSemisimple ℂ S ∧
      (∀ x : L, ∃ z ∈ center ℂ L, ∃ d ∈ S, z + d = x) ∧
      (∀ x : L, x ∈ center ℂ L → x ∈ S → x = 0) := by
  let S := bracketIdeal L
  have hsum := sumOfParts hr S (fun x y => bracketInSpan x y)
  have hdis : ∀ x : L, x ∈ center ℂ L → x ∈ S → x = 0 := by
    intro x hz hx
    exact trivialIntersection hr hz hx
  exact ⟨S, semisimplePart hr S hsum hdis, hsum, hdis⟩

/- Every ambient bracket is a bracket of the complementary
 components. Conversely, perfectness puts every element of the
 complement in the ambient derived ideal. -/
private lemma derivedOfComplement (S : LieIdeal ℂ L)
    (hp : Submodule.span ℂ {w : S | ∃ x y : S, ⁅x, y⁆ = w} = ⊤)
    (hsum : ∀ x : L, ∃ z ∈ center ℂ L, ∃ d ∈ S, z + d = x) :
    S.toSubmodule = Submodule.span ℂ {w : L | ∃ x y : L, ⁅x, y⁆ = w} := by
  let U : Submodule ℂ L := Submodule.span ℂ {w : L | ∃ x y : L, ⁅x, y⁆ = w}
  have h : Submodule.span ℂ {w : S | ∃ x y : S, ⁅x, y⁆ = w} ≤
      U.comap S.toSubmodule.subtype := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x, y, rfl⟩
    exact bracketInSpan (x : L) (y : L)
  rw [hp] at h
  apply le_antisymm
  · intro x hx
    exact h (show (⟨x, hx⟩ : S) ∈ (⊤ : Submodule ℂ S) from trivial)
  · apply Submodule.span_le.mpr
    rintro _ ⟨x, y, rfl⟩
    obtain ⟨z, hz, a, ha, rfl⟩ := hsum x
    obtain ⟨t, ht, b, hb, rfl⟩ := hsum y
    rw [sumBracket hz ht a b]
    exact S.lie_mem hb

private lemma additionEquivalence (S : LieIdeal ℂ L)
    (hsum : ∀ x : L, ∃ z ∈ center ℂ L, ∃ d ∈ S, z + d = x)
    (hdis : ∀ x : L, x ∈ center ℂ L → x ∈ S → x = 0) :
    ∃ e : ((center ℂ L) × S) ≃ₗ[ℂ] L,
      (∀ (z : center ℂ L) (d : S), e (z, d) = (z : L) + (d : L)) ∧
      ∀ p q : (center ℂ L) × S,
        e (⁅p.1, q.1⁆, ⁅p.2, q.2⁆) = ⁅e p, e q⁆ := by
  let a : ((center ℂ L) × S) →ₗ[ℂ] L :=
    { toFun := fun p => (p.1 : L) + (p.2 : L)
      map_add' := by
        intro p q
        exact add_add_add_comm (p.1 : L) (q.1 : L) (p.2 : L) (q.2 : L)
      map_smul' := by
        intro c p
        exact (smul_add c (p.1 : L) (p.2 : L)).symm }
  have hi : Function.Injective a := by
    apply LinearMap.ker_eq_bot.mp
    apply bot_unique
    intro p hp
    have he : (p.1 : L) + (p.2 : L) = 0 := LinearMap.mem_ker.mp hp
    have hz : (p.1 : L) = 0 := by
      apply hdis _ p.1.property
      have hneg : (p.1 : L) = -(p.2 : L) := by
        rw [← sub_eq_zero, sub_neg_eq_add]
        exact he
      rw [hneg]
      exact S.toSubmodule.neg_mem p.2.property
    have hd : (p.2 : L) = 0 := by simpa only [hz, zero_add] using he
    change p = 0
    exact Prod.ext (Subtype.ext hz) (Subtype.ext hd)
  have ho : Function.Surjective a := by
    intro x
    obtain ⟨z, hz, d, hd, he⟩ := hsum x
    exact ⟨(⟨z, hz⟩, ⟨d, hd⟩), he⟩
  let e := LinearEquiv.ofBijective a ⟨hi, ho⟩
  refine ⟨e, fun _ _ => rfl, ?_⟩
  intro p q
  have hp : (p.1 : L) ∈ center ℂ L := p.1.property
  have hq : (q.1 : L) ∈ center ℂ L := q.1.property
  change ⁅(p.1 : L), (q.1 : L)⁆ + ⁅(p.2 : L), (q.2 : L)⁆ =
    ⁅(p.1 : L) + (p.2 : L), (q.1 : L) + (q.2 : L)⁆
  rw [centralL hp, zero_add, sumBracket hp hq]

end Splitting

/-- Central and semisimple decomposition used in the proof of
Lemma 3.23 of Nonlinear Riemann-Hilbert correspondence. The first
span identifies S with the derived Lie algebra of L. The second
span expresses perfectness of S. The linear equivalence is addition
and preserves the componentwise bracket, so it is an isomorphism
of complex Lie algebras. -/
lemma centralDerivedSplitting (L : Type*) [LieRing L] [LieAlgebra ℂ L]
    [FiniteDimensional ℂ L] (hr : radical ℂ L = center ℂ L) :
    ∃ S : LieIdeal ℂ L,
      S.toSubmodule = Submodule.span ℂ {w : L | ∃ x y : L, ⁅x, y⁆ = w} ∧
      LieAlgebra.IsSemisimple ℂ S ∧
      Submodule.span ℂ {w : S | ∃ x y : S, ⁅x, y⁆ = w} = ⊤ ∧
      ∃ e : ((center ℂ L) × S) ≃ₗ[ℂ] L,
        (∀ (z : center ℂ L) (d : S), e (z, d) = (z : L) + (d : L)) ∧
        ∀ p q : (center ℂ L) × S,
          e (⁅p.1, q.1⁆, ⁅p.2, q.2⁆) = ⁅e p, e q⁆ := by
  obtain ⟨S, hss, hsum, hdis⟩ := centralLevi hr
  have hp := perfectOfAtoms hss (noAbelianPart hr S hsum hdis)
  exact ⟨S, derivedOfComplement S hp hsum, hss, hp,
    additionEquivalence S hsum hdis⟩

end

end NzLean.HolomorphicConnections
