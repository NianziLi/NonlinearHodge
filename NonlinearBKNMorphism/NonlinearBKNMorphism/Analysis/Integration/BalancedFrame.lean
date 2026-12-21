import NonlinearBKNMorphism.Analysis.Integration.PushforwardBalance
import NonlinearBKNMorphism.Geometry.Graphs.UnitaryFrame
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Unitary frames for the positive pushforward in Remark 5.36

Fix the reference volume on the base. The pushed tensor divided by this
density identifies real covectors with vectors. Inverting the resulting
map gives a Hermitian form, whose unitary frame realizes the given
tensor. These are pointwise identities for the balanced integration
formula. No metric volume normalization is asserted.
-/

noncomputable section
namespace NonlinearBKNMorphism.Bochner

open Graphs MeasureTheory

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] {m : ℕ}

/-- A positive tensor of type (1,1) on real cotangent vectors. -/
structure PositiveBivector (b : Module.Basis (Fin m) ℝ B) (J : B →L[ℝ] B) where
  D : Fin m → Fin m → ℝ
  square : ∀ v, J (J v) = -v
  skew : ∀ q : B →L[ℝ] B →L[ℝ] ℝ,
    (∑ j, ∑ l, D j l * q (b l) (b j)) = -(∑ j, ∑ l, D j l * q (b j) (b l))
  invariant : ∀ q : B →L[ℝ] B →L[ℝ] ℝ,
    (∑ j, ∑ l, D j l * q (J (b j)) (J (b l))) = ∑ j, ∑ l, D j l * q (b j) (b l)
  positive : ∀ c : B →L[ℝ] ℝ, c ≠ 0 →
    0 < ∑ j, ∑ l, D j l * (c (b j) * -c (J (b l)))

namespace PositiveBivector

variable {b : Module.Basis (Fin m) ℝ B} {J : B →L[ℝ] B} (P : PositiveBivector b J)

/-- Contract the first covector index. -/
def sharp : Module.Dual ℝ B →ₗ[ℝ] B where
  toFun a := ∑ j, ∑ l, (P.D j l * a (b j)) • (b l)
  map_add' f h := by
    simp only [LinearMap.add_apply, mul_add, add_smul, Finset.sum_add_distrib]
  map_smul' r f := by
    simp only [RingHom.id_apply, LinearMap.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul,
      mul_left_comm r]

theorem sharp_eval (a c : Module.Dual ℝ B) :
    c (P.sharp a) = ∑ j, ∑ l, P.D j l * (a (b j) * c (b l)) := by
  simp only [sharp, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul, smul_eq_mul, mul_assoc]

variable [FiniteDimensional ℝ B]

theorem skew_eval (a c : Module.Dual ℝ B) : a (P.sharp c) = -c (P.sharp a) := by
  rw [P.sharp_eval, P.sharp_eval]
  simp_rw [mul_comm (c _ : ℝ) (a _)]
  exact P.skew (a.toContinuousLinearMap.smulRight c.toContinuousLinearMap)

theorem symmetric_eval (a c : Module.Dual ℝ B) :
    a (J (P.sharp c)) = c (J (P.sharp a)) := by
  let d := a.comp J.toLinearMap
  change d (P.sharp c) = (c.comp J.toLinearMap) (P.sharp a)
  rw [P.skew_eval, P.sharp_eval, P.sharp_eval]
  have h := P.invariant (a.toContinuousLinearMap.smulRight
    (c.comp J.toLinearMap).toContinuousLinearMap)
  change (∑ j, ∑ l, P.D j l * (a (J (b j)) * c (J (J (b l))))) =
    ∑ j, ∑ l, P.D j l * (a (b j) * c (J (b l))) at h
  simp only [P.square, map_neg, mul_neg, Finset.sum_neg_distrib] at h
  exact h

theorem positive_eval (a : Module.Dual ℝ B) (ha : a ≠ 0) :
    0 < -a (J (P.sharp a)) := by
  have h := P.positive a.toContinuousLinearMap (fun e => ha (congrArg
    ContinuousLinearMap.toLinearMap e))
  change 0 < -(a.comp J.toLinearMap) (P.sharp a)
  rw [P.sharp_eval]
  simp only [mul_neg, Finset.sum_neg_distrib] at h
  exact h

def equiv : Module.Dual ℝ B ≃ₗ[ℝ] B :=
  LinearEquiv.ofInjectiveOfFinrankEq P.sharp (by
    refine (injective_iff_map_eq_zero _).mpr ?_
    intro a ha
    by_contra hn
    have h := P.positive_eval a hn
    simp [ha] at h) Subspace.dual_finrank_eq

private def pairing : B →ₗ[ℝ] B →ₗ[ℝ] ℂ :=
  LinearMap.mk₂ ℝ (fun v w => (⟨-P.equiv.symm v (J w), -P.equiv.symm v w⟩ : ℂ))
    (by intros; apply Complex.ext <;> simp [add_comm])
    (by intros; apply Complex.ext <;> simp)
    (by intros; apply Complex.ext <;> simp [add_comm])
    (by intros; apply Complex.ext <;> simp)

def metric : Hermitian B J.toLinearMap where
  form := P.pairing
  linear_I v w := by
    apply Complex.ext <;> simp [pairing, P.square]
  symm v w := by
    have h₁ := P.symmetric_eval (P.equiv.symm v) (P.equiv.symm w)
    have h₂ := P.skew_eval (P.equiv.symm v) (P.equiv.symm w)
    change P.equiv.symm v (J (P.equiv (P.equiv.symm w))) =
      P.equiv.symm w (J (P.equiv (P.equiv.symm v))) at h₁
    change P.equiv.symm v (P.equiv (P.equiv.symm w)) =
      -P.equiv.symm w (P.equiv (P.equiv.symm v)) at h₂
    rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply] at h₁ h₂
    apply Complex.ext <;> simp [pairing, h₁, h₂]
  pos v hv := by
    have h := P.positive_eval (P.equiv.symm v) (by simpa using hv)
    change 0 < -P.equiv.symm v (J (P.equiv (P.equiv.symm v))) at h
    rw [LinearEquiv.apply_symm_apply] at h
    exact h

/-- Pointwise unitary coordinates for the metric recovered from D. -/
def unitary : Hermitian.Model P.metric (Module.finrank ℝ B / 2) :=
  Classical.choice (P.metric.model_nonempty P.square)

theorem sharp_unitary (a : Module.Dual ℝ B) :
    P.equiv a = ∑ i, (a (P.unitary.frame i) • J (P.unitary.frame i) -
      a (J (P.unitary.frame i)) • P.unitary.frame i) := by
  let e := P.unitary.frame
  let y := P.equiv a - ∑ i, (a (e i) • J (e i) - a (J (e i)) • e i)
  have unit (i j) : P.metric.form (e i) (e j) = if i = j then 1 else 0 := P.unitary.unitary i j
  have rotate (i j) : P.metric.form (e i) (J (e j)) = Complex.I * P.metric.form (e i) (e j) :=
    P.metric.linear_I _ _
  have val (i) : P.metric.form (e i) (P.equiv a) = ↑(a (e i)) * Complex.I - ↑(a (J (e i))) := by
    rw [P.metric.symm]
    apply Complex.ext <;> simp [metric, pairing]
  have reg (i) : P.metric.form (e i) y = 0 := by
    simp only [y, map_sub, map_sum, map_smul, val, rotate, unit, Complex.real_smul]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [Ne.symm hj]
    · simp
  have he : (⊤ : Submodule ℝ B) ≤ LinearMap.ker (P.metric.form.flip y) := by
    rw [← P.unitary.spans, Submodule.span_le]
    rintro _ (⟨i,rfl⟩ | ⟨i,rfl⟩)
    · exact reg i
    · change P.metric.form (J.toLinearMap (e i)) y = 0
      rw [P.metric.symm, P.metric.linear_I, P.metric.symm y, reg]
      simp
  have hyy : P.metric.form y y = 0 := he (Submodule.mem_top (x := y))
  apply sub_eq_zero.mp
  change y = 0
  by_contra hn
  have hp := P.metric.pos y hn
  rw [hyy, Complex.zero_re] at hp
  exact lt_irrefl _ hp

/-- In this unitary frame the inverse formula holds simultaneously
for every real bilinear test, including tests without symmetry. -/
theorem unitary_inverse (q : B →L[ℝ] B →L[ℝ] ℝ) :
    (∑ j, ∑ l, P.D j l * q (b j) (b l)) =
      ∑ i, (q (P.unitary.frame i) (J (P.unitary.frame i)) -
        q (J (P.unitary.frame i)) (P.unitary.frame i)) := by
  let e := P.unitary.frame
  have h (j : Fin m) : P.equiv (b.coord j) = ∑ l, P.D j l • b l := by
    change P.sharp (b.coord j) = _
    simp [sharp, Module.Basis.coord_apply, Finsupp.single_apply]
  have exp (u v : B) : (∑ j, b.coord j u * q (b j) v) = q u v := by
    have hq := congrArg (fun w => q w v) (b.sum_repr u)
    simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul] at hq
    exact hq
  calc
    _ = ∑ j, q (b j) (P.equiv (b.coord j)) := by
      simp only [h, map_sum, map_smul, smul_eq_mul]
    _ = ∑ i, ∑ j, (b.coord j (e i) * q (b j) (J (e i)) -
          b.coord j (J (e i)) * q (b j) (e i)) := by
      rw [Finset.sum_comm (f := fun i j => b.coord j (e i) * q (b j) (J (e i)) -
          b.coord j (J (e i)) * q (b j) (e i))]
      simp only [P.sharp_unitary, map_sum, map_sub, map_smul, smul_eq_mul, e]
    _ = _ := by simp only [Finset.sum_sub_distrib, exp, e]

/-- In complex base charts the unitary vectors are a complex basis,
with the original real scalar multiplication. -/
theorem complex_basis [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B]
    (hJ : ∀ u, J u = Complex.I • u) :
    ∃ e : Module.Basis (Fin (Module.finrank ℝ B / 2)) ℂ B, ⇑e = P.unitary.frame := by
  let W := Submodule.span ℂ (Set.range P.unitary.frame)
  have hu : (⊤ : Submodule ℝ B) ≤ W.restrictScalars ℝ := by
    rw [← P.unitary.spans, Submodule.span_le]
    rintro _ (⟨i,rfl⟩ | ⟨i,rfl⟩)
    · exact Submodule.subset_span ⟨i,rfl⟩
    · change J (P.unitary.frame i) ∈ W
      rw [hJ]
      exact W.smul_mem _ (Submodule.subset_span ⟨i,rfl⟩)
  have h : (⊤ : Submodule ℂ B) ≤ W := fun x _ => hu (Submodule.mem_top (x := x))
  have hd : Fintype.card (Fin (Module.finrank ℝ B / 2)) = Module.finrank ℂ B := by
    rw [Fintype.card_fin, ← Module.finrank_mul_finrank ℝ ℂ B, Complex.finrank_real_complex]
    omega
  exact ⟨basisOfTopLeSpanOfCardEqFinrank P.unitary.frame h hd,
    coe_basisOfTopLeSpanOfCardEqFinrank _ _ _⟩

end PositiveBivector

variable {V S F X : Type*} [MeasurableSpace B]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace V]
    [TopologicalSpace S] [MeasurableSpace S] [ChartedSpace B S]
    [TopologicalSpace F] [MeasurableSpace F] [ChartedSpace V F]
    [TopologicalSpace X] [MeasurableSpace X] [ChartedSpace (B × V) X]
    {μ : Measure X} {ν : Measure (B × V)} {σ : Measure S} {τ : Measure B}
    {δ : Measure F} {dV : Measure V} {n : ℕ} {T : VolumeAtlas μ ν}
    {g : Balanced T n} {A : VolumeAtlas σ τ} {C : VolumeAtlas δ dV}
    {π : X → S}

namespace FiberBlocks

omit [MeasurableSpace B] [MeasurableSpace V] in
/-- A real generating family in the adapted source coordinates projects
to a generating family on the base. -/
theorem projected_span (u v : Fin n → B × V)
    (hu : Submodule.span ℝ (Set.range u ∪ Set.range v) = ⊤) :
    Submodule.span ℝ (Set.range (fun j => (u j).1) ∪ Set.range (fun j => (v j).1)) = ⊤ := by
  let p := LinearMap.fst ℝ B V
  have hp : Function.Surjective p := fun b => ⟨(b,0),rfl⟩
  have he := congrArg (Submodule.map p) hu
  rw [Submodule.map_span, Set.image_union, ← Set.range_comp, ← Set.range_comp,
    Submodule.map_top, LinearMap.range_eq_top.mpr hp] at he
  exact he

/-- The source frame is compatible with the complex structure on the
base after projection, and its projections generate the real tangent. -/
structure ComplexProjection (P : FiberBlocks g A C π) where
  J : Fin A.count → S → B →L[ℝ] B
  square : ∀ i s, s ∈ (A.patch i).chart.source → ∀ u, J i s (J i s u) = -u
  pair : ∀ i s, s ∈ (A.patch i).chart.source → ∀ a x,
    x ∈ (T.patch (P.patch i a)).chart.source → π x = s → ∀ r,
    J i s (g.v (P.patch i a) x r).1 = (g.w (P.patch i a) x r).1
  spans : ∀ i a x, x ∈ (T.patch (P.patch i a)).chart.source →
    Submodule.span ℝ (Set.range (fun r => (g.v (P.patch i a) x r).1) ∪
      Set.range (fun r => (g.w (P.patch i a) x r).1)) = ⊤

namespace ComplexProjection
variable {P : FiberBlocks g A C π} (D : ComplexProjection P)
    [BorelSpace V] [FiniteDimensional ℝ V] [Measure.IsAddHaarMeasure dV] [Nonempty F]

/-- Divide the pushed density by the reference base density at s. -/
def normalized (i : Fin A.count) (s : S) (hs : s ∈ (A.patch i).chart.source) :
    PositiveBivector A.basis (D.J i s) := by
  let b := (A.patch i).chart s
  have hb : b ∈ (A.patch i).chart.target := (A.patch i).chart.map_source hs
  have pairs (a : Fin C.count) (y : F) (hy : y ∈ (C.patch a).chart.source) (r : Fin n) :
      D.J i s (g.v (P.patch i a) (P.fiber i b hb y).val r).1 =
        (g.w (P.patch i a) (P.fiber i b hb y).val r).1 :=
    D.pair i s hs a _ (P.inside i b hb a y hy)
      ((P.fiber i b hb y).property.trans ((A.patch i).chart.left_inv hs)) r
  refine ⟨fun j l => (A.patch i).jac s * P.push i j l b, D.square i s hs, ?_, ?_, ?_⟩
  · intro q
    simp only [mul_assoc, ← Finset.mul_sum, P.push_skew i b hb q, mul_neg]
  · intro q
    simp only [mul_assoc, ← Finset.mul_sum, P.push_invariant i b hb _ (D.square i s hs) pairs q]
  · intro c hc
    simp only [mul_assoc, ← Finset.mul_sum]
    exact mul_pos ((A.patch i).positive s hs) (P.push_covector_positive i b hb _
      (D.square i s hs) pairs (fun a y hy => D.spans i a _ (P.inside i b hb a y hy)) c hc)

variable [FiniteDimensional ℝ B]

open scoped Classical in
def frame (i : Fin A.count) (s : S) : Fin (Module.finrank ℝ B / 2) → B :=
  if hs : s ∈ (A.patch i).chart.source then (D.normalized i s hs).unitary.frame else 0

theorem frame_eq (i : Fin A.count) (s : S) (hs : s ∈ (A.patch i).chart.source) :
    D.frame i s = (D.normalized i s hs).unitary.frame := by rw [frame, dite_eq_left hs]

/-- The pushed tensor has a balanced realization in genuine unitary
pairs at every point of each base chart. -/
def unitaryBalance : Balanced A (Module.finrank ℝ B / 2) where
  D := P.push
  v := D.frame
  w i s r := D.J i s (D.frame i s r)
  smooth := P.smooth
  closed := P.closed
  inverse := by
    intro i s hs q
    rw [D.frame_eq i s hs]
    have h := (D.normalized i s hs).unitary_inverse q
    simp only [normalized, mul_assoc, ← Finset.mul_sum] at h
    exact h

theorem frame_unitary (i : Fin A.count) (s : S) (hs : s ∈ (A.patch i).chart.source)
    (j l : Fin (Module.finrank ℝ B / 2)) :
    (D.normalized i s hs).metric.form (D.unitaryBalance.v i s j) (D.unitaryBalance.v i s l) =
      if j = l then 1 else 0 := by
  change (D.normalized i s hs).metric.form (D.frame i s j) (D.frame i s l) = _
  rw [D.frame_eq i s hs]
  exact (D.normalized i s hs).unitary.unitary _ _

theorem frame_rotation (i : Fin A.count) (s : S) (r : Fin (Module.finrank ℝ B / 2)) :
    D.unitaryBalance.w i s r = D.J i s (D.unitaryBalance.v i s r) := rfl

theorem frame_spans (i : Fin A.count) (s : S) (hs : s ∈ (A.patch i).chart.source) :
    Submodule.span ℝ (Set.range (D.unitaryBalance.v i s) ∪
      Set.range (D.unitaryBalance.w i s)) = ⊤ := by
  change Submodule.span ℝ (Set.range (D.frame i s) ∪ Set.range (D.J i s ∘ D.frame i s)) = ⊤
  rw [D.frame_eq i s hs]
  exact (D.normalized i s hs).unitary.spans

theorem frame_basis [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B]
    (i : Fin A.count) (s : S) (hs : s ∈ (A.patch i).chart.source)
    (hJ : ∀ u, D.J i s u = Complex.I • u) :
    ∃ e : Module.Basis (Fin (Module.finrank ℝ B / 2)) ℂ B, ⇑e = D.unitaryBalance.v i s := by
  change ∃ e : Module.Basis (Fin (Module.finrank ℝ B / 2)) ℂ B, ⇑e = D.frame i s
  rw [D.frame_eq i s hs]
  exact (D.normalized i s hs).complex_basis hJ

end ComplexProjection
end FiberBlocks
end NonlinearBKNMorphism.Bochner
