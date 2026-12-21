import NonlinearBKNMorphism.Geometry.Linearization.Curvature

/-!
# Curvature under holomorphic base change

The base map is not assumed to have full rank. The proof works with the
actual second Fréchet derivative of the map. Its two contributions cancel
for equal types and vanish separately for opposite types. The vertical
bracket is taken at a fixed base point, exactly as in the first paper.
-/

noncomputable section

namespace NonlinearBKNMorphism.Products

open NzLean.DifferentialGeometry.Lemma232
open NzLean.ComplexGeometry.AssociatedBundle
open NonlinearBKNMorphism.Linearization
open Complex

universe u
variable {S B V : Type u}
  [NormedAddCommGroup S] [NormedSpace ℝ S] [NormedSpace ℂ S] [IsScalarTower ℝ ℂ S]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V]

/-- Pure coefficient on the base, with `true` denoting a holomorphic slot. -/
def Pure (p : Bool) (A : B →L[ℝ] V) : Prop :=
  ∀ w, A (I • w) = if p then I • A w else -(I • A w)

def pull (π : S → B) (A : B × V → B →L[ℝ] V) (x : S × V) : S →L[ℝ] V :=
  (A (π x.1, x.2)).comp ((fderiv ℂ π x.1).restrictScalars ℝ)

omit [IsScalarTower ℝ ℂ B] [IsScalarTower ℝ ℂ V] in
theorem split_pure {A : B →L[ℝ] V} {q : Bool} (hq : Pure q A) (p : Bool) (x : B) :
    splitC p (A x) (A (I • x)) = if p = q then A x else 0 := by
  rw [hq]
  cases p <;> cases q <;>
    simp [splitC, coeff10, coeff01, smul_neg, smul_smul, I_mul_I, sub_neg_eq_add,
      ← two_smul ℂ, inv_smul_smul₀ (show (2 : ℂ) ≠ 0 by norm_num)]

omit [IsScalarTower ℝ ℂ V] in
theorem pull_pure (π : S → B) (A : B × V → B →L[ℝ] V) (s : S) (z : V)
    {p : Bool} (hA : Pure p (A (π s,z))) : Pure p (pull π A (s,z)) := by
  intro w
  change A (π s,z) (fderiv ℂ π s (I • w)) = _
  rw [map_smul, hA]
  rfl

omit [IsScalarTower ℝ ℂ V] in
/-- Fiber holomorphicity is preserved without inverting the base map. -/
theorem pull_relative (π : S → B) (A : B × V → B →L[ℝ] V) (s : S) (z : V)
    (h : ∀ v, DifferentiableAt ℂ (fun y => A (π s,y) v) z) (v : S) :
    DifferentiableAt ℂ (fun y => pull π A (s,y) v) z :=
  h (fderiv ℂ π s v)

variable {π : S → B} {A C : B × V → B →L[ℝ] V} {s : S} {z : V}

omit [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V] in
private theorem diff_pull
    (hπ : ContDiffAt ℂ 2 π s) (hA : DifferentiableAt ℝ (fun b => A (b,z)) (π s))
    (v w : S) :
    fderiv ℝ (fun t => pull π A (t,z) w) s v =
      fderiv ℝ (fun b => A (b,z) (fderiv ℂ π s w)) (π s) (fderiv ℂ π s v) +
        A (π s,z) (fderiv ℂ (fderiv ℂ π) s v w) := by
  have hπ₁ := (hπ.differentiableAt two_ne_zero).hasFDerivAt.restrictScalars ℝ
  have hπ₂ := (hπ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hv := (hπ₂.hasFDerivAt.clm_apply (hasFDerivAt_const (𝕜 := ℂ) w s)).restrictScalars ℝ
  have hu := (hA.hasFDerivAt.comp s hπ₁).clm_apply hv
  have hc := hA.hasFDerivAt.clm_apply (hasFDerivAt_const (𝕜 := ℝ) (fderiv ℂ π s w) (π s))
  change fderiv ℝ (fun t => A (π t,z) (fderiv ℂ π t w)) s v = _
  simp only [Function.comp_apply] at hu
  rw [hu.fderiv, hc.fderiv]
  simp [ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply, add_comm]

omit [IsScalarTower ℝ ℂ V] in
theorem delta_pull
    (hπ : ContDiffAt ℂ 2 π s) (hA : DifferentiableAt ℝ (fun b => A (b,z)) (π s))
    {q : Bool} (hq : Pure q (A (π s,z))) (p : Bool) (v w : S) :
    delta p (fun t => pull π A (t,z) w) s v =
      delta p (fun b => A (b,z) (fderiv ℂ π s w)) (π s) (fderiv ℂ π s v) +
      (if p = q then A (π s,z) (fderiv ℂ (fderiv ℂ π) s v w) else 0) := by
  unfold delta
  rw [diff_pull hπ hA, diff_pull hπ hA, map_smul (fderiv ℂ π s),
    map_smul (fderiv ℂ (fderiv ℂ π) s), smul_apply, splitC_add, split_pure hq]

omit [IsScalarTower ℝ ℂ V] in
/-- Curvature naturality in all four bidegrees (Lemma 5.26). When the
slots have equal type they come from the same connection coefficient. -/
theorem pull_curvature
    (hπ : ContDiffAt ℂ 2 π s)
    (hA : DifferentiableAt ℝ (fun b => A (b,z)) (π s))
    (hC : DifferentiableAt ℝ (fun b => C (b,z)) (π s))
    {p q : Bool} (hp : Pure p (A (π s,z))) (hq : Pure q (C (π s,z)))
    (hs : p = q → A = C) (v w : S) :
    chartCurvature p q (fun y => pull π A y v) (fun y => pull π C y w) (s,z) v w =
      chartCurvature p q (fun y => A y (fderiv ℂ π s v))
        (fun y => C y (fderiv ℂ π s w)) (π s,z) (fderiv ℂ π s v) (fderiv ℂ π s w) := by
  unfold chartCurvature
  rw [delta_pull hπ hC hq, delta_pull hπ hA hp]
  by_cases he : p = q
  · subst q
    obtain rfl := hs rfl
    rw [ite_eq_left rfl, ite_eq_left rfl, (hπ.isSymmSndFDerivAt (by simp)).eq v w,
      add_sub_add_right_eq_sub]
    rfl
  · rw [ite_eq_right he, ite_eq_right (Ne.symm he), add_zero, add_zero]
    rfl

omit [IsScalarTower ℝ ℂ V] in
/-- Naturality of the mixed pseudo-curvature of D''. -/
theorem pull_mixedPseudo (hπ : ContDiffAt ℂ 2 π s)
    (hA : DifferentiableAt ℝ (fun b => A (b,z)) (π s))
    (hp : Pure true (A (π s,z))) (v w : S) :
    mixedPseudo (fun y => pull π C y w) (fun y => pull π A y v) (s,z) w =
      mixedPseudo (fun y => C y (fderiv ℂ π s w))
        (fun y => A y (fderiv ℂ π s v)) (π s,z) (fderiv ℂ π s w) := by
  unfold mixedPseudo
  rw [delta_pull hπ hA hp, ite_eq_right (by decide : false ≠ true), add_zero]
  rfl

omit [IsScalarTower ℝ ℂ V] in
/-- The conjugate mixed pseudo-curvature has only a holomorphic base derivative. -/
theorem pull_mixedPrime (hπ : ContDiffAt ℂ 2 π s)
    (hC : DifferentiableAt ℝ (fun b => C (b,z)) (π s))
    (hq : Pure false (C (π s,z))) (v w : S) :
    delta true (fun x => pull π C (x,z) w) s v +
      fieldBracket (fun y => pull π A (s,y) v) (fun y => pull π C (s,y) w) z =
      delta true (fun b => C (b,z) (fderiv ℂ π s w)) (π s) (fderiv ℂ π s v) +
      fieldBracket (fun y => A (π s,y) (fderiv ℂ π s v))
        (fun y => C (π s,y) (fderiv ℂ π s w)) z := by
  rw [delta_pull hπ hC hq, ite_eq_right (by decide : true ≠ false), add_zero]
  rfl

/-- Coefficients of D and D'' on a bundle chart. -/
structure Coefficients (B V : Type u) [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup V] [NormedSpace ℝ V] where
  total : Bool → B × V → B →L[ℝ] V
  dbar : B × V → B →L[ℝ] V
  theta : B × V → B →L[ℝ] V

namespace Coefficients

variable (D : Coefficients B V)

def pullback (π : S → B) : Coefficients S V :=
  ⟨fun p => pull π (D.total p), pull π D.dbar, pull π D.theta⟩

/-- Differentiability in the base and linearity or antilinearity in the slot. -/
def Regular (x : B) (z : V) : Prop :=
  (∀ p, Pure p (D.total p (x,z)) ∧ DifferentiableAt ℝ (fun b => D.total p (b,z)) x) ∧
  Pure false (D.dbar (x,z)) ∧ DifferentiableAt ℝ (fun b => D.dbar (b,z)) x ∧
  Pure true (D.theta (x,z)) ∧ DifferentiableAt ℝ (fun b => D.theta (b,z)) x

/-- The full curvature F and the three coefficients G⁰², G¹¹, G²⁰. -/
def tensors (x : B) (z : V) (v w : B) : (Bool → Bool → V) × V × V × V :=
  (fun p q => chartCurvature p q (fun y => D.total p y v)
    (fun y => D.total q y w) (x,z) v w,
   chartCurvature false false (fun y => D.dbar y v) (fun y => D.dbar y w) (x,z) v w,
   mixedPseudo (fun y => D.dbar y w) (fun y => D.theta y v) (x,z) w,
   fieldBracket (fun y => D.theta (x,y) v) (fun y => D.theta (x,y) w) z)

omit [IsScalarTower ℝ ℂ V] in
theorem pull_tensors (hπ : ContDiffAt ℂ 2 π s) (hr : D.Regular (π s) z) (v w : S) :
    (D.pullback π).tensors s z v w =
      D.tensors (π s) z (fderiv ℂ π s v) (fderiv ℂ π s w) := by
  obtain ⟨ht, hd, hd', hθ, hθ'⟩ := hr
  refine Prod.ext (funext fun p => funext fun q => ?_) (Prod.ext ?_ (Prod.ext ?_ rfl))
  · exact pull_curvature hπ (ht p).2 (ht q).2 (ht p).1 (ht q).1
      (fun h => congrArg D.total h) v w
  · exact pull_curvature hπ hd' hd' hd hd (fun _ => rfl) v w
  · exact pull_mixedPseudo (C := D.dbar) hπ hθ' hθ v w

def Harmonic : Prop := ∀ x z v w, D.tensors x z v w = 0

omit [IsScalarTower ℝ ℂ V] in
/-- Descent across the branch locus requires only density of the images
of submersion points. Continuity is required for the original tensors
with the fiber point and both base arguments fixed. -/
theorem pull_harmonic_iff (hπ : ContDiff ℂ 2 π)
    (hr : ∀ x z, D.Regular x z)
    (hc : ∀ z v w, Continuous fun x => D.tensors x z v w)
    (hreg : Dense (π '' {s | Function.Surjective (fderiv ℂ π s)})) :
    (D.pullback π).Harmonic ↔ D.Harmonic := by
  constructor
  · intro h x z v w
    have he : IsClosed {b | D.tensors b z v w = 0} :=
      isClosed_eq (hc z v w) continuous_const
    refine closure_minimal ?_ he (hreg x)
    · rintro _ ⟨s, hs, rfl⟩
      change Function.Surjective (fderiv ℂ π s) at hs
      obtain ⟨u, rfl⟩ := hs v
      obtain ⟨t, rfl⟩ := hs w
      exact (D.pull_tensors (hπ.contDiffAt) (hr _ z) u t).symm.trans (h s z u t)
  · intro h s z v w
    exact (D.pull_tensors (hπ.contDiffAt) (hr _ z) v w).trans (h _ _ _ _)

end Coefficients

end NonlinearBKNMorphism.Products
