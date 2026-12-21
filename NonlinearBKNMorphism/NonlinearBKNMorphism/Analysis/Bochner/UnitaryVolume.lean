import NonlinearBKNMorphism.Analysis.Bochner.HermitianSections
import NonlinearBKNMorphism.Algebra.ExteriorPowers.Wedge
import NonlinearBKNMorphism.Cohomology.Transgression.Exterior

/-!
# Unitary frames and the top exterior power

A positive (1,1)-form gives an inner product on each tangent space.
A pointwise orthonormal basis suffices. The top power is evaluated on
real tangent vectors by the determinant pairing on covectors.
-/

noncomputable section
namespace NonlinearBKNMorphism.Bochner

open Bundle Filter Set MeasureTheory TopologicalSpace Coupling
open scoped Manifold Topology ContDiff

universe u v w z

section Unitary

private theorem orthogonal_basis {B : Type*} [AddCommGroup B] [Module ℝ B] [Module ℂ B]
    [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B]
    (J : B →ₗ[ℝ] B) (hJ : ∀ x, J x = Complex.I • x)
    (g : Graphs.Hermitian B J) :
    ∃ e : Module.Basis (Fin (Module.finrank ℂ B)) ℂ B,
      ∀ i j, g.form (e i) (e j) = if i = j then 1 else 0 := by
  have hm (x y : B) (a : ℂ) : g.form x (a • y) = a * g.form x y := by
    have e : a • y = a.re • y + a.im • J y := by
      rw [hJ, ← IsScalarTower.algebraMap_smul ℂ a.re, ← IsScalarTower.algebraMap_smul ℂ a.im]
      change _ = (a.re : ℂ) • y + (a.im : ℂ) • Complex.I • y
      rw [← mul_smul, ← add_smul, Complex.re_add_im]
    rw [e, map_add, map_smul, map_smul, g.linear_I, Complex.real_smul,
      Complex.real_smul, ← mul_assoc, ← add_mul, Complex.re_add_im]
  let core : InnerProductSpace.Core ℂ B :=
    { inner := fun x y => g.form x y
      conj_inner_symm := fun x y => (g.symm x y).symm
      re_inner_nonneg := by
        intro x
        change 0 ≤ (g.form x x).re
        by_cases h : x = 0
        · simp [h]
        · exact (g.pos x h).le
      add_left := fun x y z => LinearMap.congr_fun (map_add g.form x y) z
      smul_left := by
        intro x y z
        change g.form (z • x) y = star z * g.form x y
        rw [g.symm, hm, star_mul, mul_comm, ← g.symm]
      definite := by
        intro x hx
        by_contra h
        have hp := g.pos x h
        rw [show g.form x x = 0 from hx, Complex.zero_re] at hp
        exact lt_irrefl _ hp }
  let _ : NormedAddCommGroup B := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)
  let _ : InnerProductSpace ℂ B := InnerProductSpace.ofCore core.toCore
  let e := stdOrthonormalBasis ℂ B
  exact ⟨e.toBasis, e.inner_eq_ite⟩

variable {B S : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
  [IsScalarTower ℝ ℂ B] [TopologicalSpace S] [ChartedSpace B S]
  [FiniteDimensional ℂ B] [IsManifold 𝓘(ℂ,B) 1 S]
  (Ω : Subfibrations.TwoForm B S)
  (hΩ : Subfibrations.Hermitian (baseComplex B S) Ω)

local instance : IsManifold 𝓘(ℝ,B) ∞ S := Graphs.realBaseSmooth B S

private def tangentHermitian (hΩ : Subfibrations.Hermitian (baseComplex B S) Ω) (s : S) :
    Graphs.Hermitian B ((Complex.I • (LinearMap.id : B →ₗ[ℂ] B)).restrictScalars ℝ) := by
  let M := Graphs.Hamiltonian.bilinear (Global.val Ω s)
  exact {
    form := LinearMap.mk₂ ℝ (fun v w => (M v (Complex.I • w) : ℂ) + (M v w : ℂ) * Complex.I)
      (by intros; simp; ring) (by intros; simp; ring)
      (by intros; simp [smul_add]; ring)
      (by intros; simp [smul_comm Complex.I (_ : ℝ)]; ring)
    linear_I := by
      intro v w
      change (M v (Complex.I • Complex.I • w) : ℂ) + (M v (Complex.I • w) : ℂ) * Complex.I =
        Complex.I * ((M v (Complex.I • w) : ℂ) + (M v w : ℂ) * Complex.I)
      rw [smul_smul, Complex.I_mul_I, neg_one_smul, map_neg, Complex.ofReal_neg,
        mul_add, mul_left_comm Complex.I _ Complex.I, Complex.I_mul_I]
      ring
    symm := by
      intro v w
      have h : M v (Complex.I • w) = M w (Complex.I • v) := (baseMetric Ω hΩ).symm s v w
      have hs : M v w = -M w v := swap_two _ _ _
      simp only [LinearMap.mk₂_apply, h, star_add, star_mul, Complex.star_def,
        Complex.conj_ofReal, Complex.conj_I, hs, Complex.ofReal_neg]
      ring
    pos := by
      intro v hv
      simp only [LinearMap.mk₂_apply, Complex.add_re, Complex.ofReal_re, Complex.mul_I_re,
        Complex.ofReal_im, neg_zero, add_zero]
      exact (baseMetric Ω hΩ).pos s v hv }

include hΩ in
/-- Orthonormal bases can be chosen independently at all points, without
a triviality assumption on the tangent bundle. -/
theorem exists_unitary :
    ∃ fr : S → Module.Basis (Fin (Module.finrank ℂ B)) ℂ B, Unitary Ω fr := by
  choose e he using fun s => orthogonal_basis _ (fun _ => rfl) (tangentHermitian Ω hΩ s)
  refine ⟨e, ?_⟩
  intro s i j
  let M := Graphs.Hamiltonian.bilinear (Global.val Ω s)
  have h (a b) :
      (M (e s a) (Complex.I • e s b) : ℂ) + (M (e s a) (e s b) : ℂ) * Complex.I =
        if a = b then 1 else 0 := he s a b
  have hr (a b) : M (e s a) (Complex.I • e s b) = if a = b then 1 else 0 := by
    simpa [apply_ite] using congrArg Complex.re (h a b)
  have hi (a b) : M (e s a) (e s b) = 0 := by
    simpa [apply_ite] using congrArg Complex.im (h a b)
  have hj (v w : B) : M (Complex.I • v) (Complex.I • w) = M v w := hΩ.2.1 s v w
  change M (realFrame (e s) i) (Complex.I • realFrame (e s) j) = _
  cases i <;> cases j
  · simpa [realFrame] using hr _ _
  · simp [realFrame, smul_smul, hi]
  · simp [realFrame, hj, hi]
  · simp only [realFrame, Sum.elim_inr, hj, hr, Sum.inr.injEq]

/-- A pointwise unitary basis selected from the metric. -/
def unitaryFrame (h : Subfibrations.Hermitian (baseComplex B S) Ω) :
    S → Module.Basis (Fin (Module.finrank ℂ B)) ℂ B :=
  (exists_unitary Ω h).choose

theorem unitaryFrame_spec : Unitary Ω (unitaryFrame Ω hΩ) := (exists_unitary Ω hΩ).choose_spec

end Unitary

section Exterior

open ExteriorAlgebra

variable {B W : Type*} [AddCommGroup B] [Module ℝ B] [AddCommGroup W] [Module ℝ W]
  {n : ℕ}

/-- Put two families in the order x₁,y₁,…,xₙ,yₙ. -/
def interleave {T : Type*} : {n : ℕ} → (Fin n → T) → (Fin n → T) → Fin (2*n) → T
  | 0, _, _ => Fin.elim0
  | n + 1, x, y => Matrix.vecCons (x 0) (Matrix.vecCons (y 0)
      (interleave (n := n) (fun i => x i.succ) (fun i => y i.succ)))

private theorem interleave_sum {T : Type*} (x y : Fin n → T) (f : T → ℝ) :
    ∑ i, f (interleave x y i) = ∑ i, (f (x i) + f (y i)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [interleave]
    erw [Fin.sum_univ_succ (n := 2*n+1), Fin.sum_univ_succ (n := 2*n),
      Fin.sum_univ_succ (n := n)]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_succ]
    rw [ih]
    ring

/-- Expansion of the actual exterior power, including in dimension zero. -/
theorem volumeForm_power (x y : Fin n → W) :
    Transgression.volumeForm x y ^ n =
      (n.factorial : ℝ) • ιMulti ℝ (2*n) (interleave x y) := by
  induction n with
  | zero => simp [ιMulti_zero_apply]
  | succ n ih =>
    let X (i : Fin n) := x i.succ
    let Y (i : Fin n) := y i.succ
    have h : Transgression.volumeForm x y =
        (1 : ℝ) • Transgression.pair (x 0) (y 0) + Transgression.volumeForm X Y := by
      rw [one_smul]
      exact Fin.sum_univ_succ _
    rw [h]
    have e := Transgression.normalized_power X Y (x 0) (y 0) 1
    have hne : (n : ℝ) + 1 ≠ 0 := by positivity
    rw [inv_smul_eq_iff₀ hne, one_smul, one_smul, ih, mul_smul_comm, smul_smul] at e
    rw [one_smul, e, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    rw [interleave]
    erw [ιMulti_succ_apply (n := 2*n+1), ιMulti_succ_apply (n := 2*n)]
    simp only [Matrix.cons_val_zero, Transgression.pair, mul_assoc]
    rfl

private def evaluateCovector {d : ℕ} (v : Fin d → B) : Module.Dual ℝ B →ₗ[ℝ] (Fin d → ℝ) where
  toFun f i := f (v i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Evaluate an exterior algebra element on d ordered vectors. The
homogeneous degree d pairing is the determinant of the evaluations. -/
def wedgeEval {d : ℕ} (v : Fin d → B) : ExteriorAlgebra ℝ (Module.Dual ℝ B) →ₗ[ℝ] ℝ :=
  liftAlternating (Pi.single d (Matrix.detRowAlternating.compLinearMap (evaluateCovector v)))

theorem wedgeEval_multi {d : ℕ} (v : Fin d → B) (f : Fin d → Module.Dual ℝ B) :
    wedgeEval v (ιMulti ℝ d f) = (Matrix.of fun i j => f i (v j)).det := by
  rw [wedgeEval, liftAlternating_apply_ιMulti, Pi.single_eq_same]
  rfl

variable [Module ℂ B] [IsScalarTower ℝ ℂ B]

theorem baseOmega_power (e : Module.Basis (Fin n) ℂ B) (v : Fin (2*n) → B) :
    wedgeEval v (baseOmega e ^ n) = (n.factorial : ℝ) *
      (Matrix.of fun i j => interleave (dx e) (dy e) i (v j)).det := by
  change wedgeEval v (Transgression.volumeForm (dx e) (dy e) ^ n) = _
  rw [volumeForm_power, map_smul, wedgeEval_multi, smul_eq_mul]

end Exterior

section Volume

variable {B S : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
  [IsScalarTower ℝ ℂ B] [TopologicalSpace S] [ChartedSpace B S]
  [FiniteDimensional ℂ B] [IsManifold 𝓘(ℂ,B) 1 S]
  {Ω : Subfibrations.TwoForm B S} (hΩ : Subfibrations.Hermitian (baseComplex B S) Ω)
  {n : ℕ} {fr : S → Module.Basis (Fin n) ℂ B} (hu : Unitary Ω fr)

local instance : IsManifold 𝓘(ℝ,B) ∞ S := Graphs.realBaseSmooth B S
local instance : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B

include hu in
/-- In a unitary coframe the real metric is the sum of the real coordinate
products. This applies to arbitrary tangent vectors. -/
theorem metric_coordinates (s : S) (v w : B) :
    (baseMetric Ω hΩ).form s v w =
      ∑ i, interleave (dx (fr s)) (dy (fr s)) i v *
        interleave (dx (fr s)) (dy (fr s)) i w := by
  let e := fr s
  let g := (baseMetric Ω hΩ).form s
  have he (a b) : g (realFrame e a) (realFrame e b) = if a = b then 1 else 0 := hu s a b
  have hv (u : B) := unitary_expansion e g he u
  have hx (u : B) (i : Fin n) : g u (e i) = dx e i u := by
    have h := congrArg (dx e i) (hv u)
    simp only [map_add, map_sum, map_smul, smul_eq_mul, Fintype.sum_sum_type,
      realFrame, Sum.elim_inl, Sum.elim_inr, (unitary_coordinates e i _).1,
      (unitary_coordinates e i _).2.2.1, mul_zero, Finset.sum_const_zero, add_zero,
      mul_ite, mul_one, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
    exact h
  have hy (u : B) (i : Fin n) : g u (Complex.I • e i) = dy e i u := by
    have h := congrArg (dy e i) (hv u)
    simp only [map_add, map_sum, map_smul, smul_eq_mul, Fintype.sum_sum_type,
      realFrame, Sum.elim_inl, Sum.elim_inr, (unitary_coordinates e i _).2.1,
      (unitary_coordinates e i _).2.2.2, mul_zero, Finset.sum_const_zero, zero_add,
      mul_ite, mul_one, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
    exact h
  have h := congrArg (g v) (hv w)
  simp only [map_add, map_sum, map_smul, smul_eq_mul, Fintype.sum_sum_type,
    realFrame, Sum.elim_inl, Sum.elim_inr, hx, hy] at h
  rw [interleave_sum _ _ (fun f : B →ₗ[ℝ] ℝ => f v * f w), Finset.sum_add_distrib]
  simpa only [mul_comm] using h.symm

include hu in
/-- Absolute evaluation of the top exterior power on any real frame. -/
theorem wedgeEval_eq_gram (s : S) (v : Fin (2*n) → B) :
    |wedgeEval v (baseOmega (fr s) ^ n)| =
      (n.factorial : ℝ) * Real.sqrt |(Matrix.of fun i j =>
        (baseMetric Ω hΩ).form s (v i) (v j)).det| := by
  let M := Matrix.of fun i j => interleave (dx (fr s)) (dy (fr s)) i (v j)
  have h : Matrix.of (fun i j => (baseMetric Ω hΩ).form s (v i) (v j)) = M.transpose * M := by
    ext i j
    exact metric_coordinates hΩ hu s (v i) (v j)
  rw [h, Matrix.det_mul, Matrix.det_transpose, ← sq, abs_of_nonneg (sq_nonneg M.det),
    Real.sqrt_sq_eq_abs, baseOmega_power, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ n.factorial)]

omit [FiniteDimensional ℂ B] [IsManifold 𝓘(ℂ,B) 1 S] in
include hu in
/-- The exterior representative is computed from the original form,
without introducing a second fundamental form. -/
theorem exterior_fundamental (s : S) :
    exterior (fr s) (fun a b => Global.val Ω s ![a,b]) = baseOmega (fr s) := by
  let e := fr s
  let J (v : B) := Complex.I • v
  let M := Graphs.Hamiltonian.bilinear (Global.val Ω s)
  have hxy (i j : Fin n) : M (e i) (J (e j)) = if i = j then 1 else 0 := by
    simpa only [realFrame, Sum.elim_inl, Sum.inl.injEq] using! hu s (.inl i) (.inl j)
  have hxx (i j : Fin n) : M (e i) (e j) = 0 := by
    have h : M (e i) (Complex.I • Complex.I • e j) = 0 := by
      simpa only [realFrame, Sum.elim_inl, Sum.elim_inr, Sum.inl_ne_inr, ite_false]
        using! hu s (.inl i) (.inr j)
    rw [smul_smul, Complex.I_mul_I, neg_one_smul, map_neg, neg_eq_zero] at h
    exact h
  have hyx (i j : Fin n) : M (J (e i)) (e j) = -M (e j) (J (e i)) := swap_two _ _ _
  have hyy (i j : Fin n) : M (J (e i)) (J (e j)) = 0 := by
    simpa only [realFrame, Sum.elim_inl, Sum.elim_inr, Sum.inr_ne_inl, ite_false]
      using! hu s (.inr i) (.inl j)
  change HermitianTwoForm.form (dx e) (dy e) (fun i => M (e i) (J (e i)))
    (fun i j => M (e i) (e j)) (fun i j => M (e i) (J (e j)))
    (fun i j => M (J (e i)) (e j)) (fun i j => M (J (e i)) (J (e j))) = _
  unfold HermitianTwoForm.form
  refine (congrArg₂ (· + ·) ?_ ?_).trans (add_zero _)
  · simp only [hxy, ite_true, one_smul]
    rfl
  · refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j hj => ?_
    have hij := (Finset.mem_filter.mp hj).2.ne
    simp [HermitianTwoForm.off, hxx, hyy, hyx, hxy, hij, hij.symm]

/-- The real tangent vectors used for evaluating top forms in a chart. -/
def chartVectors (b : Module.Basis (Fin (2*n)) ℝ B) (p s : S) (i : Fin (2*n)) : B :=
  (trivializationAt B (TangentSpace 𝓘(ℝ,B)) p).symmL ℝ s (b i)

/-- Top exterior power of Ω, written in the chosen unitary coframe. -/
def omegaTop (Ω : Subfibrations.TwoForm B S) (fr : S → Module.Basis (Fin n) ℂ B) (s : S) :=
  exterior (fr s) (fun a b => Global.val Ω s ![a,b]) ^ n

include hu in
/-- Exact comparison of exterior and Riemannian densities. -/
theorem wedge_density (b : Module.Basis (Fin (2*n)) ℝ B) (p s : S) :
    |wedgeEval (chartVectors b p s) (omegaTop Ω fr s)| = (baseMetric Ω hΩ).density b n p s := by
  rw [omegaTop, exterior_fundamental hu, wedgeEval_eq_gram hΩ hu]
  unfold MetricTensor.density
  congr 4
  ext i j
  rw [LinearMap.BilinForm.toMatrix_apply]
  rfl

include hΩ hu in
/-- An alternating contraction is independent of the pointwise unitary
basis. This also applies to the difference of two two-forms. -/
theorem unitary_contraction {fr' : S → Module.Basis (Fin n) ℂ B} (hu' : Unitary Ω fr')
    (s : S) (A : LinearMap.BilinForm ℝ B) (hA : A.IsAlt) :
    contraction (fr s) (fun a b => A a b) = contraction (fr' s) (fun a b => A a b) := by
  let J := (Complex.I • (LinearMap.id : B →ₗ[ℂ] B)).restrictScalars ℝ
  let M := A.comp LinearMap.id J
  let g := (baseMetric Ω hΩ).form s
  let b := Module.finBasis ℝ B
  let G := Matrix.of fun j k => g (b j) (b k)
  have he (e : S → Module.Basis (Fin n) ℂ B) (h : Unitary Ω e) :
      2 * contraction (e s) (fun a b => A a b) =
        ∑ j, ∑ k, G⁻¹ j k * M (b j) (b k) := by
    let r := realFrame (e s)
    have ht := inverse_matrix b LinearMap.id LinearMap.id (fun _ => rfl) (fun _ => rfl)
      r r g (unitary_expansion _ _ (h s))
    have hR : G⁻¹ = Matrix.of (fun j k => ∑ i, b.coord j (r i) * b.coord k (r i)) :=
      Matrix.inv_eq_right_inv ht
    rw [hR]
    refine Eq.trans ?_ (expand_pair b LinearMap.id LinearMap.id (fun _ => rfl) r r M)
    have hx (v : B) : M (Complex.I • v) (Complex.I • v) = A v (Complex.I • v) := by
      change A (Complex.I • v) (Complex.I • Complex.I • v) = _
      rw [smul_smul, Complex.I_mul_I, neg_one_smul, map_neg]
      have ha := hA (v + Complex.I • v)
      simp only [map_add, LinearMap.add_apply, hA v, hA (Complex.I • v)] at ha
      linarith
    simp only [r, Fintype.sum_sum_type, realFrame, Sum.elim_inl, Sum.elim_inr,
      hx, two_mul]
    rfl
  exact mul_left_cancel₀ (two_ne_zero (α := ℝ)) ((he fr hu).trans (he fr' hu').symm)

variable [MeasurableSpace B] [BorelSpace B] [MeasurableSpace S] [BorelSpace S]
  [SecondCountableTopology S]

/-- The measure associated to a top exterior form is specified by the
absolute value of its coordinate coefficient in every chart. -/
def IsWedgeVolume (b : Module.Basis (Fin (2*n)) ℝ B)
    (τ : S → ExteriorAlgebra ℝ (Module.Dual ℝ B)) (μ : Measure S) : Prop :=
  ∀ (p : S) (A : Set S), MeasurableSet A → A ⊆ (chartAt B p).source →
    μ A = ∫⁻ z in (chartAt B p) '' A,
      ENNReal.ofReal |wedgeEval (chartVectors b p ((chartAt B p).symm z))
        (τ ((chartAt B p).symm z))| ∂b.addHaar

omit [SecondCountableTopology S] in
include hu in
theorem isWedgeVolume_iff (b : Module.Basis (Fin (2*n)) ℝ B) (μ : Measure S) :
    IsWedgeVolume b (omegaTop Ω fr) μ ↔ (baseMetric Ω hΩ).IsVolume b n μ := by
  have h (p : S) (A : Set S) (ha : MeasurableSet A) (hp : A ⊆ (chartAt B p).source) :=
    (baseMetric Ω hΩ).chartMeasure_image b n p ha hp
  unfold IsWedgeVolume MetricTensor.IsVolume
  refine forall_congr' fun p => forall_congr' fun A => forall_congr' fun ha =>
    forall_congr' fun hp => ?_
  rw [h p A ha hp]
  simp only [wedge_density hΩ hu, MetricTensor.weight]

include hΩ hu in
theorem unique_wedgeVolume (b : Module.Basis (Fin (2*n)) ℝ B) :
    ∃! μ : Measure S, IsWedgeVolume b (omegaTop Ω fr) μ := by
  simpa only [isWedgeVolume_iff hΩ hu] using (baseMetric Ω hΩ).existsUnique_volume b n

/-- A fixed real reference basis of size 2n. Its choice disappears from
the comparison with the basis-independent metric measure. -/
def realReference (B : Type*) [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
    [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B] :
    Module.Basis (Fin (2 * Module.finrank ℂ B)) ℝ B :=
  Module.finBasisOfFinrankEq ℝ B (by
    rw [← Module.finrank_mul_finrank ℝ ℂ B, Complex.finrank_real_complex])

/-- Volume defined by the exterior power alone. -/
def wedgeVolume (Ω : Subfibrations.TwoForm B S)
    (h : Subfibrations.Hermitian (baseComplex B S) Ω) : Measure S :=
  (unique_wedgeVolume h (unitaryFrame_spec Ω h) (realReference B)).choose

theorem wedgeVolume_spec :
    IsWedgeVolume (realReference B) (omegaTop Ω (unitaryFrame Ω hΩ)) (wedgeVolume Ω hΩ) :=
  (unique_wedgeVolume hΩ (unitaryFrame_spec Ω hΩ) (realReference B)).choose_spec.1

theorem wedgeVolume_eq_metric :
    wedgeVolume Ω hΩ = (baseMetric Ω hΩ).volume (Module.finBasis ℝ B) (Module.finrank ℂ B) := by
  let g := baseMetric Ω hΩ
  rw [g.volume_basis (Module.finBasis ℝ B) _ (realReference B)]
  exact (g.existsUnique_volume (realReference B) _).unique
    ((isWedgeVolume_iff hΩ (unitaryFrame_spec Ω hΩ) _ _).mp (wedgeVolume_spec hΩ))
    (g.volume_spec _ _)

/-- Integrate α ∧ Ω^(n-1) using the signed quotient of top forms against
the positive measure of Ω^n. The ratio is computed on a real chart basis. -/
def wedgeDegree (Ω : Subfibrations.TwoForm B S)
    (h : Subfibrations.Hermitian (baseComplex B S) Ω) (α : S → B → B → ℝ) : ℝ :=
  let f := unitaryFrame Ω h
  let r := Module.finrank ℂ B
  ∫ s, wedgeEval (chartVectors (realReference B) s s)
      (exterior (f s) (α s) * exterior (f s) (fun a b => Global.val Ω s ![a,b]) ^ (r - 1)) /
    wedgeEval (chartVectors (realReference B) s s) (omegaTop Ω f s) ∂wedgeVolume Ω h

theorem wedgeDegree_eq_degree (hn : 0 < Module.finrank ℂ B) (α : S → B → B → ℝ) :
    wedgeDegree Ω hΩ α = degree ((baseMetric Ω hΩ).volume (Module.finBasis ℝ B)
      (Module.finrank ℂ B)) (unitaryFrame Ω hΩ) α := by
  let f := unitaryFrame Ω hΩ
  have hu := unitaryFrame_spec Ω hΩ
  unfold wedgeDegree degree
  rw [wedgeVolume_eq_metric hΩ]
  refine integral_congr_ae (Eventually.of_forall fun s => ?_)
  have hp : wedgeEval (chartVectors (realReference B) s s) (omegaTop Ω f s) ≠ 0 := by
    rw [← abs_pos, wedge_density hΩ hu]
    exact (baseMetric Ω hΩ).density_pos _ _ _ _ (mem_chart_source B s)
  dsimp only
  rw [exterior_fundamental hu, wedge_contraction _ hn, map_smul, smul_eq_mul]
  apply (div_eq_iff hp).mpr
  rw [omegaTop, exterior_fundamental hu]

theorem wedgeDegree_in_unitary_frame (hn : 0 < Module.finrank ℂ B)
    (e : S → Module.Basis (Fin (Module.finrank ℂ B)) ℂ B) (he : Unitary Ω e)
    (A : S → LinearMap.BilinForm ℝ B) (ha : ∀ s, (A s).IsAlt) :
    wedgeDegree Ω hΩ (fun s a b => A s a b) =
      degree (wedgeVolume Ω hΩ) e (fun s a b => A s a b) := by
  rw [wedgeDegree_eq_degree hΩ hn, wedgeVolume_eq_metric hΩ]
  unfold degree
  refine integral_congr_ae (Eventually.of_forall fun s => ?_)
  dsimp only
  rw [unitary_contraction hΩ (unitaryFrame_spec Ω hΩ) he s (A s) (ha s)]

end Volume

end NonlinearBKNMorphism.Bochner
