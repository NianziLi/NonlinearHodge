import NonlinearBKNMorphism.Geometry.Vertical.Coordinates
import NonlinearBKNMorphism.Geometry.AssociatedBundles.CurvatureActionCharts

/-!
# The canonical operator in smooth product coordinates

The local algebra here is the algebra of all smooth complex-valued
functions on the model space. This constructs the derivations used in
the bracket proof and identifies them with the first paper's Wirtinger
operators. The base and fiber dimensions are arbitrary finite cardinals.
-/

noncomputable section
namespace NonlinearBKNMorphism.Vertical.Smooth

open scoped ContDiff
open Complex NzLean.DifferentialGeometry.Lemma232 NzLean.ComplexGeometry.AssociatedBundle

variable (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]

def algebra : Subalgebra ℂ (E → ℂ) where
  carrier := {f | ContDiff ℝ ∞ f}
  algebraMap_mem' c := by
    change ContDiff ℝ ∞ (fun _ : E => c)
    exact contDiff_const
  add_mem' := by
    intro f g hf hg
    change ContDiff ℝ ∞ f at hf
    change ContDiff ℝ ∞ g at hg
    exact hf.add hg
  mul_mem' := by
    intro f g hf hg
    change ContDiff ℝ ∞ f at hf
    change ContDiff ℝ ∞ g at hg
    exact hf.mul hg
  zero_mem' := by
    change ContDiff ℝ ∞ (fun _ : E => (0 : ℂ))
    exact contDiff_const
  one_mem' := by
    change ContDiff ℝ ∞ (fun _ : E => (1 : ℂ))
    exact contDiff_const

variable {E}

theorem differentiable (f : algebra E) (x : E) : DifferentiableAt ℝ f.val x :=
  (ContDiff.differentiable (show ContDiff ℝ ∞ f.val from f.property) (by simp)) x

/-- A real direction acting on complex-valued functions is a
complex-linear derivation of their algebra. -/
def direction (v : E) : Fields (algebra E) where
  toFun f := ⟨fun x => fderiv ℝ f.val x v, by
    change ContDiff ℝ ∞ (fun x => fderiv ℝ f.val x v)
    have h : ContDiff ℝ ∞ f.val := f.property
    exact (h.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const⟩
  map_add' f g := by
    apply Subtype.ext
    funext x
    change fderiv ℝ (f.val + g.val) x v = fderiv ℝ f.val x v + fderiv ℝ g.val x v
    rw [fderiv_add (differentiable f x) (differentiable g x)]
    rfl
  map_smul' a f := by
    apply Subtype.ext
    funext x
    change fderiv ℝ (a • f.val) x v = a • fderiv ℝ f.val x v
    rw [((differentiable f x).hasFDerivAt.const_smul a).fderiv]
    rfl
  map_one_eq_zero' := by
    apply Subtype.ext
    funext x
    change fderiv ℝ (fun _ : E => (1 : ℂ)) x v = 0
    simp
  leibniz' f g := by
    apply Subtype.ext
    funext x
    change fderiv ℝ (f.val * g.val) x v =
      f.val x * fderiv ℝ g.val x v + g.val x * fderiv ℝ f.val x v
    rw [fderiv_mul (differentiable f x) (differentiable g x)]
    rfl

variable [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]

def partial10 (v : E) : Fields (algebra E) :=
  (2 : ℂ)⁻¹ • (direction v - I • direction (I • v))

def partial01 (v : E) : Fields (algebra E) :=
  (2 : ℂ)⁻¹ • (direction v + I • direction (I • v))

omit [IsScalarTower ℝ ℂ E] in
theorem partial10_apply (v : E) (f : algebra E) (x : E) :
    (partial10 v f).val x = delta true f.val x v := rfl

omit [IsScalarTower ℝ ℂ E] in
theorem partial01_apply (v : E) (f : algebra E) (x : E) :
    (partial01 v f).val x = delta false f.val x v := rfl

def linear (T : E →L[ℂ] ℂ) : algebra E :=
  ⟨T, by
    change ContDiff ℝ ∞ (T.restrictScalars ℝ)
    exact (T.restrictScalars ℝ).contDiff⟩

def antiLinear (T : E →L[ℂ] ℂ) : algebra E :=
  ⟨fun x => starRingEnd ℂ (T x),
    by
      let S := Complex.conjCLE.toContinuousLinearMap.comp (T.restrictScalars ℝ)
      change ContDiff ℝ ∞ S
      exact S.contDiff⟩

theorem part10_linear (v : E) (T : E →L[ℂ] ℂ) (x : E) :
    (partial10 v (linear T)).val x = T v := by
  rw [partial10_apply]
  change coeff10 (fderiv ℝ (T.restrictScalars ℝ) x v)
    (fderiv ℝ (T.restrictScalars ℝ) x (I • v)) = T v
  rw [(T.restrictScalars ℝ).hasFDerivAt.fderiv]
  change coeff10 (T v) (T (I • v)) = T v
  rw [map_smul, coeff10, smul_smul, Complex.I_mul_I, neg_one_smul, sub_neg_eq_add,
    ← two_smul ℂ, inv_smul_smul₀ (show (2 : ℂ) ≠ 0 by norm_num)]

theorem part10_antiLinear (v : E) (T : E →L[ℂ] ℂ) (x : E) :
    (partial10 v (antiLinear T)).val x = 0 := by
  rw [partial10_apply]
  let S := Complex.conjCLE.toContinuousLinearMap.comp (T.restrictScalars ℝ)
  change coeff10 (fderiv ℝ S x v) (fderiv ℝ S x (I • v)) = 0
  rw [S.hasFDerivAt.fderiv]
  change coeff10 (starRingEnd ℂ (T v)) (starRingEnd ℂ (T (I • v))) = 0
  rw [map_smul, smul_eq_mul, map_mul, Complex.conj_I, coeff10, smul_eq_mul, smul_eq_mul,
    ← mul_assoc, mul_neg, I_mul_I, neg_neg, one_mul, sub_self, mul_zero]

theorem part01_linear (v : E) (T : E →L[ℂ] ℂ) (x : E) :
    (partial01 v (linear T)).val x = 0 := by
  rw [partial01_apply]
  change coeff01 (fderiv ℝ (T.restrictScalars ℝ) x v)
    (fderiv ℝ (T.restrictScalars ℝ) x (I • v)) = 0
  rw [(T.restrictScalars ℝ).hasFDerivAt.fderiv]
  change coeff01 (T v) (T (I • v)) = 0
  rw [map_smul, coeff01, smul_smul, Complex.I_mul_I, neg_one_smul, add_neg_cancel, smul_zero]

theorem part01_antiLinear (v : E) (T : E →L[ℂ] ℂ) (x : E) :
    (partial01 v (antiLinear T)).val x = starRingEnd ℂ (T v) := by
  rw [partial01_apply]
  let S := Complex.conjCLE.toContinuousLinearMap.comp (T.restrictScalars ℝ)
  change coeff01 (fderiv ℝ S x v) (fderiv ℝ S x (I • v)) = _
  rw [S.hasFDerivAt.fderiv]
  change coeff01 (starRingEnd ℂ (T v)) (starRingEnd ℂ (T (I • v))) = _
  rw [map_smul, smul_eq_mul, map_mul, Complex.conj_I, coeff01, smul_eq_mul, smul_eq_mul,
    ← mul_assoc, mul_neg, I_mul_I, neg_neg, one_mul, ← two_mul,
    inv_mul_cancel_left₀ (show (2 : ℂ) ≠ 0 by norm_num)]

abbrev Model (n m : ℕ) := (Fin n → ℂ) × (Fin m → ℂ)

variable {n m : ℕ}

def baseCoord (j : Fin n) : Model n m →L[ℂ] ℂ :=
  (ContinuousLinearMap.proj j).comp (ContinuousLinearMap.fst ℂ _ _)

def fiberCoord (i : Fin m) : Model n m →L[ℂ] ℂ :=
  (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℂ _ _)

def fiberAxis (i : Fin m) : Model n m := (0, Pi.single i 1)

/-- A non-formal realization of the adapted coordinate calculus. -/
def model (n m : ℕ) : Coordinates (algebra (Model n m)) (Fin m) (Fin n) where
  s j := linear (baseCoord j)
  sb j := antiLinear (baseCoord j)
  z i := linear (fiberCoord i)
  dz i := partial10 (fiberAxis i)
  ds i j := by
    apply Subtype.ext
    funext p
    rw [part10_linear]
    rfl
  dsb i j := by
    apply Subtype.ext
    funext p
    rw [part10_antiLinear]
    rfl
  dual i k := by
    apply Subtype.ext
    funext p
    rw [part10_linear]
    change (Pi.single i 1 : Fin m → ℂ) k = _
    by_cases h : i = k
    · subst k
      rw [ite_eq_left rfl, Pi.single_eq_same]
      rfl
    · rw [ite_eq_right h, Pi.single_eq_of_ne (Ne.symm h)]
      rfl

def baseAxis (j : Fin n) : Model n m := (Pi.single j 1, 0)

variable (Γ : Fin n → Fin m → algebra (Model n m))

theorem baseBar_derivative (j k : Fin n) :
    partial01 (baseAxis j) ((model n m).sb k) = (if j = k then 1 else 0) := by
  apply Subtype.ext
  funext x
  change (partial01 (baseAxis j) (antiLinear (baseCoord k))).val x = _
  rw [part01_antiLinear]
  change starRingEnd ℂ ((Pi.single j 1 : Fin n → ℂ) k) = _
  by_cases h : j = k
  · subst k
    rw [ite_eq_left rfl, Pi.single_eq_same, map_one]
    rfl
  · rw [ite_eq_right h, Pi.single_eq_of_ne (Ne.symm h), map_zero]
    rfl

theorem anti_kills_linear (v : E) (T : E →L[ℂ] ℂ) :
    partial01 v (linear T) = 0 := by
  apply Subtype.ext
  funext x
  exact part01_linear v T x

def horizontalBar (j : Fin n) : ((model n m).chart Γ).anti := by
  refine ⟨partial01 (baseAxis j) + (model n m).field (Γ j), ?_⟩
  apply ((model n m).anti_iff Γ _).mpr
  constructor
  · intro k
    rw [add_apply, Coordinates.field_base, add_zero]
    exact anti_kills_linear _ _
  · rw [map_add, Coordinates.coeff_field]
    funext i
    change (partial01 (baseAxis j) ((model n m).z i) -
      ∑ k, Γ k i * partial01 (baseAxis j) ((model n m).sb k)) + Γ j i = 0
    have hz : partial01 (baseAxis j) ((model n m).z i) = 0 := anti_kills_linear _ _
    simp [hz, baseBar_derivative]

def verticalBar (i : Fin m) : ((model n m).chart Γ).anti := by
  refine ⟨partial01 (fiberAxis i), ?_⟩
  apply ((model n m).anti_iff Γ _).mpr
  constructor
  · exact fun _ => anti_kills_linear _ _
  · funext l
    change partial01 (fiberAxis i) ((model n m).z l) -
      ∑ k, Γ k l * partial01 (fiberAxis i) ((model n m).sb k) = 0
    have hz : partial01 (fiberAxis i) ((model n m).z l) = 0 := anti_kills_linear _ _
    have hb (k) : partial01 (fiberAxis i) ((model n m).sb k) = 0 := by
      apply Subtype.ext
      funext x
      change (partial01 (fiberAxis i) (antiLinear (baseCoord k))).val x = _
      rw [part01_antiLinear]
      exact map_zero (starRingEnd ℂ)
    simp [hz,hb]

/-- Horizontal expression in equation (induced dbar) for arbitrary
smooth coefficients in an adapted product chart. -/
theorem dbar_horizontal (j : Fin n) (w : Fin m → algebra (Model n m)) (i : Fin m) :
    (((model n m).chart Γ).dbar (horizontalBar Γ j)
      ((model n m).sectionField Γ w)).val ((model n m).z i) =
    partial01 (baseAxis j) (w i) +
      (∑ k, Γ j k * partial10 (fiberAxis k) (w i)) -
      ∑ k, w k * partial10 (fiberAxis k) (Γ j i) := by
  rw [Coordinates.induced_dbar]
  have h : (horizontalBar Γ j).val = partial01 (baseAxis j) + (model n m).field (Γ j) :=
    rfl
  simp only [h, add_apply, Coordinates.field_baseBar, baseBar_derivative, add_zero]
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    Coordinates.field_apply]
  rfl

theorem dbar_vertical (k : Fin m) (w : Fin m → algebra (Model n m)) (i : Fin m) :
    (((model n m).chart Γ).dbar (verticalBar Γ k)
      ((model n m).sectionField Γ w)).val ((model n m).z i) =
    partial01 (fiberAxis k) (w i) := by
  rw [Coordinates.induced_dbar]
  have hb (j) : (verticalBar Γ k).val ((model n m).sb j) = 0 := by
    apply Subtype.ext
    funext x
    change (partial01 (fiberAxis k) (antiLinear (baseCoord j))).val x = _
    rw [part01_antiLinear]
    exact map_zero (starRingEnd ℂ)
  simp only [hb, mul_zero, Finset.sum_const_zero, sub_zero]
  rfl

end NonlinearBKNMorphism.Vertical.Smooth
