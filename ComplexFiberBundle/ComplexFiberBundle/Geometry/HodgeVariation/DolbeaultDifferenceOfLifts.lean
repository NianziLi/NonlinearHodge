import ComplexFiberBundle.Geometry.DolbeaultOperators.DolbeaultOperator
import ComplexFiberBundle.Geometry.HodgeVariation.Dolbeault.SemisimpleNativeDbar
import Mathlib.Tactic.NormNum

/-
Li–Sheng, arXiv:2602.13838v3, Lemma 6.22, equation
`eq:diff_dbar_joint_moduli`, in Joint moduli spaces of stable Higgs bundles.

We perform the adapted-coordinate calculation in the split complexified
 tangent spaces. Multiplication by Complex.I on the original tangent
spaces represents J and J_S. The quotient by the conjugate vertical tangent
is the project's QuotientModel.

This comparison is an input to Theorem 6.32 (= 1.16). The construction
of the moduli spaces for arbitrary curve families and the nonabelian Hodge
comparison remain separate geometric inputs to that theorem.
-/

noncomputable section

open NonlinearHodge
open NonlinearHodge.PaperGeometry
open NonlinearHodge.PaperGeometry.ComplexConnections
open ChartedSpace
open scoped Manifold ContDiff

set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2700000

namespace NzLean.VariationNonabelianHodgeStructure.LiftComparison

private theorem castHalf : (↑((2 : ℝ)⁻¹) : ℂ) = (2 : ℂ)⁻¹ := by
  norm_num

section Split

variable {E B : Type*}

/-- The real tangent inside its split complexification. -/
def realVector (v : E) : SplitComplexification E := (v, toConj v)

private def conjugateVector (z : SplitComplexification E) :
    SplitComplexification E := (ofConj z.2, toConj z.1)

private theorem conjugateVector_real (x : E) :
    conjugateVector (realVector x) = realVector x := rfl

variable [AddCommGroup E]

private theorem realVector_add (x y : E) :
    realVector (x + y) = realVector x + realVector y := rfl

private theorem realVector_neg (x : E) :
    realVector (-x) = -realVector x := rfl

private theorem conjugateVector_add (x y : SplitComplexification E) :
    conjugateVector (x + y) = conjugateVector x + conjugateVector y := rfl

private theorem conjugateVector_sub (x y : SplitComplexification E) :
    conjugateVector (x - y) = conjugateVector x - conjugateVector y := rfl

variable [Module ℂ E]

private theorem conjugateVector_smul (c : ℂ) (z : SplitComplexification E) :
    conjugateVector (c • z) = starRingEnd ℂ c • conjugateVector z := by
  apply Prod.ext
  · exact ofConj_smul c z.2
  · exact toConj_smul c z.1

private theorem conjugate_half (x y : E) :
    conjugateVector ((2 : ℂ)⁻¹ • (realVector x - Complex.I • realVector y)) =
      (2 : ℂ)⁻¹ • (realVector x + Complex.I • realVector y) := by
  have h : starRingEnd ℂ ((2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
    rw [← castHalf, Complex.conj_ofReal]
  rw [conjugateVector_smul, h, conjugateVector_sub, conjugateVector_smul,
    conjugateVector_real, conjugateVector_real, Complex.conj_I, neg_smul,
    sub_neg_eq_add]

private theorem half_double (x : E) : (2 : ℂ)⁻¹ • (x + x) = x := by
  rw [← two_smul ℂ x, smul_smul,
    inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_smul]

private theorem recombine (x y : E) :
    (2 : ℂ)⁻¹ • (x - y) + (2 : ℂ)⁻¹ • (x + y) = x := by
  rw [← smul_add, add_comm x y, ← add_assoc, sub_add_cancel, half_double]

/-- The paper's vector v^(1,0) in the split tangent. -/
theorem vector10 (v : E) :
    (2 : ℂ)⁻¹ • (realVector v - Complex.I • realVector (Complex.I • v)) =
      (v, (0 : Conj E)) := by
  apply Prod.ext
  · change (2 : ℂ)⁻¹ • (v - Complex.I • (Complex.I • v)) = v
    rw [smul_smul, Complex.I_mul_I, neg_one_smul, sub_neg_eq_add, half_double]
  · change (2 : ℂ)⁻¹ •
        (toConj v - Complex.I • toConj (Complex.I • v)) = (0 : Conj E)
    rw [toConj_smul, Complex.conj_I, smul_smul, mul_neg, Complex.I_mul_I,
      neg_neg, one_smul, sub_self, smul_zero]

/-- The paper's vector v^(0,1) is represented by toConj v. -/
theorem vector01 (v : E) :
    (2 : ℂ)⁻¹ • (realVector v + Complex.I • realVector (Complex.I • v)) =
      ((0 : E), toConj v) := by
  exact (conjugate_half v (Complex.I • v)).symm.trans
    (congrArg conjugateVector (vector10 v))

variable [AddCommGroup B] [Module ℂ B]

private theorem project_real (p : E →ₗ[ℂ] B) (v : E) :
    ComplexConnections.projection p (realVector v) = realVector (p v) := rfl

private theorem project_conjugate (p : E →ₗ[ℂ] B) (z : SplitComplexification E) :
    ComplexConnections.projection p (conjugateVector z) =
      conjugateVector (ComplexConnections.projection p z) := rfl

/-- The quotient representative of the (1,0)-part of a real vector. -/
theorem quotient_vector10 (p : E →ₗ[ℂ] B) (v : E) :
    quotientProjection p
      ((2 : ℂ)⁻¹ • (realVector v - Complex.I • realVector (Complex.I • v))) =
      (v, (0 : Conj B)) := by
  rw [vector10]
  change (v, conjMap p 0) = (v, (0 : Conj B))
  rw [map_zero]

/-- Restrict a complex connection to the holomorphic base directions and
retain the first component in the quotient by the conjugate vertical space. -/
def almostPart {p : E →ₗ[ℂ] B}
    (C : RightInverse (ComplexConnections.projection p)) : RightInverse p :=
  ⟨(LinearMap.fst ℂ E (Conj E)).comp
      (C.val.comp (LinearMap.inl ℂ B (Conj B))),
    fun v => congrArg Prod.fst (C.property (v, 0))⟩

theorem almostPart_quotient {p : E →ₗ[ℂ] B}
    (C : RightInverse (ComplexConnections.projection p)) (v : B) :
    quotientProjection p (C.val (v, 0)) = ((almostPart C).val v, 0) := by
  apply Prod.ext
  · rfl
  · have hs := congrArg (fun z : SplitComplexification B => z.2)
      (C.property (v, 0))
    exact hs

/-- Restriction to conjugate base directions followed by the Dolbeault
quotient projection. -/
def dbarPart {p : E →ₗ[ℂ] B}
    (C : RightInverse (ComplexConnections.projection p)) : DolbeaultOperator p :=
  ⟨(quotientProjection p).comp (C.val.comp (LinearMap.inr ℂ B (Conj B))),
    ⟨fun w => congrArg Prod.fst (C.property (0, w)),
     fun w => congrArg Prod.snd (C.property (0, w))⟩⟩

end Split

section Connections

variable {E B : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]

/-- Both total-space components of the complexified lift on a (1,0)
base vector. Its first component is the intrinsic half-difference. -/
private def liftValue (L : B →ₗ[ℝ] E) (v : B) : SplitComplexification E :=
  (2 : ℂ)⁻¹ • (realVector (L v) - Complex.I • realVector (L (Complex.I • v)))

private theorem liftValue_add (L : B →ₗ[ℝ] E) (v w : B) :
    liftValue L (v + w) = liftValue L v + liftValue L w := by
  unfold liftValue
  rw [smul_add, map_add, map_add, realVector_add, realVector_add, smul_add,
    add_sub_add_comm, smul_add]

private theorem liftValue_I (L : B →ₗ[ℝ] E) (v : B) :
    liftValue L (Complex.I • v) = Complex.I • liftValue L v := by
  unfold liftValue
  rw [smul_smul Complex.I Complex.I, Complex.I_mul_I, neg_one_smul,
    map_neg, realVector_neg, smul_neg, sub_neg_eq_add,
    smul_comm Complex.I ((2 : ℂ)⁻¹), smul_sub,
    smul_smul Complex.I Complex.I, Complex.I_mul_I, neg_one_smul,
    sub_neg_eq_add, add_comm]

variable [IsScalarTower ℝ ℂ E] [IsScalarTower ℝ ℂ B]

/-- The real horizontal splitting used in PaperGeometry.SemisimpleNativeDbar,
for an arbitrary complex tangent projection. -/
abbrev RealLift (p : E →ₗ[ℂ] B) :=
  Splittings.Splitting (LinearMap.restrictScalars ℝ p)

private theorem cast_action (r : ℝ) (x : E) : (r : ℂ) • x = r • x := by
  exact IsScalarTower.algebraMap_smul ℂ r x

private theorem half_action (x : E) :
    (2 : ℝ)⁻¹ • x = (2 : ℂ)⁻¹ • x := by
  rw [← cast_action ((2 : ℝ)⁻¹) x, castHalf]

private theorem realVector_real_smul (r : ℝ) (x : E) :
    realVector (r • x) = (r : ℂ) • realVector x := by
  rw [← cast_action r x]
  apply Prod.ext
  · rfl
  · change toConj ((r : ℂ) • x) = (r : ℂ) • toConj x
    rw [toConj_smul, Complex.conj_ofReal]

private theorem liftValue_real (L : B →ₗ[ℝ] E) (r : ℝ) (v : B) :
    liftValue L ((r : ℂ) • v) = (r : ℂ) • liftValue L v := by
  unfold liftValue
  rw [smul_comm Complex.I (r : ℂ), cast_action r v,
    cast_action r (Complex.I • v), map_smul, map_smul,
    realVector_real_smul, realVector_real_smul, smul_comm Complex.I (r : ℂ),
    ← smul_sub, smul_comm ((2 : ℂ)⁻¹) (r : ℂ)]

private def lift10 (L : B →ₗ[ℝ] E) : B →ₗ[ℂ] SplitComplexification E where
  toFun := liftValue L
  map_add' := liftValue_add L
  map_smul' := by
    intro c v
    change liftValue L (c • v) = c • liftValue L v
    rw [← Complex.re_add_im c]
    simp only [add_smul, mul_smul, liftValue_add, liftValue_real, liftValue_I]

private def lift01 (L : B →ₗ[ℝ] E) : Conj B →ₗ[ℂ] SplitComplexification E where
  toFun w := conjugateVector (lift10 L (ofConj w))
  map_add' := by
    intro u w
    change conjugateVector (lift10 L (ofConj u + ofConj w)) =
      conjugateVector (lift10 L (ofConj u)) + conjugateVector (lift10 L (ofConj w))
    rw [map_add, conjugateVector_add]
  map_smul' := by
    intro c w
    change conjugateVector (lift10 L (ofConj (c • w))) =
      c • conjugateVector (lift10 L (ofConj w))
    rw [ofConj_smul, map_smul, conjugateVector_smul]
    simp only [starRingEnd_apply, star_star]

variable {p : E →ₗ[ℂ] B}

private theorem project_lift10 (A : RealLift p) (v : B) :
    ComplexConnections.projection p (lift10 A.val v) = (v, 0) := by
  have h : ∀ u : B, p (A.val u) = u := A.property
  change ComplexConnections.projection p
    ((2 : ℂ)⁻¹ • (realVector (A.val v) -
      Complex.I • realVector (A.val (Complex.I • v)))) = _
  rw [map_smul, map_sub, map_smul, project_real, project_real, h, h]
  exact vector10 v

private theorem project_lift01 (A : RealLift p) (w : Conj B) :
    ComplexConnections.projection p (lift01 A.val w) = (0, w) := by
  exact (project_conjugate p (lift10 A.val (ofConj w))).trans
    (congrArg conjugateVector (project_lift10 A (ofConj w)))

/-- Complexification of a real horizontal splitting on the two tangent
summands. The right-inverse law is proved on both summands. -/
def complexify (A : RealLift p) :
    RightInverse (ComplexConnections.projection p) :=
  ⟨(lift10 A.val).coprod (lift01 A.val), by
    intro z
    change ComplexConnections.projection p
      (lift10 A.val z.1 + lift01 A.val z.2) = z
    rw [map_add, project_lift10 A, project_lift01 A]
    exact Prod.ext (add_zero z.1) (zero_add z.2)⟩

/-- The complex-linear splitting extends the given real connection. -/
theorem complexify_real (A : RealLift p) (v : B) :
    (complexify A).val (realVector v) = realVector (A.val v) := by
  change lift10 A.val v + conjugateVector
    ((2 : ℂ)⁻¹ • (realVector (A.val v) -
      Complex.I • realVector (A.val (Complex.I • v)))) = _
  rw [conjugate_half]
  exact recombine (realVector (A.val v))
    (Complex.I • realVector (A.val (Complex.I • v)))

private theorem complexify_10 (A : RealLift p) (v : B) :
    (complexify A).val (v, 0) =
      (2 : ℂ)⁻¹ • (realVector (A.val v) -
        Complex.I • realVector (A.val (Complex.I • v))) := by
  rw [← vector10 v, map_smul, map_sub, map_smul, complexify_real, complexify_real]

private theorem complexify_01 (A : RealLift p) (v : B) :
    (complexify A).val (0, toConj v) =
      (2 : ℂ)⁻¹ • (realVector (A.val v) +
        Complex.I • realVector (A.val (Complex.I • v))) := by
  rw [← vector01 v, map_smul, map_add, map_smul, complexify_real, complexify_real]

private theorem almost_formula (A : RealLift p) (v : B) :
    (almostPart (complexify A)).val v =
      (2 : ℝ)⁻¹ • (A.val v - Complex.I • A.val (Complex.I • v)) := by
  change ((complexify A).val (v, 0)).1 = _
  rw [complexify_10]
  exact (half_action (A.val v - Complex.I • A.val (Complex.I • v))).symm

private theorem dbar_formula (A : RealLift p) (v : B) :
    (dbarPart (complexify A)).val (toConj v) =
      ((2 : ℝ)⁻¹ • (A.val v + Complex.I • A.val (Complex.I • v)), toConj v) := by
  apply Prod.ext
  · change ((complexify A).val (0, toConj v)).1 =
      (2 : ℝ)⁻¹ • (A.val v + Complex.I • A.val (Complex.I • v))
    rw [complexify_01]
    exact (half_action (A.val v + Complex.I • A.val (Complex.I • v))).symm
  · exact (dbarPart (complexify A)).property.2 (toConj v)

/-- The three conclusions of Lemma 6.22 at one point. The half-difference
hypothesis identifies the first lift with a complex-linear map. Conjugating
its lift gives the canonical Dolbeault operator. The complementary half-sum
is precisely the difference in the quotient. -/
private theorem compareLifts (A₁ A₂ : RealLift p)
    (h : ∀ v : B, A₁.val v =
      (2 : ℝ)⁻¹ • (A₂.val v - Complex.I • A₂.val (Complex.I • v))) :
    dbarPart (complexify A₁) = canonicalDolbeault p ∧
    almostPart (complexify A₁) = almostPart (complexify A₂) ∧
    ∀ v : B,
      ((dbarPart (complexify A₂)).val - (canonicalDolbeault p).val) (toConj v) =
        ((2 : ℝ)⁻¹ • (A₂.val v + Complex.I • A₂.val (Complex.I • v)),
          (0 : Conj B)) := by
  have ha (v : B) : A₁.val v = (almostPart (complexify A₂)).val v :=
    (h v).trans (almost_formula A₂ v).symm
  have hi (v : B) : A₁.val (Complex.I • v) = Complex.I • A₁.val v := by
    rw [ha (Complex.I • v), ha v, map_smul]
  refine ⟨?_, ?_, ?_⟩
  · apply Subtype.ext
    apply LinearMap.ext
    intro w
    change quotientProjection p ((complexify A₁).val (0, toConj (ofConj w))) =
      (canonicalDolbeault p).val w
    rw [complexify_01, hi, vector01]
    exact canonicalDolbeault_eq_of_lift p w (toConj (A₁.val (ofConj w)))
      (A₁.property (ofConj w))
  · apply Subtype.ext
    apply LinearMap.ext
    intro v
    change ((complexify A₁).val (v, 0)).1 = (almostPart (complexify A₂)).val v
    rw [complexify_10, hi, vector10]
    exact ha v
  · intro v
    change (dbarPart (complexify A₂)).val (toConj v) -
      (canonicalDolbeault p).val (toConj v) = _
    rw [dbar_formula, canonicalDolbeault_apply]
    exact Prod.ext (sub_zero _) (sub_self _)

variable {X S : Type*}
  [TopologicalSpace X] [ChartedSpace E X] [mX : IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace S] [ChartedSpace B S] [mS : IsManifold 𝓘(ℂ,B) ∞ S]

/-- The project's tangent projection, with the definitional identification
of each tangent space with its model type made explicit. This lets the
real splitting use the normed-space instances on the model spaces. -/
abbrev modelProjection (f : X → S) (x : X) : E →ₗ[ℂ] B :=
  TangentSequence.projection (E := E) (B := B) f x

/-- A smooth real connection on f. The projection is its complex tangent
map restricted to real scalars. In local charts u and w the horizontal
map has expression Du(x) L(x) D(w⁻¹)(w(f(x))). Smoothness is joint in
the point and the velocity. -/
structure RealConnection (f : X → S) where
  lift : ∀ x : X, RealLift (E := E) (B := B)
    (modelProjection (E := E) (B := B) f x)
  smooth : ∀ (a : X) (b : S),
    let u := chartAt E a
    let w := chartAt B b
    ContDiffOn ℝ ∞ (fun t : E × B =>
      let x := u.symm t.1
      let v := modelProjection (E := B) (B := B)
        (fun z : B => w.symm z) (w (f x)) t.2
      modelProjection (E := E) (B := E)
        (fun y : X => u y) x ((lift x).val v))
      {t : E × B | t.1 ∈ u.target ∧ f (u.symm t.1) ∈ w.source}

/-- The field of Dolbeault operators induced by the complexification. -/
def RealConnection.dbar {f : X → S}
    (A : RealConnection (E := E) (B := B) f) (x : X) :
    DolbeaultOperator (modelProjection (E := E) (B := B) f x) :=
  dbarPart (complexify (A.lift x))

private def asHorizontalLift (f : X → S) (x : X)
    (L : RightInverse (modelProjection (E := E) (B := B) f x)) :
    TangentSequence.HorizontalLift (E := E) (B := B) f x :=
  ⟨L.val, L.property⟩

/-- The induced almost connection, in the project's horizontal-lift type. -/
def RealConnection.almost {f : X → S}
    (A : RealConnection (E := E) (B := B) f) (x : X) :
    TangentSequence.HorizontalLift (E := E) (B := B) f x :=
  asHorizontalLift (E := E) (B := B) f x (almostPart (complexify (A.lift x)))

/- The real right inverses supply submersivity at every point of the
holomorphic map. The two operator equalities are equalities of fields.
By vector01 the argument toConj v is v^(0,1). By quotient_vector10 the
pair (u,0) represents the (1,0)-part of the corresponding real vector.
-/
include mX mS in
theorem lemma622 (f : X → S)
    (_holomorphic : MDifferentiable 𝓘(ℂ,E) 𝓘(ℂ,B) f)
    (A₁ A₂ : RealConnection (E := E) (B := B) f)
    (h : ∀ (x : X) (v : B), (A₁.lift x).val v =
      (2 : ℝ)⁻¹ • ((A₂.lift x).val v -
        Complex.I • (A₂.lift x).val (Complex.I • v))) :
    A₁.dbar = (fun x : X => canonicalDolbeault
      (modelProjection (E := E) (B := B) f x)) ∧
    A₁.almost = A₂.almost ∧
    ∀ (x : X) (v : B),
      ((A₂.dbar x).val - (canonicalDolbeault
        (modelProjection (E := E) (B := B) f x)).val) (toConj v) =
      ((2 : ℝ)⁻¹ • ((A₂.lift x).val v +
        Complex.I • (A₂.lift x).val (Complex.I • v)), (0 : Conj B)) := by
  have point (x : X) := compareLifts (E := E) (B := B)
    (A₁.lift x) (A₂.lift x) (h x)
  refine ⟨?_, ?_, ?_⟩
  · funext x
    exact (point x).1
  · funext x
    unfold RealConnection.almost
    exact congrArg (asHorizontalLift (E := E) (B := B) f x) (point x).2.1
  · intro x v
    exact (point x).2.2 v

end Connections

end NzLean.VariationNonabelianHodgeStructure.LiftComparison

end
