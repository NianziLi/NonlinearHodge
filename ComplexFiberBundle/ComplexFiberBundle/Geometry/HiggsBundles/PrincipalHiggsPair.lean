import ComplexFiberBundle.Geometry.HiggsBundles.PrincipalConnectionForms
import ComplexFiberBundle.Geometry.HiggsBundles.AdjointCovariantVariationType

/-!
Li–Sheng, Nonlinear Riemann–Hilbert correspondence, arXiv 2602.13838v3,
§5, Definition 5.3, source line 1845.

The two entries of an almost Higgs pair are the principal partial operator
and the smooth adjoint-valued (1,0)-form. The defining partial operator
is globally induced in the sense of the remark on principal ∂̄-operators.
Its realization is an existence property, so the pair carries no chosen
connection. The intrinsic mixed derivative agrees with the mixed covariant
derivative for every inducing connection. The pseudo-curvature is a smooth
alternating real two-form on P with values in the complex Lie algebra.

PrincipalAtlas and PrincipalConnection come from EqualityOfInducedConnections.
PrincipalDolbeault.connection_of_form derives the horizontal lift and its
smoothness from the usual smoothness, reproduction and equivariance laws.
PrincipalPartialFormDifference gives the horizontal equivariant description
of adjoint one-forms. AdjointCovariantVariationType supplies the covariant
derivative, the graded bracket and the mixed projection.

For dπ(v) = i dπ(u), the complexified connection on u+i v equals
i times the partial value A(v)-i A(u). This gives the graph convention
used in PrincipalDolbeault and its curvature_as_bracket theorem.

This is the principal input to the subsequent associated-bundle
pseudo-curvature correspondence. That correspondence and the global
moduli-space comparison in Theorem 1.16 remain separate arguments.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Filter
open NzLean.RelativelyKahlerFibrations.Lemma426
open NzLean.NonlinearHarmonicMetrics.CompatibleConnectionProjection (induced)
open NzLean.NonlinearHarmonicMetrics.PrincipalPartialFormDifference
open NzLean.NonlinearHarmonicMetrics.AdjointCovariantVariationType

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000

namespace ComplexFiberBundle.Geometry.HiggsBundles

open PrincipalForms

variable {B L T S H P : Type}
  [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup L] [NormedSpace ℝ L]
  [NormedAddCommGroup T] [NormedSpace ℝ T]
  [TopologicalSpace S] [ChartedSpace B S]
  [Group H] [TopologicalSpace H] [ChartedSpace L H]
  [TopologicalSpace P] [ChartedSpace T P]
  [NormedSpace ℂ L] [IsScalarTower ℝ ℂ L]
  [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B]
  [IsManifold 𝓘(ℂ,B) ∞ S] [LieGroup 𝓘(ℂ,L) ∞ H]
  [IsManifold 𝓘(ℝ,T) ∞ P]

/-- Smooth adjoint-valued (1,1)-forms represented on the principal
bundle. Dependence only on the projected inputs expresses horizontality.
Simultaneous multiplication of both base inputs by i characterizes the
mixed bidegree of an alternating real bilinear form. -/
def IsAdjointOneOne (π : PrincipalAtlas ℝ B L T S H P)
    (β : P → T → T → L) : Prop :=
  IsTwoForm β ∧
  (∀ p u v u' v', baseD π p u = baseD π p u' → baseD π p v = baseD π p v' →
    β p u v = β p u' v') ∧
  (∀ g p u v, β (π.act (p,g)) (translate π g p u) (translate π g p v) =
    inverseAd g (β p u v)) ∧
  (∀ p u v u' v', baseD π p u' = Complex.I • baseD π p u →
    baseD π p v' = Complex.I • baseD π p v → β p u' v' = β p u v)

/-- An almost principal Higgs pair in Definition 5.3. The first entry
is a globally induced principal ∂̄-operator. Neither integrability of
the partial operator nor the Higgs equations are imposed. -/
structure AlmostPrincipalHiggsPair (π : PrincipalAtlas ℝ B L T S H P) where
  dbar : PrincipalDolbeault π
  theta : {θ : P → T →L[ℝ] L // IsAdjointOneZero π θ}

variable {π : PrincipalAtlas ℝ B L T S H P}

/-- The horizontal representation of a mixed adjoint form gives unique
continuous bilinear coefficients on the base tangent spaces in principal
frames. Their transformation law is inverse conjugation. -/
theorem IsAdjointOneOne.factorization {β : P → T → T → L}
    (h : IsAdjointOneOne π β) :
    ∃! c : P → B →L[ℝ] B →L[ℝ] L,
      (∀ p u v, β p u v = c p (baseD π p u) (baseD π p v)) ∧
      (∀ g p x y, c (π.act (p,g)) x y = inverseAd g (c p x y)) ∧
      (∀ p x, c p x x = 0) ∧
      (∀ p x y, c p (Complex.I • x) (Complex.I • y) = c p x y) := by
  let j : P → B →L[ℝ] T := fun p => Classical.choose (base_section π p)
  have hj (p : P) (x : B) : baseD π p (j p x) = x :=
    Classical.choose_spec (base_section π p) x
  let t : P → T →L[ℝ] T →L[ℝ] L := fun p => Classical.choose (h.1 p).1.bilinear
  have ht (p : P) (u v : T) : β p u v = t p u v :=
    Classical.choose_spec (h.1 p).1.bilinear u v
  let c : P → B →L[ℝ] B →L[ℝ] L := fun p =>
    (((t p).comp (j p)).flip.comp (j p)).flip
  have he (p : P) (x y : B) : c p x y = β p (j p x) (j p y) :=
    (ht p (j p x) (j p y)).symm
  have hf (p : P) (u v : T) : β p u v = c p (baseD π p u) (baseD π p v) := by
    rw [he]
    exact h.2.1 p u v _ _ (hj p _).symm (hj p _).symm
  refine ⟨c, ⟨hf, ?_, ?_, ?_⟩, ?_⟩
  · intro g p x y
    have left := hf (π.act (p,g)) (translate π g p (j p x)) (translate π g p (j p y))
    rw [base_translate, base_translate, hj, hj] at left
    rw [← left, h.2.2.1, he p x y]
  · intro p x
    exact (he p x x).trans ((h.1 p).2 _)
  · intro p x y
    rw [he p (Complex.I • x) (Complex.I • y), he p x y]
    exact h.2.2.2 p (j p x) (j p y) (j p (Complex.I • x)) (j p (Complex.I • y))
      (by rw [hj, hj]) (by rw [hj, hj])
  · intro c' hc'
    funext p
    apply ContinuousLinearMap.ext
    intro x
    apply ContinuousLinearMap.ext
    intro y
    have e := hc'.1 p (j p x) (j p y)
    rw [hj, hj] at e
    exact e.symm.trans (he p x y).symm

namespace PrincipalDolbeault

variable (D : PrincipalDolbeault π)

lemma theta_complex {θ : P → T →L[ℝ] L} (h : IsAdjointOneZero π θ)
    (p : P) (u : T) : θ p (D.J p u) = Complex.I • θ p u := by
  obtain ⟨c,hc,_⟩ := h.2.2.2
  have e (v : T) : θ p v = c p (baseD π p v) := hc.1 p v
  rw [e, e, D.base, hc.2.2]

/-- The real (1,1) projector applied to dθ. The bracket with an inducing
connection has pure type (2,0) for the compatible structure on P. -/
def mixed (θ : P → T →L[ℝ] L) (p : P) (u v : T) : L :=
  (2 : ℝ)⁻¹ • (exteriorOne θ p u v + exteriorOne θ p (D.J p u) (D.J p v))

private lemma exterior_regular {θ : P → T →L[ℝ] L} (h : IsAdjointOneZero π θ)
    (p : P) : TensorAt (exteriorOne θ) p :=
  exterior_tensor (Eventually.of_forall (adjoint_regular h))

lemma mixed_form {θ : P → T →L[ℝ] L} (h : IsAdjointOneZero π θ) :
    IsTwoForm (D.mixed θ) := by
  intro p
  have he := exterior_regular h p
  refine ⟨(he.add (he.twist (D.smooth p) (D.smooth p))).scale ((2 : ℝ)⁻¹), ?_⟩
  intro u
  simp only [mixed, exterior_diag, add_zero, smul_zero]

lemma mixed_vertical {θ : P → T →L[ℝ] L} (h : IsAdjointOneZero π θ)
    (p : P) (ξ : L) (v : T) : D.mixed θ p (orbit π p ξ) v = 0 := by
  unfold mixed
  rw [D.vertical, exterior_vertical h, exterior_vertical h, D.theta_complex h,
    bracket_i_left, bracket_i_right, smul_smul Complex.I, Complex.I_mul_I,
    neg_smul, one_smul, neg_neg, neg_add_cancel, smul_zero]

include D in
private lemma horizontal {β : P → T → T → L} {p : P}
    (hb : TensorAt β p) (ha : ∀ u, β p u u = 0)
    (hk : ∀ ξ v, β p (orbit π p ξ) v = 0)
    {u v u' v' : T} (hu : baseD π p u = baseD π p u')
    (hv : baseD π p v = baseD π p v') : β p u v = β p u' v' := by
  obtain ⟨b,he⟩ := hb.bilinear
  have eq (s t w : T) (h : baseD π p s = baseD π p t) : β p s w = β p t w := by
    obtain ⟨ξ,hξ⟩ := D.vertical_representation p (s - t)
      (by rw [map_sub, h, sub_self])
    have e := hk ξ w
    rw [hξ, he, map_sub, ContinuousLinearMap.sub_apply] at e
    rw [he, he]
    exact sub_eq_zero.mp e
  calc
    β p u v = β p u' v := eq u u' v hu
    _ = -β p v u' := hb.skew ha _ _
    _ = -β p v' u' := congrArg Neg.neg (eq v v' u' hv)
    _ = β p u' v' := (hb.skew ha _ _).symm

lemma mixed_horizontal {θ : P → T →L[ℝ] L} (h : IsAdjointOneZero π θ)
    (p : P) (u v u' v' : T) (hu : baseD π p u = baseD π p u')
    (hv : baseD π p v = baseD π p v') : D.mixed θ p u v = D.mixed θ p u' v' :=
  D.horizontal (D.mixed_form h p).1 (D.mixed_form h p).2 (D.mixed_vertical h p) hu hv

theorem mixed_adjoint {θ : P → T →L[ℝ] L} (h : IsAdjointOneZero π θ) :
    IsAdjointOneOne π (D.mixed θ) := by
  refine ⟨D.mixed_form h, D.mixed_horizontal h, ?_, ?_⟩
  · intro g p u v
    unfold mixed
    rw [D.invariant, D.invariant, exterior_equivariant h, exterior_equivariant h,
      map_smul, map_add]
  · intro p u v u' v' hu hv
    have e := D.mixed_horizontal h p u' v' (D.J p u) (D.J p v)
      (hu.trans (D.base p u).symm) (hv.trans (D.base p v).symm)
    rw [e]
    obtain ⟨b,hb⟩ := (exterior_regular h p).bilinear
    simp only [mixed, D.square, hb, map_neg, ContinuousLinearMap.neg_apply, neg_neg]
    rw [add_comm]

/-- The Dolbeault operator on adjoint-valued (1,0)-forms, with its
mixed adjoint-form codomain. -/
def dolbeault (θ : {a : P → T →L[ℝ] L // IsAdjointOneZero π a}) :
    {β : P → T → T → L // IsAdjointOneOne π β} :=
  ⟨D.mixed θ.val, D.mixed_adjoint θ.property⟩

private lemma covariant_apply (A : PrincipalConnection π) (θ : P → T →L[ℝ] L)
    (p : P) (u v : T) :
    covariant π A θ p u v = exteriorOne θ p u v +
      bracketWedge (H := H) A.form θ p u v := rfl

private lemma covariant_tensor (A : PrincipalConnection π)
    {θ : P → T →L[ℝ] L} (h : IsAdjointOneZero π θ) (p : P) :
    TensorAt (covariant π A θ) p :=
  (exterior_regular h p).add
    (wedge_tensor (H := H) (connection_regular A p) (adjoint_regular h p))

private lemma covariant_diag (A : PrincipalConnection π) (θ : P → T →L[ℝ] L)
    (p : P) (u : T) : covariant π A θ p u u = 0 := by
  rw [covariant_apply, exterior_diag]
  simp only [bracketWedge, sub_self, add_zero]

private lemma covariant_vertical (A : PrincipalConnection π)
    {θ : P → T →L[ℝ] L} (h : IsAdjointOneZero π θ) (p : P) (ξ : L) (v : T) :
    covariant π A θ p (orbit π p ξ) v = 0 := by
  have hr : A.form p (orbit π p ξ) = ξ := A.reproduces p ξ
  have hz : θ p (orbit π p ξ) = 0 := h.2.1 p ξ
  rw [covariant_apply, exterior_vertical h]
  unfold bracketWedge
  rw [hr, hz, map_zero, sub_zero, neg_add_cancel]

lemma covariant_mixed (A : PrincipalConnection π) (hA : induced A = D.J)
    {θ : P → T →L[ℝ] L} (h : IsAdjointOneZero π θ) (p : P)
    (s : {j : B →L[ℝ] T // ∀ w, baseD π p (j w) = w}) (u v : B) :
    mixedPart π (covariant π A θ) p s u v = D.mixed θ p (s.val u) (s.val v) := by
  have lift (w : B) : baseD π p (s.val (Complex.I • w)) =
      baseD π p (D.J p (s.val w)) := by
    rw [D.base, s.property, s.property]
  have he := D.horizontal (covariant_tensor A h p) (covariant_diag A θ p)
    (covariant_vertical A h p) (lift u) (lift v)
  have ha := D.connection_complex A hA p
  have ht := D.theta_complex h p
  have hw : bracketWedge (H := H) A.form θ p (D.J p (s.val u)) (D.J p (s.val v)) =
      -bracketWedge (H := H) A.form θ p (s.val u) (s.val v) := by
    rw [wedge_first (H := H) (J := D.J) (a := A.form) (θ := θ) (p := p) ha ht,
      wedge_second (H := H) (J := D.J) (a := A.form) (θ := θ) (p := p) ha ht,
      smul_smul Complex.I, Complex.I_mul_I, neg_smul, one_smul]
  unfold mixedPart mixed
  rw [he, covariant_apply, covariant_apply, hw]
  apply congrArg (fun z : L => (2 : ℝ)⁻¹ • z)
  abel

/-- For every connection inducing the partial operator, the intrinsic
mixed form is the (1,1) component of its adjoint covariant derivative.
Every linear splitting gives the same evaluation. -/
theorem dolbeault_of_inducing (A : PrincipalConnection π) (hA : induced A = D.J)
    (θ : {a : P → T →L[ℝ] L // IsAdjointOneZero π a}) (p : P)
    (s : {j : B →L[ℝ] T // ∀ w, baseD π p (j w) = w}) (u v : T) :
    (D.dolbeault θ).val p u v = mixedPart π (covariant π A θ.val) p s
      (baseD π p u) (baseD π p v) := by
  rw [D.covariant_mixed A hA θ.property]
  exact D.mixed_horizontal θ.property p u v _ _ (s.property _).symm (s.property _).symm

/-- The connection itself supplies the splitting in the preceding formula. -/
theorem dolbeault_horizontal (A : PrincipalConnection π) (hA : induced A = D.J)
    (θ : {a : P → T →L[ℝ] L // IsAdjointOneZero π a}) (p : P) (u v : T) :
    (D.dolbeault θ).val p u v = mixedPart π (covariant π A θ.val) p
      ⟨A.horizontal p, fun w => A.splits p w⟩ (baseD π p u) (baseD π p v) :=
  D.dolbeault_of_inducing A hA θ p ⟨A.horizontal p, fun w => A.splits p w⟩ u v

/-- The affine difference, pure bidegree of the variation, and vanishing
mixed bracket give the connection independence in Definition 5.3. -/
theorem change_of_connection (A A' : PrincipalConnection π)
    (hA : induced A = D.J) (hA' : induced A' = D.J)
    (θ : {a : P → T →L[ℝ] L // IsAdjointOneZero π a}) :
    (∃! a : P → T →L[ℝ] L, IsAdjointOneZero π a ∧ A'.form = A.form + a) ∧
    IsAdjointOneZero π (A'.form - A.form) ∧
    covariant π A' θ.val - covariant π A θ.val =
      bracketWedge (H := H) (A'.form - A.form) θ.val ∧
    IsAdjointTwoZero π (bracketWedge (H := H) (A'.form - A.form) θ.val) ∧
    mixedPart π (bracketWedge (H := H) (A'.form - A.form) θ.val) = 0 ∧
    mixedPart π (covariant π A' θ.val) = mixedPart π (covariant π A θ.val) := by
  have e := hA.trans hA'.symm
  have hc := characterization π A A'
  exact ⟨hc.2.mp (hc.1.mpr e), variation π A A' e θ.val θ.property⟩

end PrincipalDolbeault

namespace AlmostPrincipalHiggsPair

variable (X : AlmostPrincipalHiggsPair π)

/-- Definition 5.3. The three summands are the negative partial curvature,
the adjoint Dolbeault derivative and half the graded self-bracket. -/
def pseudoCurvature : {β : P → T → T → L // IsTwoForm β} :=
  ⟨-X.dbar.curvature + (X.dbar.dolbeault X.theta).val +
      (2 : ℝ)⁻¹ • bracketWedge (H := H) X.theta.val X.theta.val, by
    intro p
    have hf := X.dbar.curvature_form p
    have hd := (X.dbar.dolbeault X.theta).property.1 p
    have ht := adjoint_regular X.theta.property p
    have hw := wedge_tensor (H := H) ht ht
    refine ⟨(hf.1.neg.add hd.1).add (hw.scale ((2 : ℝ)⁻¹)), ?_⟩
    intro u
    simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, hf.2, hd.2,
      bracketWedge, sub_self, smul_zero, neg_zero, add_zero]⟩

/-- Evaluation with an arbitrary inducing connection. The last summand
is the Lie bracket of the left invariant fields, fixing the normalization. -/
theorem pseudoCurvature_of_inducing (A : PrincipalConnection π)
    (hA : induced A = X.dbar.J) (p : P)
    (s : {j : B →L[ℝ] T // ∀ w, baseD π p (j w) = w}) (u v : T) :
    X.pseudoCurvature.val p u v =
      project02 X.dbar.J
        (exteriorOne A.form + (2 : ℝ)⁻¹ • bracketWedge (H := H) A.form A.form) p u v +
      mixedPart π (covariant π A X.theta.val) p s (baseD π p u) (baseD π p v) +
      VectorField.lieBracket ℂ (leftField H (X.theta.val p u))
        (leftField H (X.theta.val p v)) (chartAt L (1 : H) 1) := by
  change -X.dbar.curvature p u v + (X.dbar.dolbeault X.theta).val p u v +
    (2 : ℝ)⁻¹ • bracketWedge (H := H) X.theta.val X.theta.val p u v = _
  rw [X.dbar.curvature_of_inducing A hA,
    X.dbar.dolbeault_of_inducing A hA X.theta p s, half_self_wedge]

/-- Every almost Higgs pair admits one global connection realizing the
formula simultaneously at every point and on all tangent vectors.
The preceding theorem allows every other inducing connection as well. -/
theorem pseudoCurvature_realized :
    ∃ A : PrincipalConnection π, induced A = X.dbar.J ∧
      ∀ (p : P) (u v : T), X.pseudoCurvature.val p u v =
        project02 X.dbar.J
          (exteriorOne A.form + (2 : ℝ)⁻¹ • bracketWedge (H := H) A.form A.form) p u v +
        mixedPart π (covariant π A X.theta.val) p
          ⟨A.horizontal p, fun w => A.splits p w⟩ (baseD π p u) (baseD π p v) +
        VectorField.lieBracket ℂ (leftField H (X.theta.val p u))
          (leftField H (X.theta.val p v)) (chartAt L (1 : H) 1) := by
  obtain ⟨A,hA⟩ := X.dbar.exists_inducing
  refine ⟨A,hA,?_⟩
  intro p u v
  exact X.pseudoCurvature_of_inducing A hA p
    ⟨A.horizontal p, fun w => A.splits p w⟩ u v

/-- The same formula quantified directly over smooth principal connection
forms. All horizontal-lift fields of the library representation are derived
from the displayed hypotheses by connection_of_form. -/
theorem pseudoCurvature_of_form (α : P → T →L[ℝ] L)
    (ha : SmoothOne T L (fun p u => α p u))
    (hr : ∀ p ξ, α p (orbit π p ξ) = ξ)
    (he : ∀ g p u, α (π.act (p,g)) (translate π g p u) = inverseAd g (α p u))
    (hind : ∀ p u v h, X.dbar.value p u v h = α p v - Complex.I • α p u)
    (p : P) (s : {j : B →L[ℝ] T // ∀ w, baseD π p (j w) = w}) (u v : T) :
    X.pseudoCurvature.val p u v =
      project02 X.dbar.J
        (exteriorOne α + (2 : ℝ)⁻¹ • bracketWedge (H := H) α α) p u v +
      mixedPart π (exteriorOne X.theta.val + bracketWedge (H := H) α X.theta.val)
        p s (baseD π p u) (baseD π p v) +
      VectorField.lieBracket ℂ (leftField H (X.theta.val p u))
        (leftField H (X.theta.val p v)) (chartAt L (1 : H) 1) := by
  obtain ⟨A,hα,hA⟩ := (X.dbar.induces_form_iff α ha hr he).mpr hind
  rw [← hα]
  exact X.pseudoCurvature_of_inducing A hA p s u v

end AlmostPrincipalHiggsPair

end ComplexFiberBundle.Geometry.HiggsBundles

end