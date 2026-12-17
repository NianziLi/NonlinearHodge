import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import ComplexFiberBundle.Geometry.HiggsBundles.AlmostHiggsField
import ComplexFiberBundle.Geometry.Twisting.ConjugateHamiltonianFields

/-!
Li–Sheng, Nonlinear Riemann–Hilbert correspondence, arXiv:2602.13838v3,
Definition 6.3, equation (6.1), source line 2266.

The complex family supplies the B structure. The A structure acts on
its underlying real vertical tangent bundle. In the real-pair model
of complexification used in Lemma 6.6, projection of i J_A applied to
the conjugate of a (1,0) vector has intrinsic B-coordinate
(J_B J_A - J_A J_B)/2 applied to that vector.
-/

noncomputable section

open Complex (I)
open NonlinearHodge.PaperGeometry
open NzLean.NonlinearHarmonicMetrics.Definition55
open NzLean.NonlinearHarmonicMetrics.Definition51
open NzLean.VariationNonabelianHodgeStructure.Lemma66
open TopologicalSpace
open scoped Manifold ContDiff ComplexConjugate BigOperators

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000

namespace ComplexFiberBundle.Geometry.Twisting

universe u

/-- The conjugate complex vector space, with unchanged underlying
real vectors and conjugated complex scalar multiplication. -/
def ConjugateSpace (V : Type*) := V

instance (V : Type*) [a : AddCommGroup V] : AddCommGroup (ConjugateSpace V) := a

instance (V : Type*) [AddCommGroup V] [Module ℂ V] : Module ℂ (ConjugateSpace V) :=
  Module.compHom V (starRingEnd ℂ)

def barInput {V : Type*} (v : V) : ConjugateSpace V := v

private def unbarInput {V : Type*} (v : ConjugateSpace V) : V := v

theorem barInput_smul {V : Type*} [AddCommGroup V] [Module ℂ V]
    (c : ℂ) (v : V) :
    c • barInput v = barInput (starRingEnd ℂ c • v) := rfl

section RealOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private def halfCommutator (B A : E →L[ℝ] E) : E →L[ℝ] E :=
  ((2 : ℝ)⁻¹ • ContinuousLinearMap.id ℝ E).comp (B.comp A - A.comp B)

private theorem transportHalfCommutator
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (D : E →L[ℝ] F) (B A : E →L[ℝ] E) (b a : F →L[ℝ] F)
    (hb : ∀ v, b (D v) = D (B v)) (ha : ∀ v, a (D v) = D (A v)) (v : E) :
    halfCommutator b a (D v) = D (halfCommutator B A v) := by
  change (2 : ℝ)⁻¹ • (b (a (D v)) - a (b (D v))) =
    D ((2 : ℝ)⁻¹ • (B (A v) - A (B v)))
  rw [ha v, hb (A v), hb v, ha (B v), map_smul, map_sub]

end RealOperators

section Complexification

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]

/-- The projector (id - i J)/2 on the real-pair complexification.
`extendJ` applies the real endomorphism to both components. -/
def positiveProjection (J : E →L[ℝ] E) (w : E × E) : E × E :=
  (2 : ℝ)⁻¹ • (w - timesI (extendJ J w))

private theorem mulI_twice (v : E) : I • (I • v) = -v := by
  rw [smul_smul, Complex.I_mul_I, neg_one_smul]

/-- The intrinsic complex tangent embeds in the positive eigenspace. -/
theorem as10_positive (v : E) :
    extendJ baseJ (as10 v) = timesI (as10 v) := by
  let r := (2 : ℝ)⁻¹
  change (I • (r • v), I • (-(I • (r • v)))) =
    (-(-(I • (r • v))), r • v)
  rw [neg_neg, smul_neg, mulI_twice, neg_neg]

/-- In intrinsic B-coordinates the projection of (x,y) is x + J_B y. -/
theorem positiveProjection_formula (w : E × E) :
    positiveProjection baseJ w = as10 (w.1 + I • w.2) := by
  let r := (2 : ℝ)⁻¹
  apply Prod.ext
  · change r • (w.1 - (-(I • w.2))) = r • (w.1 + I • w.2)
    rw [sub_neg_eq_add]
  · change r • (w.2 - I • w.1) = -(I • (r • (w.1 + I • w.2)))
    rw [smul_comm I r (w.1 + I • w.2), ← smul_neg,
      smul_add I, mulI_twice w.2, ← sub_eq_add_neg, neg_sub]

theorem positiveProjection_fixes_as10 (v : E) :
    positiveProjection baseJ (as10 v) = as10 v := by
  rw [positiveProjection_formula]
  apply congrArg (fun u : E => as10 u)
  change (2 : ℝ)⁻¹ • v + I • (-(I • ((2 : ℝ)⁻¹ • v))) = v
  rw [smul_neg, mulI_twice, neg_neg, ← two_smul ℝ ((2 : ℝ)⁻¹ • v),
    smul_smul, mul_inv_cancel₀ (two_ne_zero : (2 : ℝ) ≠ 0), one_smul]

/-- Calculation of the projected conjugate in the actual
complexification, including the normalization of the eigenspace map. -/
private theorem projected_value (A : E →L[ℝ] E) (v : E) :
    as10 (halfCommutator baseJ A v) =
      positiveProjection baseJ (timesI (extendJ A (barVector (as10 v)))) := by
  rw [positiveProjection_formula]
  apply congrArg (fun u : E => as10 u)
  let r := (2 : ℝ)⁻¹
  change r • (I • A v - A (I • v)) =
    -(A (-(-(I • (r • v))))) + I • A (r • v)
  rw [neg_neg, smul_comm I r v, map_smul A r (I • v), map_smul A r v,
    smul_comm I r (A v), smul_sub, sub_eq_add_neg, add_comm]

private theorem halfCommutator_I (A : E →L[ℝ] E) (v : E) :
    halfCommutator baseJ A (I • v) = -(I • halfCommutator baseJ A v) := by
  let r := (2 : ℝ)⁻¹
  change r • (I • A (I • v) - A (I • (I • v))) =
    -(I • (r • (I • A v - A (I • v))))
  rw [smul_comm I r (I • A v - A (I • v)), ← smul_neg,
    smul_sub I, neg_sub, mulI_twice v, mulI_twice (A v), map_neg]

private theorem scalar_parts (c : ℂ) (v : E) :
    c • v = c.re • v + c.im • (I • v) := by
  have hreal (r : ℝ) (w : E) : (r : ℂ) • w = r • w := by
    have hr : r • (1 : ℂ) = (r : ℂ) :=
      (Algebra.smul_def r (1 : ℂ)).trans (mul_one _)
    rw [← hr, smul_assoc, one_smul]
  calc
    c • v = ((c.re : ℂ) + (c.im : ℂ) * I) • v := by rw [Complex.re_add_im]
    _ = _ := by rw [add_smul, mul_smul, hreal c.re v, hreal c.im (I • v)]

private theorem halfCommutator_conj (A : E →L[ℝ] E) (c : ℂ) (v : E) :
    halfCommutator baseJ A (starRingEnd ℂ c • v) =
      c • halfCommutator baseJ A v := by
  rw [scalar_parts (starRingEnd ℂ c) v, map_add, map_smul, map_smul,
    halfCommutator_I, scalar_parts c (halfCommutator baseJ A v)]
  simp only [Complex.conj_re, Complex.conj_im, neg_smul, smul_neg, neg_neg]

/-- Conjugating the argument makes the projected field complex-linear. -/
private def projectedLinear {V : Type*} [AddCommGroup V] [Module ℂ V]
    (A : E →L[ℝ] E) (h : V →ₗ[ℂ] E) : ConjugateSpace V →ₗ[ℂ] E where
  toFun v := halfCommutator baseJ A (h (unbarInput v))
  map_add' := by
    intro v w
    change halfCommutator baseJ A (h (unbarInput v + unbarInput w)) =
      halfCommutator baseJ A (h (unbarInput v)) +
        halfCommutator baseJ A (h (unbarInput w))
    rw [map_add, map_add]
  map_smul' := by
    intro c v
    change halfCommutator baseJ A (h (starRingEnd ℂ c • unbarInput v)) =
      c • halfCommutator baseJ A (h (unbarInput v))
    rw [map_smul h, halfCommutator_conj]

end Complexification

section SmoothOperators

variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  {H : Type*} [TopologicalSpace H]
  {P : Type*} [TopologicalSpace P] [ChartedSpace H P]
  {K : ModelWithCorners ℝ D H} {d : Set P}

private theorem smoothComposition
    {U V W : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {a : P → V →L[ℝ] W} {b : P → U →L[ℝ] V}
    (ha : ContMDiffOn K 𝓘(ℝ, V →L[ℝ] W) ∞ a d)
    (hb : ContMDiffOn K 𝓘(ℝ, U →L[ℝ] V) ∞ b d) :
    ContMDiffOn K 𝓘(ℝ, U →L[ℝ] W) ∞ (fun x => (a x).comp (b x)) d := by
  have hc : ContMDiffOn K
      𝓘(ℝ, (V →L[ℝ] W) →L[ℝ] (U →L[ℝ] V) →L[ℝ] (U →L[ℝ] W)) ∞
      (fun _ : P => ContinuousLinearMap.compL ℝ U V W) d := contMDiffOn_const
  exact (hc.clm_apply ha).clm_apply hb

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem smoothHalfCommutator {b a : P → E →L[ℝ] E}
    (hb : ContMDiffOn K 𝓘(ℝ, E →L[ℝ] E) ∞ b d)
    (ha : ContMDiffOn K 𝓘(ℝ, E →L[ℝ] E) ∞ a d) :
    ContMDiffOn K 𝓘(ℝ, E →L[ℝ] E) ∞
      (fun x => halfCommutator (b x) (a x)) d := by
  have hr : ContMDiffOn K 𝓘(ℝ, E →L[ℝ] E) ∞
      (fun _ : P => (2 : ℝ)⁻¹ • ContinuousLinearMap.id ℝ E) d :=
    contMDiffOn_const
  exact smoothComposition hr ((smoothComposition hb ha).sub (smoothComposition ha hb))

private def columnOperator [FiniteDimensional ℝ E] (l : E →L[ℝ] ℝ) :
    E →L[ℝ] (E →L[ℝ] E) :=
  let T : E →ₗ[ℝ] (E →L[ℝ] E) :=
    { toFun := fun v => l.smulRight v
      map_add' := by
        intro v w
        apply ContinuousLinearMap.ext
        intro u
        exact smul_add (l u) v w
      map_smul' := by
        intro r v
        apply ContinuousLinearMap.ext
        intro u
        exact smul_comm (l u) r v }
  T.toContinuousLinearMap

/-- The family's smoothness condition tests constant real vectors.
A finite real basis upgrades these tests to operator-valued smoothness. -/
private theorem smoothOfColumns [FiniteDimensional ℝ E] {T : P → E →L[ℝ] E}
    (h : ∀ u : E, ContMDiffOn K 𝓘(ℝ, E) ∞ (fun x => T x u) d) :
    ContMDiffOn K 𝓘(ℝ, E →L[ℝ] E) ∞ T d := by
  classical
  let b := Module.finBasis ℝ E
  have aux : ∀ t : Finset (Fin (Module.finrank ℝ E)),
      ∃ g : P → E →L[ℝ] E, ContMDiffOn K 𝓘(ℝ, E →L[ℝ] E) ∞ g d ∧
        ∀ (x : P) (u : E), g x u = T x (∑ i ∈ t, b.repr u i • b i) := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      refine ⟨fun _ => 0, contMDiffOn_const, ?_⟩
      intro x u
      simp
    | @insert i t hi ih =>
      obtain ⟨g, hg, eg⟩ := ih
      let L := columnOperator (b.coord i).toContinuousLinearMap
      have hl : ContMDiffOn K 𝓘(ℝ, E →L[ℝ] (E →L[ℝ] E)) ∞
          (fun _ : P => L) d := contMDiffOn_const
      refine ⟨fun x => L (T x (b i)) + g x,
        (hl.clm_apply (h (b i))).add hg, ?_⟩
      intro x u
      change b.repr u i • T x (b i) + g x u = _
      rw [eg x u, Finset.sum_insert hi, map_add, map_smul]
  obtain ⟨g, hg, eg⟩ := aux Finset.univ
  have hgt : g = T := by
    funext x
    apply ContinuousLinearMap.ext
    intro u
    rw [eg x u, b.sum_repr]
  rw [← hgt]
  exact hg

end SmoothOperators

/-- Real continuous linear maps for the underlying real tangent models. -/
abbrev UnderlyingRealMap (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] :=
  letI : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ ℂ E
  letI : NormedSpace ℝ F := NormedSpace.restrictScalars ℝ ℂ F
  E →L[ℝ] F

theorem restrictedScalarTower (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] :
    letI : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ ℂ E
    IsScalarTower ℝ ℂ E := by
  letI : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ ℂ E
  exact ⟨fun r c v => by
    rw [Algebra.smul_def r c]
    exact mul_smul (algebraMap ℝ ℂ r) c v⟩

variable {S : ComplexManifold.{u}}

abbrev VerticalEnd (f : ComplexFamily S) :=
  (x : FamilyTotal f) → UnderlyingRealMap (f.fiber x.1).model (f.fiber x.1).model

/-- Smoothness of a vertical endomorphism in the real product atlas,
using exactly the constant-vector tests of `ComplexFamily.smoothJ`. -/
def SmoothVerticalEnd (f : ComplexFamily S) (J : VerticalEnd f) : Prop :=
  ∀ (i : S.carrier) (q : f.typical.carrier) (a : f.typical.model),
    SmoothCoordinate S f.typical (f.patch i) q (E := f.typical.model)
      (fun s hs z =>
        let e := f.trivialize i s hs
        let y := fiberPoint (f.fiber s) f.typical e q z
        fromFiber (f.fiber s) f.typical e q z
          (J ⟨s, y⟩ (toFiber (f.fiber s) f.typical e q z a)))

/-- A smooth complex structure on the same real vertical tangent bundle. -/
structure VerticalComplexStructure (f : ComplexFamily S) where
  J : VerticalEnd f
  square : ∀ (x : FamilyTotal f) (v : (f.fiber x.1).model), J x (J x v) = -v
  smooth : SmoothVerticalEnd f J

/-- The intrinsic B structure of the given complex family. -/
def verticalB (f : ComplexFamily S) : VerticalEnd f := fun x =>
  letI : NormedSpace ℝ (f.fiber x.1).model :=
    NormedSpace.restrictScalars ℝ ℂ (f.fiber x.1).model
  letI : IsScalarTower ℝ ℂ (f.fiber x.1).model :=
    restrictedScalarTower (f.fiber x.1).model
  baseJ (E := (f.fiber x.1).model)

theorem verticalB_apply (f : ComplexFamily S) (x : FamilyTotal f)
    (v : (f.fiber x.1).model) :
    verticalB f x v = verticalJ (f.fiber x.1) x.2 v := rfl

theorem verticalB_smooth (f : ComplexFamily S) : SmoothVerticalEnd f (verticalB f) := by
  intro i q a
  exact f.smoothJ i q a

private def readVertical (X Y : ComplexManifold.{u}) (e : X.carrier ≃ Y.carrier)
    (q : Y.carrier) (z : Y.model) : UnderlyingRealMap X.model Y.model :=
  letI : NormedSpace ℝ X.model := NormedSpace.restrictScalars ℝ ℂ X.model
  letI : NormedSpace ℝ Y.model := NormedSpace.restrictScalars ℝ ℂ Y.model
  mfderiv 𝓘(ℝ, X.model) 𝓘(ℝ, Y.model)
    (fun x : X.carrier => chartAt Y.model q (e x)) (fiberPoint X Y e q z)

private def chartEnd (f : ComplexFamily S) (J : VerticalEnd f)
    (i s : S.carrier) (hs : s ∈ f.patch i) (q : f.typical.carrier)
    (z : f.typical.model) : UnderlyingRealMap f.typical.model f.typical.model :=
  letI : NormedSpace ℝ (f.fiber s).model :=
    NormedSpace.restrictScalars ℝ ℂ (f.fiber s).model
  letI : NormedSpace ℝ f.typical.model :=
    NormedSpace.restrictScalars ℝ ℂ f.typical.model
  let e := f.trivialize i s hs
  let y := fiberPoint (f.fiber s) f.typical e q z
  let C : f.typical.model →L[ℝ] (f.fiber s).model :=
    mfderiv 𝓘(ℝ, f.typical.model) 𝓘(ℝ, (f.fiber s).model)
      (fun w : f.typical.model => e.symm ((chartAt f.typical.model q).symm w)) z
  (readVertical (f.fiber s) f.typical e q z).comp ((J ⟨s, y⟩).comp C)

/-- A smooth operator representative intertwining the intrinsic
endomorphism and the real differential of each product chart. -/
private theorem chartEnd_smooth (f : ComplexFamily S) (J : VerticalEnd f)
    (hJ : SmoothVerticalEnd f J) (i : S.carrier) (q : f.typical.carrier) :
    letI : NormedSpace ℝ S.model := NormedSpace.restrictScalars ℝ ℂ S.model
    letI : NormedSpace ℝ f.typical.model :=
      NormedSpace.restrictScalars ℝ ℂ f.typical.model
    ∃ a : S.carrier × f.typical.model → (f.typical.model →L[ℝ] f.typical.model),
      ContMDiffOn (ModelWithCorners.prod 𝓘(ℝ, S.model) 𝓘(ℝ, f.typical.model))
        𝓘(ℝ, f.typical.model →L[ℝ] f.typical.model) ∞ a
        {r | r.1 ∈ f.patch i ∧ r.2 ∈ (chartAt f.typical.model q).target} ∧
      ∀ (s : S.carrier) (hs : s ∈ f.patch i) (z : f.typical.model),
        z ∈ (chartAt f.typical.model q).target → ∀ v : (f.fiber s).model,
          a (s, z) (fromFiber (f.fiber s) f.typical (f.trivialize i s hs) q z v) =
            fromFiber (f.fiber s) f.typical (f.trivialize i s hs) q z
              (J ⟨s, fiberPoint (f.fiber s) f.typical (f.trivialize i s hs) q z⟩ v) := by
  classical
  letI : NormedSpace ℝ S.model := NormedSpace.restrictScalars ℝ ℂ S.model
  letI : NormedSpace ℝ f.typical.model :=
    NormedSpace.restrictScalars ℝ ℂ f.typical.model
  letI : IsScalarTower ℝ ℂ f.typical.model := restrictedScalarTower f.typical.model
  letI : FiniteDimensional ℂ f.typical.model := f.typicalFinite
  letI : FiniteDimensional ℝ ℂ :=
    Module.Finite.of_surjective
      Complex.equivRealProdCLM.symm.toLinearEquiv.toLinearMap
      Complex.equivRealProdCLM.symm.surjective
  letI : FiniteDimensional ℝ f.typical.model :=
    FiniteDimensional.trans ℝ ℂ f.typical.model
  let a : S.carrier × f.typical.model → (f.typical.model →L[ℝ] f.typical.model) :=
    fun r => if hs : r.1 ∈ f.patch i then chartEnd f J i r.1 hs q r.2 else 0
  have aval (s : S.carrier) (hs : s ∈ f.patch i) (z : f.typical.model) :
      a (s, z) = chartEnd f J i s hs q z := by
    simp only [a, dif_pos hs]
  refine ⟨a, ?_, ?_⟩
  · apply smoothOfColumns
    intro u
    obtain ⟨t, ht, et⟩ := hJ i q u
    apply ht.congr
    rintro ⟨s, z⟩ hr
    change a (s, z) u = t (s, z)
    rw [aval s hr.1 z]
    exact (et s hr.1 z hr.2).symm
  · intro s hs z hz v
    rw [aval s hs z]
    let e := f.trivialize i s hs
    let y := fiberPoint (f.fiber s) f.typical e q z
    change fromFiber (f.fiber s) f.typical e q z
        (J ⟨s, y⟩ (toFiber (f.fiber s) f.typical e q z
          (fromFiber (f.fiber s) f.typical e q z v))) =
      fromFiber (f.fiber s) f.typical e q z (J ⟨s, y⟩ v)
    rw [(fiber_differentials_inverse (f.fiber s) f.typical e
      (f.fiberSmooth i s hs) q z hz).1 v]

/-- Joint smoothness of the real coefficient operators of a bundle map
from the pullback of the base tangent bundle. For the conjugate source
we use the same real coordinates on the underlying vectors. -/
def SmoothPullbackCoefficients (f : ComplexFamily S)
    (h : (x : FamilyTotal f) → TangentSpace 𝓘(ℂ, S.model) x.1 →
      (f.fiber x.1).model) : Prop :=
  ∀ (i p : S.carrier) (q : f.typical.carrier),
    letI : NormedSpace ℝ S.model := NormedSpace.restrictScalars ℝ ℂ S.model
    letI : NormedSpace ℝ f.typical.model :=
      NormedSpace.restrictScalars ℝ ℂ f.typical.model
    ∃ a : S.carrier × f.typical.model → (S.model →L[ℝ] f.typical.model),
      ContMDiffOn
        (ModelWithCorners.prod 𝓘(ℝ, S.model) 𝓘(ℝ, f.typical.model))
        𝓘(ℝ, S.model →L[ℝ] f.typical.model) ∞ a
        {r | r.1 ∈ f.patch i ∧ r.1 ∈ (chartAt S.model p).source ∧
          r.2 ∈ (chartAt f.typical.model q).target} ∧
      ∀ (s : S.carrier) (hs : s ∈ f.patch i),
        s ∈ (chartAt S.model p).source →
        ∀ z : f.typical.model, z ∈ (chartAt f.typical.model q).target →
          ∀ v : TangentSpace 𝓘(ℂ, S.model) s,
            a (s, z) (baseCoord S p s v) =
              fromFiber (f.fiber s) f.typical (f.trivialize i s hs) q z
                (h ⟨s, fiberPoint (f.fiber s) f.typical
                  (f.trivialize i s hs) q z⟩ v)

/-- The smoothness convention agrees with the imported almost Higgs
field after contraction of its covariant tensor factor. -/
theorem smoothHiggsContraction {f : ComplexFamily S} (θ : AlmostHiggsField f) :
    SmoothPullbackCoefficients f (fun x v => tensorAction (θ.value x) v) :=
  θ.smooth

/-- The projected conjugate of every smooth complex bundle morphism
from f*TS to the B-vertical tangent is a smooth complex bundle morphism
from f*conjugate(TS) to that same vertical tangent. The equality in the
complexification is precisely the assignment in equation (6.1). -/
theorem smoothProjectedConjugate (f : ComplexFamily S) (A : VerticalComplexStructure f)
    (h : (x : FamilyTotal f) →
      TangentSpace 𝓘(ℂ, S.model) x.1 →ₗ[ℂ] (f.fiber x.1).model)
    (hh : SmoothPullbackCoefficients f (fun x v => h x v)) :
    ∃ g : (x : FamilyTotal f) →
        ConjugateSpace (TangentSpace 𝓘(ℂ, S.model) x.1) →ₗ[ℂ] (f.fiber x.1).model,
      SmoothPullbackCoefficients f (fun x v => g x (barInput v)) ∧
      ∀ (x : FamilyTotal f) (v : TangentSpace 𝓘(ℂ, S.model) x.1),
        letI : NormedSpace ℝ (f.fiber x.1).model :=
          NormedSpace.restrictScalars ℝ ℂ (f.fiber x.1).model
        letI : IsScalarTower ℝ ℂ (f.fiber x.1).model :=
          restrictedScalarTower (f.fiber x.1).model
        as10 (g x (barInput v)) = positiveProjection (verticalB f x)
          (timesI (extendJ (A.J x) (barVector (as10 (h x v))))) := by
  let g : (x : FamilyTotal f) →
      ConjugateSpace (TangentSpace 𝓘(ℂ, S.model) x.1) →ₗ[ℂ] (f.fiber x.1).model :=
    fun x =>
      letI : NormedSpace ℝ (f.fiber x.1).model :=
        NormedSpace.restrictScalars ℝ ℂ (f.fiber x.1).model
      letI : IsScalarTower ℝ ℂ (f.fiber x.1).model :=
        restrictedScalarTower (f.fiber x.1).model
      projectedLinear (A.J x) (h x)
  refine ⟨g, ?_, ?_⟩
  · intro i p q
    letI : NormedSpace ℝ S.model := NormedSpace.restrictScalars ℝ ℂ S.model
    letI : NormedSpace ℝ f.typical.model :=
      NormedSpace.restrictScalars ℝ ℂ f.typical.model
    obtain ⟨a, ha, ea⟩ := chartEnd_smooth f A.J A.smooth i q
    obtain ⟨b, hb, eb⟩ := chartEnd_smooth f (verticalB f) (verticalB_smooth f) i q
    obtain ⟨c, hc, ec⟩ := hh i p q
    have hdom :
        {r : S.carrier × f.typical.model | r.1 ∈ f.patch i ∧
          r.1 ∈ (chartAt S.model p).source ∧
          r.2 ∈ (chartAt f.typical.model q).target} ⊆
        {r : S.carrier × f.typical.model | r.1 ∈ f.patch i ∧
          r.2 ∈ (chartAt f.typical.model q).target} :=
      fun _ hr => ⟨hr.1, hr.2.2⟩
    refine ⟨fun r => (halfCommutator (b r) (a r)).comp (c r),
      smoothComposition (smoothHalfCommutator (hb.mono hdom) (ha.mono hdom)) hc, ?_⟩
    intro s hs hp z hz v
    change halfCommutator (b (s, z)) (a (s, z))
      (c (s, z) (baseCoord S p s v)) = _
    rw [ec s hs hp z hz v]
    letI : NormedSpace ℝ (f.fiber s).model :=
      NormedSpace.restrictScalars ℝ ℂ (f.fiber s).model
    let e := f.trivialize i s hs
    let x : FamilyTotal f := ⟨s, fiberPoint (f.fiber s) f.typical e q z⟩
    exact transportHalfCommutator (readVertical (f.fiber s) f.typical e q z)
      (verticalB f x) (A.J x) (b (s, z)) (a (s, z))
      (eb s hs z hz) (ea s hs z hz) (h x v)
  · intro x v
    letI : NormedSpace ℝ (f.fiber x.1).model :=
      NormedSpace.restrictScalars ℝ ℂ (f.fiber x.1).model
    letI : IsScalarTower ℝ ℂ (f.fiber x.1).model :=
      restrictedScalarTower (f.fiber x.1).model
    exact projected_value (A.J x) (h x v)

end ComplexFiberBundle.Geometry.Twisting

end
