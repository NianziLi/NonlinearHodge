import NonlinearBKNMorphism.Geometry.Sections.FirstOrderOperators

/-!
# Higgs sections

Li–Sheng, §2.2, Remark 2.6 and Definitions 2.9–2.10. The total
antiholomorphic space is the inverse image of the quotient splitting.
The Higgs operator is defined on the full complexified base tangent.
Its vanishing can be tested by the two type inclusions.
-/

noncomputable section

namespace NonlinearBKNMorphism.Sections

open TopologicalSpace
open scoped Manifold ContDiff
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates

set_option maxHeartbeats 900000

universe u v w z

variable {B V : Type u} {X : Type v} {S : Type w} {Y : Type z}
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
  [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]
  (P : ComplexFiberBundleOver B V X S Y)
  (u : SmoothSection B V P.f)

open ComplexFiberBundle.Geometry.DolbeaultOperators
open ComplexFiberBundle.Geometry.ComplexBundles.VerticalContraction

/-- The (0,1) plane of the almost complex structure corresponding to D. -/
def antiPlane (D : QuotientDbar P) (x : X) : Submodule ℂ (ComplexTangent B V x) :=
  (LinearMap.range (dbarLift P D x)).comap (P.T01 x).mkQ

/-- Preservation of the (0,1) tangent bundle by the complexified derivative. -/
def IsPseudoHolomorphic (D : QuotientDbar P) : Prop :=
  ∀ (s : S) (a : antiSpace B), cMap (du u s) a.val ∈ antiPlane P D (u.map s)

/-- Remark 2.6 in (0,1) tangent-space form. -/
theorem dbar_zero_iff (D : QuotientDbar P) :
    (∀ s : S, dbar P u D s = 0) ↔ IsPseudoHolomorphic P u D := by
  constructor
  · intro h s a
    refine ⟨a, ?_⟩
    have he := dbar_class P u D s a
    rw [h s, LinearMap.zero_apply, map_zero] at he
    exact (sub_eq_zero.mp he.symm).symm
  · intro h s
    apply LinearMap.ext
    intro a
    obtain ⟨a', ha'⟩ := h s a
    change dbarLift P D (u.map s) a' = sectionClass P u s a.val at ha'
    have he : a' = a := by
      apply Subtype.ext
      rw [← dbarLift_right P D (u.map s) a', ha', sectionClass_right]
    subst a'
    apply includeVertical_injective P (u.map s)
    rw [dbar_class, ha', sub_self, LinearMap.zero_apply, map_zero]

/-- An almost Higgs field is a smooth tensor in f*Ω¹ ⊗ T10. This is the
contracted description on the complex bundle of the first paper.
Smoothness is tested on smooth pullbacks of tangent germs. -/
structure AlmostHiggsField where
  field : (x : X) → B →ₗ[ℂ] P.T10 x
  smooth : ∀ (a : X → B) (x : X), SmoothBaseAt B V P.f (fun y => incl10 (a y)) x →
    SmoothComplexAt B V (fun y => (field y (a y)).val) x

/-- Definition 2.9. -/
def higgsRestriction (θ : AlmostHiggsField P) (s : S) : B →ₗ[ℂ] P.T10 (u.map s) :=
  θ.field (u.map s)

theorem higgsRestriction_apply (θ : AlmostHiggsField P) (s : S) (b : B) :
    higgsRestriction P u θ s b = θ.field (u.map s) b := rfl

/-- Local coefficient of the restriction, evaluated in any vertical coframe. -/
theorem higgsRestriction_local (θ : AlmostHiggsField P) (s : S) (b : B)
    (η : (x : X) → P.T10 x →ₗ[ℂ] ℂ) :
    η (u.map s) (higgsRestriction P u θ s b) =
      ((fun x => η x (θ.field x b)) ∘ u.map) s := rfl

section Base

omit [FiniteDimensional ℂ B] in
/-- The actual type decomposition of the complexified base tangent. -/
theorem typeSum_bijective :
    Function.Bijective ((holomorphicInclusion (B := B)).coprod (antiSpace B).subtype) := by
  constructor
  · apply LinearMap.ker_eq_bot.mp
    apply eq_bot_iff.mpr
    rintro ⟨b, a⟩ ha
    change incl10 b + a.val = 0 at ha
    obtain ⟨c, hc⟩ := a.property
    change incl01 c = a.val at hc
    rw [← hc] at ha
    have hr : b + c = 0 := congrArg vr ha
    have hi : -(Complex.I • b) + Complex.I • c = 0 := congrArg vi ha
    have he : c = b := (smul_right_injective B Complex.I_ne_zero)
      (neg_add_eq_zero.mp hi).symm
    have hb : b = 0 := by
      rw [he] at hr
      have hb := half_real b
      rw [hr, smul_zero] at hb
      exact hb.symm
    have ha0 : a.val = 0 := by
      rw [← hc, he, hb]
      unfold incl01
      rw [smul_zero]
      rfl
    exact Prod.ext hb (Subtype.ext ha0)
  · intro a
    let b := (2 : ℂ)⁻¹ • (vr a + Complex.I • vi a)
    let c := (2 : ℂ)⁻¹ • (vr a - Complex.I • vi a)
    refine ⟨(b, ⟨incl01 c, c, rfl⟩), ?_⟩
    change incl10 b + incl01 c = a
    apply vec_ext
    · change b + c = vr a
      unfold b c
      rw [← smul_add, show vr a + Complex.I • vi a + (vr a - Complex.I • vi a) =
        vr a + vr a by abel, half_complex]
    · change -(Complex.I • b) + Complex.I • c = vi a
      have hc : c - b = -(Complex.I • vi a) := by
        unfold b c
        rw [← smul_sub, show vr a - Complex.I • vi a - (vr a + Complex.I • vi a) =
          -(Complex.I • vi a) + -(Complex.I • vi a) by abel, half_complex]
      rw [← sub_eq_neg_add, ← smul_sub, hc, smul_neg, smul_smul, Complex.I_mul_I,
        neg_one_smul, neg_neg]

def typeSum : (B × antiSpace B) ≃ₗ[ℂ] CVec B :=
  LinearEquiv.ofBijective (holomorphicInclusion.coprod (antiSpace B).subtype) typeSum_bijective

end Base

/-- Definition 2.10, with the negative sign prescribed by Lemma 2.8. -/
def higgsDerivative (D : QuotientDbar P) (θ : AlmostHiggsField P) (s : S) :
    CVec B →ₗ[ℂ] P.T10 (u.map s) :=
  ((-higgsRestriction P u θ s).coprod (dbar P u D s)).comp typeSum.symm.toLinearMap

theorem higgsDerivative_apply (D : QuotientDbar P) (θ : AlmostHiggsField P)
    (s : S) (b : B) (a : antiSpace B) :
    higgsDerivative P u D θ s (incl10 b + a.val) =
      dbar P u D s a - higgsRestriction P u θ s b := by
  change higgsDerivative P u D θ s (typeSum (b, a)) = _
  unfold higgsDerivative
  rw [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  exact (sub_eq_neg_add _ _).symm

def IsHiggsSection (D : QuotientDbar P) (θ : AlmostHiggsField P) : Prop :=
  ∀ s : S, higgsDerivative P u D θ s = 0

theorem isHiggsSection_iff (D : QuotientDbar P) (θ : AlmostHiggsField P) :
    IsHiggsSection P u D θ ↔
      (∀ s : S, dbar P u D s = 0) ∧ (∀ s : S, higgsRestriction P u θ s = 0) := by
  constructor
  · intro h
    constructor
    · intro s
      apply LinearMap.ext
      intro a
      have e := higgsDerivative_apply P u D θ s 0 a
      rw [h s, LinearMap.zero_apply, map_zero, sub_zero] at e
      exact e.symm
    · intro s
      apply LinearMap.ext
      intro b
      have e := higgsDerivative_apply P u D θ s b 0
      rw [h s, LinearMap.zero_apply, map_zero, zero_sub] at e
      exact neg_eq_zero.mp e.symm
  · rintro ⟨hD, hθ⟩ s
    apply LinearMap.ext
    intro a
    obtain ⟨⟨b, c⟩, rfl⟩ := (typeSum (B := B)).surjective a
    change higgsDerivative P u D θ s (incl10 b + c.val) = 0
    rw [higgsDerivative_apply, hD s, hθ s, LinearMap.zero_apply, LinearMap.zero_apply, sub_zero]

theorem isHiggsSection_iff_pseudo (D : QuotientDbar P) (θ : AlmostHiggsField P) :
    IsHiggsSection P u D θ ↔
      IsPseudoHolomorphic P u D ∧ (∀ s : S, θ.field (u.map s) = 0) := by
  rw [isHiggsSection_iff, dbar_zero_iff]
  rfl

end NonlinearBKNMorphism.Sections
