import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Complex.Basic

/-! # The semiharmonic linearization of the Hitchin equation -/

noncomputable section

open Complex Filter
open scoped Topology

namespace NonlinearHodge.PaperGeometry.HitchinMetric

variable {E U F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup U] [NormedSpace ℂ U] [NormedSpace ℝ U] [IsScalarTower ℝ ℂ U]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F]

/-- The degree-zero, one-form and two-form operators in the linearization
at a fixed solution. The type identities implement the vanishing of
(2,0)- and (0,2)-forms on a curve. -/
structure Linearization (E U F : Type*)
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup U] [NormedSpace ℂ U] [NormedSpace ℝ U]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F] where
  partialA : E →L[ℂ] U
  dbar : U →L[ℂ] F
  covariant : U →L[ℂ] F
  bracket : U →L[ℂ] U →L[ℂ] F
  action : E →L[ℂ] U →L[ℂ] U
  tau : U →L[ℝ] U
  tauTwo : F →L[ℝ] F
  higgs : U
  tau_square : ∀ u, tau (tau u) = u
  covariant_tau : ∀ u, covariant (tau u) = tauTwo (covariant u)
  tau_bracket : ∀ u v, tauTwo (bracket u v) = bracket (tau u) (tau v)
  bracket_symm : ∀ u v, bracket u v = bracket v u
  dbar_partial : ∀ z, dbar (partialA z) = covariant (partialA z)
  dbar_action : ∀ z, dbar (action z (tau higgs)) = 0
  bracket_partial : ∀ z, bracket higgs (partialA z) = 0

variable (L : Linearization E U F)

namespace Linearization

private def halfI : ℂ := (2 * I)⁻¹

/-- The zero-to-one form part of D′. -/
def Dprime : E →L[ℂ] U :=
  L.partialA - halfI • ((ContinuousLinearMap.apply ℂ U (L.tau L.higgs)).comp L.action)

/-- The one-to-two form part of D″. -/
def Ddoubleprime : U →L[ℂ] F := L.dbar + halfI • L.bracket L.higgs

omit [IsScalarTower ℝ ℂ U] [IsScalarTower ℝ ℂ F] in
theorem Ddoubleprime_Dprime (z : E) :
    L.Ddoubleprime (L.Dprime z) =
      L.covariant (L.partialA z) + (1 / 4 : ℂ) • L.bracket L.higgs (L.action z (L.tau L.higgs)) := by
  have scalar : -(halfI * halfI) = (1 / 4 : ℂ) := by
    apply Complex.ext <;>
      norm_num [halfI, Complex.mul_re, Complex.mul_im, Complex.inv_re, Complex.inv_im,
        Complex.div_re, Complex.div_im, Complex.normSq_apply]
  simp only [Ddoubleprime, Dprime, ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
    map_sub, map_add, map_smul, L.dbar_partial, L.dbar_action, L.bracket_partial, smul_zero, sub_zero,
    zero_sub, add_zero, zero_add, sub_eq_add_neg, smul_neg, smul_smul, mul_neg, neg_mul, ← neg_smul, scalar]

/-- The Hitchin residual in an affine chart on connections, with the
reference curvature held fixed. -/
def residual (baseCurvature : F) (a φ : U) (τ : U →L[ℝ] U) : F :=
  baseCurvature + L.covariant a + (1 / 2 : ℂ) • L.bracket a a -
    (1 / 4 : ℂ) • L.bracket φ (τ φ)

omit [IsScalarTower ℝ ℂ U] [IsScalarTower ℝ ℂ F] in
/-- Higgs reflection preserves the full metric equation. -/
theorem residual_neg_higgs (baseCurvature : F) (a φ : U) (τ : U →L[ℝ] U) :
    L.residual baseCurvature a (-φ) τ = L.residual baseCurvature a φ τ := by
  simp only [residual,map_neg,ContinuousLinearMap.neg_apply,neg_neg]

/-- Differentiation of the full residual in a semiharmonic direction.
The remaining term is precisely the elliptic operator on the infinitesimal
Cartan involution from CTW Theorem 4.24. -/
theorem residual_hasDerivAt
    (baseCurvature : F) (a φ : ℝ → U) (τ : ℝ → U →L[ℝ] U)
    (b ψ χ : U) (z : E) (ha0 : a 0 = 0) (hφ0 : φ 0 = L.higgs) (hτ0 : τ 0 = L.tau)
    (ha : HasDerivAt a (b + L.tau b - L.partialA z) 0)
    (hφ : HasDerivAt φ (ψ + χ) 0)
    (hτ : HasDerivAt τ (((L.action z).restrictScalars ℝ).comp L.tau) 0)
    (typeLeft : L.bracket χ (L.tau L.higgs) = 0)
    (typeRight : L.bracket L.higgs (L.tau χ) = 0)
    (semiharmonic : L.covariant b = (1 / 4 : ℂ) • L.bracket (L.tau L.higgs) ψ) :
    HasDerivAt (fun t => L.residual baseCurvature (a t) (φ t) (τ t))
      (-(L.Ddoubleprime (L.Dprime z))) 0 := by
  let B := L.bracket.bilinearRestrictScalars ℝ
  have dA := (L.covariant.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 ha
  have baa := ((B.hasFDerivAt.comp_hasDerivAt 0 ha).clm_apply ha)
  have bφ := ((B.hasFDerivAt.comp_hasDerivAt 0 hφ).clm_apply (hτ.clm_apply hφ))
  have derivative := HasDerivAt.sub
    (HasDerivAt.add (HasDerivAt.const_add baseCurvature dA) (HasDerivAt.const_smul (1 / 2 : ℂ) baa))
    (HasDerivAt.const_smul (1 / 4 : ℂ) bφ)
  refine HasDerivAt.congr_deriv derivative ?_
  have covariant_apply (u : U) : (L.covariant.restrictScalars ℝ) u = L.covariant u := rfl
  have action_apply (u : U) : ((L.action z).restrictScalars ℝ) u = L.action z u := rfl
  simp only [B, ContinuousLinearMap.comp_apply, covariant_apply, action_apply,
    ContinuousLinearMap.bilinearRestrictScalars_apply_apply, Function.comp_apply,
    ContinuousLinearMap.add_apply, ContinuousLinearMap.zero_apply, sub_zero, ha0, hφ0, hτ0, map_zero, zero_add, smul_zero,
    add_zero, map_add, map_sub, L.covariant_tau, semiharmonic, typeLeft, typeRight,
    Ddoubleprime_Dprime]
  have hscalar : L.tauTwo ((1 / 4 : ℂ) • L.bracket (L.tau L.higgs) ψ) =
      (1 / 4 : ℂ) • L.bracket L.higgs (L.tau ψ) := by
    rw [show (1 / 4 : ℂ) = algebraMap ℝ ℂ (1 / 4) by norm_num]
    simp only [algebraMap_smul, map_smul, L.tau_bracket, L.tau_square]
  rw [hscalar, L.bracket_symm ψ (L.tau L.higgs)]
  module

/-- Stability supplies injectivity on degree-zero sections. The integrated
adjoint identity tests a two-form against a zero-form. Its positive
one-form pairing can be the L² metric even when the operators use stronger
norms to take derivatives. -/
structure StabilityData where
  oneFormPairing : U →L[ℝ] U →L[ℝ] ℝ
  twoFormTest : E → F →L[ℝ] ℝ
  green : ∀ z u, twoFormTest z (L.Ddoubleprime u) = oneFormPairing (L.Dprime z) u
  positive : ∀ u, oneFormPairing u u = 0 → u = 0
  stable : Function.Injective L.Dprime

omit [IsScalarTower ℝ ℂ U] [IsScalarTower ℝ ℂ F] in
theorem StabilityData.eq_zero_of_Ddoubleprime_Dprime {L : Linearization E U F} (m : L.StabilityData) (z : E)
    (hz : L.Ddoubleprime (L.Dprime z) = 0) : z = 0 := by
  have h := m.green z (L.Dprime z)
  rw [hz, map_zero] at h
  exact m.stable ((m.positive _ h.symm).trans L.Dprime.map_zero.symm)

section CompatibleConnection

variable [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]

/-- The Chern-Singer connection preserves the Cartan involution.
These data give that identity along a path and its fixed covariant
derivative on zero-forms. -/
structure CompatibleConnection (a : ℝ → U) (τ : ℝ → U →L[ℝ] U)
    (a' b : U) (z : E) where
  sectionsBracket : E →L[ℂ] E →L[ℂ] E
  covariantZero : E →L[ℝ] U
  cartanZero : ℝ → E →L[ℝ] E
  holomorphicPart : U →L[ℝ] U
  antiholomorphicPart : U →L[ℝ] U
  a_at : a 0 = 0
  a_variation : HasDerivAt a a' 0
  cartan_at : τ 0 = L.tau
  cartan_variation : HasDerivAt τ (((L.action z).restrictScalars ℝ).comp L.tau) 0
  cartanZero_variation : HasDerivAt cartanZero
    (((sectionsBracket z).restrictScalars ℝ).comp (cartanZero 0)) 0
  preserves_cartan : ∀ x, ∀ᶠ t in 𝓝 0,
    covariantZero (cartanZero t x) - L.action (cartanZero t x) (a t) =
      τ t (covariantZero x - L.action x (a t))
  leibniz : ∀ x y, covariantZero (sectionsBracket x y) =
    L.action x (covariantZero y) - L.action y (covariantZero x)
  equivariant : ∀ x u, L.tau (L.action x u) = L.action (cartanZero 0 x) (L.tau u)
  faithful : ∀ u, (∀ x, L.action x u = 0) → u = 0
  cartanZero_onto : Function.Surjective (cartanZero 0)
  type_decomposition : ∀ u, holomorphicPart u + antiholomorphicPart u = u
  cartan_exchanges_types : ∀ u, holomorphicPart (L.tau u) = L.tau (antiholomorphicPart u)
  partialA_eq : ∀ x, holomorphicPart (covariantZero x) = L.partialA x
  anti_variation : antiholomorphicPart a' = b

variable {L} {a : ℝ → U} {τ : ℝ → U →L[ℝ] U} {a' b : U} {z : E}

omit [IsScalarTower ℝ ℂ F] in
/-- CTW Lemma 4.25, obtained by differentiating compatibility with the
Cartan involution and using faithfulness of the adjoint action. -/
theorem CompatibleConnection.variation_eq (p : L.CompatibleConnection a τ a' b z) :
    a' = b + L.tau b - L.partialA z := by
  let act := L.action.bilinearRestrictScalars ℝ
  have commutes (x : E) : p.covariantZero (p.cartanZero 0 x) = L.tau (p.covariantZero x) := by
    simpa only [p.a_at, p.cartan_at, map_zero, sub_zero] using (p.preserves_cartan x).self_of_nhds
  have kernel : ∀ x, L.action (p.cartanZero 0 x) (a' + p.covariantZero z - L.tau a') = 0 := by
    intro x
    have dCartanZero := p.cartanZero_variation.clm_apply (hasDerivAt_const (0 : ℝ) x)
    have d1 := p.covariantZero.hasFDerivAt.comp_hasDerivAt (0 : ℝ) dCartanZero
    have d2 := (act.hasFDerivAt.comp_hasDerivAt (0 : ℝ) dCartanZero).clm_apply p.a_variation
    have d3 := p.cartan_variation.clm_apply
      (((act x).hasFDerivAt.comp_hasDerivAt (0 : ℝ) p.a_variation).const_sub (p.covariantZero x))
    have derivative := (d1.sub d2).unique (d3.congr_of_eventuallyEq (p.preserves_cartan x))
    have cartanAct (u : U) : ((L.action z).restrictScalars ℝ) u = L.action z u := rfl
    have sectionAct (u : E) : ((p.sectionsBracket z).restrictScalars ℝ) u =
        p.sectionsBracket z u := rfl
    simp only [Function.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.bilinearRestrictScalars_apply_apply, act, p.a_at, p.cartan_at,
      map_zero, zero_add, add_zero, sub_zero, map_neg, cartanAct, sectionAct,
      p.leibniz, commutes x, p.equivariant] at derivative
    rw [map_sub, map_add]
    calc
      _ = (L.action z (L.tau (p.covariantZero x)) -
            L.action (p.cartanZero 0 x) (L.tau a')) -
          (L.action z (L.tau (p.covariantZero x)) -
            L.action (p.cartanZero 0 x) (p.covariantZero z) - L.action (p.cartanZero 0 x) a') := by abel
      _ = 0 := sub_eq_zero.mpr (by simpa only [sub_eq_add_neg] using derivative.symm)
  have h := p.faithful _ fun x => by
    obtain ⟨y,rfl⟩ := p.cartanZero_onto x
    exact kernel y
  have part := congrArg p.holomorphicPart (sub_eq_zero.mp h)
  rw [map_add, p.partialA_eq, p.cartan_exchanges_types, p.anti_variation] at part
  have hhol := eq_sub_iff_add_eq.mpr part
  rw [← p.type_decomposition a', hhol, p.anti_variation]
  abel

end CompatibleConnection

variable [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]

/-- First-order path data in CTW's semiharmonic slice. The Cartan
compatibility of the Chern-Singer connection gives its first variation.
The infinitesimal Cartan involution acts by the adjoint action. -/
structure SemiharmonicPath (φ : ℝ → U) (ψ χ : U) where
  baseCurvature : F
  connection : ℝ → U
  cartan : ℝ → U →L[ℝ] U
  antiConnectionVariation : U
  connectionTangent : U
  generator : E
  compatibility : L.CompatibleConnection connection cartan connectionTangent antiConnectionVariation generator
  higgs_at : φ 0 = L.higgs
  higgs_variation : HasDerivAt φ (ψ + χ) 0
  typeLeft : L.bracket χ (L.tau L.higgs) = 0
  typeRight : L.bracket L.higgs (L.tau χ) = 0
  semiharmonic : L.covariant antiConnectionVariation = (1 / 4 : ℂ) • L.bracket (L.tau L.higgs) ψ
  solves : ∀ᶠ t in 𝓝 0, L.residual baseCurvature (connection t) (φ t) (cartan t) = 0

variable {L} {φ : ℝ → U} {ψ χ : U}

/-- The infinitesimal generator of the harmonic metric vanishes along a
semiharmonic path. -/
theorem SemiharmonicPath.generator_eq_zero (p : L.SemiharmonicPath φ ψ χ)
    (stable : L.StabilityData) : p.generator = 0 := by
  have variation := p.compatibility.a_variation
  rw [p.compatibility.variation_eq] at variation
  have h := L.residual_hasDerivAt p.baseCurvature p.connection φ p.cartan
    p.antiConnectionVariation ψ χ p.generator p.compatibility.a_at p.higgs_at p.compatibility.cartan_at
    variation p.higgs_variation p.compatibility.cartan_variation p.typeLeft p.typeRight p.semiharmonic
  have zero : HasDerivAt (fun t => L.residual p.baseCurvature (p.connection t) (φ t) (p.cartan t)) 0 0 :=
    (hasDerivAt_const (0 : ℝ) (0 : F)).congr_of_eventuallyEq p.solves
  exact stable.eq_zero_of_Ddoubleprime_Dprime p.generator (neg_eq_zero.mp (h.unique zero))

/-- The stationary Cartan involution in CTW Theorem 4.24. -/
theorem SemiharmonicPath.cartan_hasDerivAt_zero (p : L.SemiharmonicPath φ ψ χ)
    (stable : L.StabilityData) : HasDerivAt p.cartan 0 0 := by
  have h := p.compatibility.cartan_variation
  rw [p.generator_eq_zero stable, map_zero] at h
  exact h

end Linearization

end NonlinearHodge.PaperGeometry.HitchinMetric
