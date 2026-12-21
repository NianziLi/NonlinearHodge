import NonlinearBKNMorphism.Geometry.Subfibrations.CalabiChern
import Batteries.Tactic.OpenPrivate
import Mathlib.Tactic.Module

/-!
# The Chern curvature as the antiholomorphic derivative of the connection

Differentiate MΓ = ∂M along the two real directions of the complex
line. Symmetry of the second derivative cancels the mixed terms.
This identifies the lower-index expression used in the Levi formula
with the diagonal of the curvature of the actual Chern connection.
-/

noncomputable section
open Set Filter Complex
open scoped ContDiff Topology ComplexConjugate

namespace NonlinearBKNMorphism.Subfibrations.Calabi

set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 230000

variable {B V : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
    [IsScalarTower ℝ ℂ B] [NormedAddCommGroup V] [InnerProductSpace ℂ V]

open private along applied swap deriv_star velocity_eq from
  NonlinearBKNMorphism.Geometry.Subfibrations.CalabiChern

variable [FiniteDimensional ℂ V]

attribute [local instance] completeFiber

omit [IsScalarTower ℝ ℂ B]

/-- Evaluation of the (0,1) derivative in the conjugate direction. -/
def dbar (f : B → V) (x ξ : B) :=
  (2:ℂ)⁻¹ • (fderiv ℝ f x ξ + I • fderiv ℝ f x (I • ξ))

private theorem invertible {A : V →L[ℂ] V}
    (hp : ∀ u : V, u ≠ 0 → 0 < (inner ℂ (A u) u).re) : A.IsInvertible := by
  have hi : Function.Injective A.toLinearMap := by
    intro v w e
    change A v = A w at e
    by_contra hn
    have h := hp (v-w) (sub_ne_zero.mpr hn)
    rw [map_sub,e,sub_self,inner_zero_left,zero_re] at h
    exact (lt_irrefl _) h
  exact ⟨(LinearEquiv.ofBijective A.toLinearMap
    ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩).toContinuousLinearEquiv,rfl⟩

omit [FiniteDimensional ℂ V] in
private theorem dz_apply (M : B → V →L[ℂ] V) (x ξ : B) (v : V) :
    dz M x ξ v = (2:ℂ)⁻¹ • (fderiv ℝ M x ξ v - I • fderiv ℝ M x (I • ξ) v) := by
  simp only [dz,smul_apply,sub_apply]
  rw [← Complex.coe_smul,Complex.ofReal_inv,Complex.ofReal_ofNat]

omit [FiniteDimensional ℂ V] in
private theorem mixed_apply (M : B → V →L[ℂ] V) (x ξ : B) (v : V) :
    mixed M x ξ v = (4:ℂ)⁻¹ • (fderiv ℝ (fderiv ℝ M) x ξ ξ v +
      fderiv ℝ (fderiv ℝ M) x (I • ξ) (I • ξ) v) := by
  simp only [mixed,smul_apply,add_apply]
  rw [← Complex.coe_smul,Complex.ofReal_inv,Complex.ofReal_ofNat]

theorem coefficient_smooth (M : B → V →L[ℂ] V) (x : B) (h : ContDiffAt ℝ ∞ M x)
    (hp : ∀ u : V, u ≠ 0 → 0 < (inner ℂ (M x u) u).re) (ξ : B) (v : V) :
    ContDiffAt ℝ ∞ (fun y => coefficient M y ξ v) x := by
  have h₀ : ContDiffAt ℂ ∞ ContinuousLinearMap.inverse (M x) :=
    (invertible hp).contDiffAt_map_inverse
  let L := ContinuousLinearMap.restrictScalarsL ℂ V V ℝ ℝ
  have h₁ := L.contDiff.contDiffAt.comp x ((h₀.restrict_scalars ℝ).comp x h)
  have h₂ := h.fderiv_right (m := ∞) (by simp)
  have hd (u : B) : ContDiffAt ℝ ∞ (fun y => fderiv ℝ M y u v) x :=
    (L.contDiff.contDiffAt.comp x (h₂.clm_apply (contDiffAt_const (c := u)))).clm_apply
      (contDiffAt_const (c := v))
  have hd' : ContDiffAt ℝ ∞ (fun y => dz M y ξ v) x := by
    simp only [dz_apply]
    exact ((hd ξ).sub ((hd (I • ξ)).const_smul I)).const_smul _
  exact h₁.clm_apply hd'

private theorem differentiate (M : B → V →L[ℂ] V) (x : B) (h : ContDiffAt ℝ ∞ M x)
    (hp : ∀ᶠ y in 𝓝 x, ∀ u : V, u ≠ 0 → 0 < (inner ℂ (M y u) u).re)
    (ξ : B) (v : V) (a : B) :
    fderiv ℝ M x a (coefficient M x ξ v) +
      M x (fderiv ℝ (fun y => coefficient M y ξ v) x a) =
      (2:ℂ)⁻¹ • (fderiv ℝ (fderiv ℝ M) x a ξ v -
        I • fderiv ℝ (fderiv ℝ M) x a (I • ξ) v) := by
  have hC := (coefficient_smooth M x h hp.self_of_nhds ξ v).differentiableAt (by simp)
  have hl := applied (along (h.differentiableAt (by simp)) a) (along hC a)
  have hd := along ((h.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)) a
  have hd' (b : B) := applied (hd.clm_apply (hasDerivAt_const (0:ℝ) b))
    (hasDerivAt_const (0:ℝ) v)
  have hr := ((hd' ξ).sub ((hd' (I • ξ)).const_smul I)).const_smul (2:ℂ)⁻¹
  have ht : Tendsto (fun s : ℝ => x+s • a) (𝓝 0) (𝓝 x) := by
    simpa using (show Continuous (fun s : ℝ => x+s • a) by fun_prop).tendsto 0
  have he := hl.unique (hr.congr_of_eventuallyEq (by
    filter_upwards [ht.eventually hp] with s hs
    exact (velocity_eq M _ ξ hs v).trans (dz_apply M _ ξ v)))
  simpa using he

omit [FiniteDimensional ℂ V] in
private theorem simplify_section (u v w a b : V) :
    -((2:ℂ)⁻¹ • (((2:ℂ)⁻¹ • (u - I • v) - a) +
      I • ((2:ℂ)⁻¹ • (v - I • w) - b))) =
    (2:ℂ)⁻¹ • (a + I • b) - (4:ℂ)⁻¹ • (u + w) := by
  rw [smul_sub I,smul_comm I (2:ℂ)⁻¹,smul_sub I,smul_smul I I,I_mul_I,
    neg_one_smul]
  module

private theorem lowered (M : B → V →L[ℂ] V) (x : B) (h : ContDiffAt ℝ ∞ M x)
    (hp : ∀ᶠ y in 𝓝 x, ∀ u : V, u ≠ 0 → 0 < (inner ℂ (M y u) u).re)
    (ξ : B) (v : V) :
    M x (-dbar (fun y => coefficient M y ξ v) x ξ) =
      (2:ℂ)⁻¹ • (fderiv ℝ M x ξ (coefficient M x ξ v) +
        I • fderiv ℝ M x (I • ξ) (coefficient M x ξ v)) - mixed M x ξ v := by
  have h₁ := eq_sub_of_add_eq' (differentiate M x h hp ξ v ξ)
  have h₂ := eq_sub_of_add_eq' (differentiate M x h hp ξ v (I • ξ))
  have hs := h.isSymmSndFDerivAt (by simp [minSmoothness];infer_instance)
  rw [dbar,map_neg,map_smul,map_add,map_smul,h₁,h₂,hs (I • ξ) ξ,mixed_apply]
  exact simplify_section _ _ _ _ _

theorem curvature_eq (M : B → V →L[ℂ] V) (x : B) (h : ContDiffAt ℝ ∞ M x)
    (hp : ∀ᶠ z in 𝓝 x, star (M z) = M z ∧
      ∀ v : V, v ≠ 0 → 0 < (inner ℂ (M z v) v).re)
    (ξ : B) (v : V) :
    curvature M x ξ v =
      (inner ℂ (M x (-dbar (fun y => coefficient M y ξ v) x ξ)) v).re := by
  have ha := hp.mono fun _ hz => hz.1
  have hm := hp.mono fun _ hz => hz.2
  have hs := deriv_star M x (h.differentiableAt (by simp)) ha
  have hz : ((2:ℂ)⁻¹).im = 0 := by
    rw [← show (((2:ℝ)⁻¹:ℝ) : ℂ) = ((2:ℂ)⁻¹) by simp,ofReal_im]
  rw [lowered M x h hm,curvature,dz_apply]
  simp only [inner_sub_left,inner_smul_left,conj_I,inner_add_left,sub_re,
    swap (hs ξ) (coefficient M x ξ v) v,swap (hs (I • ξ)) (coefficient M x ξ v) v,
    conj_re,conj_im,map_inv₀,map_ofNat,add_re,mul_re,hz,neg_re,neg_im,I_re,I_im]
  ring

end NonlinearBKNMorphism.Subfibrations.Calabi

