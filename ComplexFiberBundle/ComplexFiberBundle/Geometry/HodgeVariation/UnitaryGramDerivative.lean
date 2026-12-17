import ComplexFiberBundle.Geometry.HodgeVariation.LineCurvatureOperators

noncomputable section
open Filter Complex
open scoped ComplexConjugate Topology InnerProductSpace ContDiff Matrix
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing

namespace ComplexFiberBundle.Geometry.HodgeVariation.LineCurvature

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

local notation "𝒜" => ℂ → E →L[ℂ] E
local notation "⟪" a ", " b "⟫" => inner ℂ a b

/-- Coefficients in a smooth unitary frame in the real direction v. -/
def nabla (A : 𝒜) (v : ℂ) (s : ℂ → E) (x : ℂ) : E :=
  fderiv ℝ s x v + A x (s x)

def unitaryAt (A : 𝒜) (x : ℂ) : Prop :=
  ∀ v w : E, ⟪A x v,w⟫ + ⟪v,A x w⟫ = 0

variable {x : ℂ} {s t : ℂ → E} {A B : ℂ → E →L[ℂ] E}

theorem unitary_inner (ha : unitaryAt A x)
    (ds : DifferentiableAt ℝ s x) (dt : DifferentiableAt ℝ t x) (v : ℂ) :
    fderiv ℝ (fun y => ⟪s y,t y⟫) x v =
      ⟪nabla A v s x,t x⟫ + ⟪s x,nabla A v t x⟫ := by
  rw [(ds.hasFDerivAt.inner ℂ dt.hasFDerivAt).fderiv]
  change ⟪s x,fderiv ℝ t x v⟫ + ⟪fderiv ℝ s x v,t x⟫ = _
  simp only [nabla,inner_add_left,inner_add_right]
  linear_combination -(ha (s x) (t x))

def holAt (A B : 𝒜) (s : ℂ → E) (x : ℂ) : Prop :=
  nabla B I s x = I • nabla A 1 s x

def d10 (f : ℂ → ℂ) (x : ℂ) :=
  (2:ℂ)⁻¹ * (fderiv ℝ f x 1 - I * fderiv ℝ f x I)

theorem gram_d10 (ha : unitaryAt A x) (hb : unitaryAt B x)
    (ds : DifferentiableAt ℝ s x) (dt : DifferentiableAt ℝ t x)
    (hs : holAt A B s x) (ht : holAt A B t x) :
    d10 (fun y => ⟪s y,t y⟫) x = ⟪s x,nabla A 1 t x⟫ := by
  unfold holAt at *
  rw [d10,unitary_inner ha ds dt,unitary_inner hb ds dt,hs,ht,
    inner_smul_right,inner_smul_left,conj_I]
  linear_combination ((⟪nabla A 1 s x,t x⟫ - ⟪s x,nabla A 1 t x⟫)/2) * I_sq

theorem gram_delBar (ha : unitaryAt A x) (hb : unitaryAt B x)
    (ds : DifferentiableAt ℝ s x) (dt : DifferentiableAt ℝ t x)
    (hs : holAt A B s x) (ht : holAt A B t x) :
    delBar (fun y => ⟪s y,t y⟫) x = ⟪nabla A 1 s x,t x⟫ := by
  unfold holAt at *
  rw [delBar,unitary_inner ha ds dt,unitary_inner hb ds dt,hs,ht,
    inner_smul_right,inner_smul_left,conj_I]
  linear_combination ((⟪s x,nabla A 1 t x⟫ - ⟪nabla A 1 s x,t x⟫)/2) * I_sq

def CurvatureAt (A B : 𝒜) (P Q : E →L[ℂ] E) (t : ℂ → E) (x : ℂ) : Prop :=
  nabla A 1 (nabla B I t) x - nabla B I (nabla A 1 t) x =
    (2 * I) • (P (Q (t x)) - Q (P (t x)))

theorem radial_ricci {P Q : E →L[ℂ] E}
    (ht : ∀ᶠ y in 𝓝 x, holAt A B t y) (dt : DifferentiableAt ℝ (nabla A 1 t) x)
    (hc : CurvatureAt A B P Q t x) :
    nabla A 1 (nabla A 1 t) x + I • nabla B I (nabla A 1 t) x =
      (2:ℂ) • (P (Q (t x)) - Q (P (t x))) := by
  have e : nabla A 1 (nabla B I t) x = I • nabla A 1 (nabla A 1 t) x := by
    have h : nabla B I t =ᶠ[𝓝 x] I • nabla A 1 t := ht
    change fderiv ℝ (nabla B I t) x 1 + A x (nabla B I t x) =
      I • (fderiv ℝ (nabla A 1 t) x 1 + A x (nabla A 1 t x))
    rw [h.fderiv_eq,h.self_of_nhds,(dt.hasFDerivAt.const_smul I).fderiv,
      Pi.smul_apply,smul_apply,map_smul,smul_add]
  unfold CurvatureAt at hc
  rw [e] at hc
  have h := congrArg (fun v => (-I) • v) hc
  rwa [smul_sub,smul_smul,neg_mul,I_mul_I,neg_neg,one_smul,neg_smul,sub_neg_eq_add,
    smul_smul,show -I * (2 * I) = 2 by linear_combination -2 * I_sq] at h

theorem gram_ricci {P Q : E →L[ℂ] E} (ha : unitaryAt A x) (hb : unitaryAt B x)
    (ds : DifferentiableAt ℝ s x) (dt : DifferentiableAt ℝ (nabla A 1 t) x)
    (hs : holAt A B s x) (ht : ∀ᶠ y in 𝓝 x, holAt A B t y)
    (hc : CurvatureAt A B P Q t x) :
    delBar (fun y => ⟪s y,nabla A 1 t y⟫) x =
      ⟪nabla A 1 s x,nabla A 1 t x⟫ + ⟪s x,P (Q (t x)) - Q (P (t x))⟫ := by
  have e := congrArg (fun w => ⟪s x,w⟫) (radial_ricci ht dt hc)
  simp only [inner_add_right,inner_smul_right] at e
  unfold holAt at hs
  rw [delBar,unitary_inner ha ds dt,unitary_inner hb ds dt,hs,inner_smul_left,conj_I]
  linear_combination e/2 - (⟪nabla A 1 s x,nabla A 1 t x⟫/2)*I_sq

end ComplexFiberBundle.Geometry.HodgeVariation.LineCurvature