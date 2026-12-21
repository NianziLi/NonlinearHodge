module
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.Abel

public noncomputable section
open Filter Complex
open scoped Topology RealInnerProductSpace

namespace NonlinearBKNMorphism.ChernLu

variable {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W]

local instance : InnerProductSpace ℝ W := InnerProductSpace.rclikeToReal ℂ W

/-- A real coordinate component of a complex unitary connection in a
unitary frame. The scalar and metric laws are needed only near x. -/
structure UnitaryAt (A : E → W →L[ℝ] W) (x : E) : Prop where
  deriv : DifferentiableAt ℝ A x
  complex : ∀ a, A x (I • a) = I • A x a
  skew : ∀ᶠ y in 𝓝 x, ∀ a b, ⟪A y a, b⟫ + ⟪a, A y b⟫ = 0

/-- Covariant derivative along a constant coordinate vector. -/
def cov (A : E → W →L[ℝ] W) (v : E) (f : E → W) (x : E) : W :=
  fderiv ℝ f x v + A x (f x)

/-- R(X,Y) = ∂X B − ∂Y A + [A,B] for constant vector fields. -/
def curv (A B : E → W →L[ℝ] W) (v w x : E) (a : W) : W :=
  fderiv ℝ B x v a - fderiv ℝ A x w a + A x (B x a) - B x (A x a)

variable {A B : E → W →L[ℝ] W} {v w x : E} {f g : E → W}

private theorem cov_jet (hf : ContDiffAt ℝ 2 f x) (hA : DifferentiableAt ℝ A x) (v : E) :
    HasFDerivAt (cov A v f) (((fderiv ℝ (fderiv ℝ f) x).flip v) +
      (A x ∘L fderiv ℝ f x + (fderiv ℝ A x).flip (f x))) x := by
  have h := ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num))
  have hv := h.hasFDerivAt.clm_apply (hasFDerivAt_const v x)
  unfold cov
  simpa using hv.fun_add (hA.hasFDerivAt.clm_apply
    (hf.differentiableAt (by norm_num)).hasFDerivAt)

theorem cov_commutator (hf : ContDiffAt ℝ 2 f x) (hA : DifferentiableAt ℝ A x)
    (hB : DifferentiableAt ℝ B x) (v w : E) :
    cov A v (cov B w f) x - cov B w (cov A v f) x = curv A B v w x (f x) := by
  unfold cov
  rw [show (fun y => fderiv ℝ f y w + B y (f y)) = cov B w f from rfl,
    show (fun y => fderiv ℝ f y v + A y (f y)) = cov A v f from rfl,
    (cov_jet hf hB w).fderiv, (cov_jet hf hA v).fderiv]
  have h := hf.isSymmSndFDerivAt (by simp) v w
  simp only [curv, ContinuousLinearMap.flip_apply, add_apply,
    ContinuousLinearMap.comp_apply, map_add, h]
  abel

private theorem line_deriv {t : ℝ} (hf : DifferentiableAt ℝ f (x + t • v)) :
    HasDerivAt (fun s : ℝ => f (x + s • v)) (fderiv ℝ f (x + t • v) v) t := by
  have h := ((hasDerivAt_id' t).smul_const v).const_add x
  rw [one_smul] at h
  exact hf.hasFDerivAt.comp_hasDerivAt t h

private theorem inner_deriv {t : ℝ} (hf : DifferentiableAt ℝ f (x + t • v))
    (hg : DifferentiableAt ℝ g (x + t • v))
    (hA : ∀ a b, ⟪A (x + t • v) a, b⟫ + ⟪a, A (x + t • v) b⟫ = 0) :
    HasDerivAt (fun s : ℝ => ⟪f (x + s • v), g (x + s • v)⟫)
      (⟪cov A v f (x + t • v), g (x + t • v)⟫ +
        ⟪f (x + t • v), cov A v g (x + t • v)⟫) t := by
  convert HasDerivAt.inner ℝ (line_deriv hf) (line_deriv hg) using 1
  simp only [cov, inner_add_left, inner_add_right]
  linarith only [hA (f (x + t • v)) (g (x + t • v))]

def secondNorm (f : E → W) (x v : E) : ℝ :=
  deriv (deriv (fun t : ℝ => ‖f (x + t • v)‖ ^ 2)) 0

theorem secondNorm_cov (hf : ContDiffAt ℝ 2 f x) (hA : UnitaryAt A x) (v : E) :
    secondNorm f x v = 2 * (⟪cov A v (cov A v f) x, f x⟫ + ‖cov A v f x‖ ^ 2) := by
  have line : Tendsto (fun s : ℝ => x + s • v) (𝓝 0) (𝓝 x) := by
    simpa using (show Continuous (fun s : ℝ => x + s • v) by fun_prop).tendsto 0
  have hd : deriv (fun t : ℝ => ‖f (x + t • v)‖ ^ 2) =ᶠ[𝓝 0]
      fun t => 2 * ⟪cov A v f (x + t • v), f (x + t • v)⟫ := by
    filter_upwards [line.eventually (hf.eventually (by simp)), line.eventually hA.skew]
      with t hft hAt
    have ht : DifferentiableAt ℝ f (x + t • v) := hft.differentiableAt (by norm_num)
    have h := (inner_deriv ht ht hAt).deriv
    simpa only [real_inner_self_eq_norm_sq, real_inner_comm (cov A v f (x + t • v)),
      two_mul] using h
  have h := inner_deriv (x := x) (v := v) (t := 0) (f := cov A v f) (g := f) (A := A)
    (by simpa using (cov_jet hf hA.deriv v).differentiableAt)
    (by simpa using hf.differentiableAt (by norm_num)) (by simpa using hA.skew.self_of_nhds)
  rw [secondNorm, hd.deriv_eq]
  simpa [real_inner_self_eq_norm_sq] using (h.const_mul 2).deriv

theorem holomorphic_trace (hf : ContDiffAt ℝ 2 f x) (hA : UnitaryAt A x)
    (hB : UnitaryAt B x) (hCR : cov B w f =ᶠ[𝓝 x] I • cov A v f) :
    cov A v (cov A v f) x + cov B w (cov B w f) x = (-I) • curv A B v w x (f x) := by
  have aux {C : E → W →L[ℝ] W} (hC : UnitaryAt C x) (u : E) :
      cov C u (cov B w f) x = I • cov C u (cov A v f) x := by
    change fderiv ℝ (cov B w f) x u + C x (cov B w f x) = _
    rw [hCR.fderiv_eq, hCR.self_of_nhds, fderiv_const_smul_field]
    simp only [Pi.smul_apply, smul_apply, hC.complex]
    rw [← smul_add]
    rfl
  rw [← cov_commutator hf hA.deriv hB.deriv, aux hA v, aux hB w]
  simp [smul_sub, smul_smul]

/-- The pointwise Bochner formula for one complex coordinate direction.
For ω = i/2 dz ∧ dż, the real-plane curvature contributes −i R(X,JX). -/
theorem bochner_plane (hf : ContDiffAt ℝ 2 f x) (hA : UnitaryAt A x)
    (hB : UnitaryAt B x) (hCR : cov B w f =ᶠ[𝓝 x] I • cov A v f) :
    (secondNorm f x w + secondNorm f x v) / 2 =
      2 * ‖cov A v f x‖ ^ 2 + ⟪(-I) • curv A B v w x (f x), f x⟫ := by
  rw [secondNorm_cov hf hB, secondNorm_cov hf hA, ← holomorphic_trace hf hA hB hCR,
    inner_add_left, show ‖cov B w f x‖ = ‖cov A v f x‖ by
      rw [hCR.self_of_nhds, Pi.smul_apply, norm_smul, norm_I, one_mul]]
  ring

end NonlinearBKNMorphism.ChernLu
