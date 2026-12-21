import NonlinearBKNMorphism.Geometry.HarmonicMetrics.SiuTraceAlgebra
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Normed.Module.FiniteDimension

noncomputable section
open Set Filter
open scoped Matrix Matrix.Norms.Frobenius Topology ContDiff
namespace ComplexFiberBundle.Geometry.HarmonicMetrics.Siu

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ} {E : Type*}

local notation "Mat" => Matrix (Fin n) (Fin n) ℂ


variable [NormedAddCommGroup E] [NormedSpace ℝ E]

local instance matrixTopology : TopologicalSpace Mat :=
  (inferInstance : NormedAddCommGroup Mat).toUniformSpace.toTopologicalSpace
local instance matrixModule : Module ℝ Mat :=
  (inferInstance : NormedSpace ℝ Mat).toModule


/-- Covariant derivative with connection B/2 in a flat trivialization. -/
def D (B : E → E →L[ℝ] Mat) (u : E) (f : E → Mat) (x : E) :=
  fderiv ℝ f x u + (1/2:ℝ) • br (B x u) (f x)

def rot (J : E →L[ℝ] E) (B : E → E →L[ℝ] Mat) (v x : E) := B x (J v)

def U (J : E →L[ℝ] E) (B : E → E →L[ℝ] Mat) (x u v : E) :=
  fderiv ℝ B x u (J v) + (1/2:ℝ) • br (B x u) (B x (J v))

def T (J : E →L[ℝ] E) (B : E → E →L[ℝ] Mat) (x u v : E) :=
  U J B x u v - U J B x v u

def V (J : E →L[ℝ] E) (B : E → E →L[ℝ] Mat) (x u v w : E) :=
  D B u (fun y => T J B y v w) x

/-- The real three-form tr(W ∧ dᴰW), where W is the pullback of B by J. -/
def C (J : E →L[ℝ] E) (B : E → E →L[ℝ] Mat) (x u v w : E) :=
  pair (B x (J u)) (T J B x v w) + pair (B x (J v)) (T J B x w u) +
    pair (B x (J w)) (T J B x u v)

def dC (J : E →L[ℝ] E) (B : E → E →L[ℝ] Mat) (x u v w z : E) :=
  fderiv ℝ (fun y => C J B y v w z) x u - fderiv ℝ (fun y => C J B y u w z) x v +
  fderiv ℝ (fun y => C J B y u v z) x w - fderiv ℝ (fun y => C J B y u v w) x z

theorem T_flip (J : E →L[ℝ] E) (B : E → E →L[ℝ] Mat) (x u v : E) :
    T J B x v u = -T J B x u v := by simp [T]

theorem T_add (J : E →L[ℝ] E) (B : E → E →L[ℝ] Mat) (x u v w : E) :
    T J B x (u+v) w = T J B x u w + T J B x v w := by
  simp only [T,U,map_add,add_apply,br_add,br_add',smul_add]
  abel

theorem T_smul (J : E →L[ℝ] E) (B : E → E →L[ℝ] Mat) (x : E) (r : ℝ) (u v : E) :
    T J B x (r • u) v = r • T J B x u v := by
  simp only [T,U,map_smul,smul_apply,br_smul,br_smul',smul_sub,smul_add,
    smul_comm (1/2:ℝ) r]

theorem C_cyclic (J : E →L[ℝ] E) (B : E → E →L[ℝ] Mat) (x u v w : E) :
    C J B x u v w = C J B x v w u := by unfold C; ring

theorem C_flip (J : E →L[ℝ] E) (B : E → E →L[ℝ] Mat) (x u v w : E) :
    C J B x u v w = -C J B x u w v := by
  unfold C
  rw [T_flip J B x v w,T_flip J B x w u,T_flip J B x u v]
  simp only [pair_neg']
  ring

theorem C_add (J : E →L[ℝ] E) (B : E → E →L[ℝ] Mat) (x u v w z : E) :
    C J B x (u+v) w z = C J B x u w z + C J B x v w z := by
  unfold C
  rw [T_flip J B x (u+v) z,T_flip J B x u z,T_flip J B x v z]
  simp only [map_add,T_add,pair_add,pair_neg',pair_add']
  ring

theorem C_smul (J : E →L[ℝ] E) (B : E → E →L[ℝ] Mat) (x : E) (r : ℝ) (u v w : E) :
    C J B x (r • u) v w = r * C J B x u v w := by
  unfold C
  rw [T_flip J B x (r • u) w,T_flip J B x u w]
  simp only [map_smul,T_smul,pair_smul,pair_neg',pair_smul']
  ring

variable {B : E → E →L[ℝ] Matrix (Fin n) (Fin n) ℂ} {x : E} {f g : E → Matrix (Fin n) (Fin n) ℂ}

private def tR : Mat →L[ℝ] ℝ :=
  Complex.reCLM.comp (Matrix.traceLinearMap (Fin n) ℝ ℂ).toContinuousLinearMap

theorem U_smooth (J : E →L[ℝ] E) (hB : ContDiffAt ℝ ∞ B x) (u v : E) :
    ContDiffAt ℝ ∞ (fun y => U J B y u v) x := by
  unfold U br
  exact (((hB.fderiv_right (by simp) : ContDiffAt ℝ ∞ (fderiv ℝ B) x).clm_apply
    contDiffAt_const).clm_apply contDiffAt_const).add ((contDiffAt_const (c := (1/2 : ℝ))).smul
      (((hB.clm_apply contDiffAt_const).mul (hB.clm_apply contDiffAt_const)).sub
        ((hB.clm_apply contDiffAt_const).mul (hB.clm_apply contDiffAt_const))))

theorem T_smooth (J : E →L[ℝ] E) (hB : ContDiffAt ℝ ∞ B x) (u v : E) :
    ContDiffAt ℝ ∞ (fun y => T J B y u v) x :=
  (U_smooth J hB u v).sub (U_smooth J hB v u)

theorem C_smooth (J : E →L[ℝ] E) (hB : ContDiffAt ℝ ∞ B x) (u v w : E) :
    ContDiffAt ℝ ∞ (fun y => C J B y u v w) x := by
  have hp (a b c : E) : ContDiffAt ℝ ∞
      (fun y => pair (B y (J a)) (T J B y b c)) x :=
    (tR (n := n)).contDiff.contDiffAt.comp x
      ((hB.clm_apply (contDiffAt_const (c := J a))).mul (T_smooth J hB b c))
  exact ((hp u v w).add (hp v w u)).add (hp w u v)


theorem derivative_apply (hB : DifferentiableAt ℝ B x) (u v : E) :
    fderiv ℝ (fun y => B y v) x u = fderiv ℝ B x u v := by
  let L := ContinuousLinearMap.apply ℝ Mat v
  exact congrArg (fun A : E →L[ℝ] Mat => A u)
    ((L.hasFDerivAt.comp x hB.hasFDerivAt).fderiv)

theorem bracket_diff (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    DifferentiableAt ℝ (fun y => br (f y) (g y)) x :=
  (hf.mul hg).sub (hg.mul hf)

theorem derivative_br (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (u : E) :
    fderiv ℝ (fun y => br (f y) (g y)) x u =
    br (fderiv ℝ f x u) (g x) + br (f x) (fderiv ℝ g x u) := by
  unfold br
  rw [fderiv_fun_sub (hf.fun_mul hg) (hg.fun_mul hf),fderiv_fun_mul' hf hg,
    fderiv_fun_mul' hg hf]
  change f x * fderiv ℝ g x u + fderiv ℝ f x u * g x -
    (g x * fderiv ℝ f x u + fderiv ℝ g x u * f x) = _
  abel

theorem pair_diff (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    DifferentiableAt ℝ (fun y => pair (f y) (g y)) x :=
  (tR (n := n)).differentiableAt.comp x (hf.mul hg)

theorem derivative_pair (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (B : E → E →L[ℝ] Mat) (u : E) :
    fderiv ℝ (fun y => pair (f y) (g y)) x u =
    pair (D B u f x) (g x) + pair (f x) (D B u g x) := by
  have h : fderiv ℝ (fun y => pair (f y) (g y)) x u =
      pair (f x) (fderiv ℝ g x u) + pair (fderiv ℝ f x u) (g x) := by
    have h' := congrArg (fun A : E →L[ℝ] ℝ => A u)
      ((tR (n := n)).hasFDerivAt.comp x (hf.hasFDerivAt.mul' hg.hasFDerivAt)).fderiv
    exact h'.trans (map_add (tR (n := n)) (f x * fderiv ℝ g x u) (fderiv ℝ f x u * g x))
  rw [h,D,D,pair_add,pair_add',pair_smul,pair_smul',← pair_br _ (B x u),br_flip (B x u) (f x),
    pair_neg]
  ring

theorem U_eq (J : E →L[ℝ] E) (hB : DifferentiableAt ℝ B x) (u v : E) :
    U J B x u v = D B u (rot J B v) x := by
  unfold U D rot
  rw [derivative_apply hB]

theorem derivative_C (J : E →L[ℝ] E) (hB : ContDiffAt ℝ ∞ B x) (u v w z : E) :
    fderiv ℝ (fun y => C J B y v w z) x u =
      triVariation (fun i => B x (J i)) (U J B x) (T J B x) (V J B x) u v w z := by
  have hbd := hB.differentiableAt (by simp)
  have hw (i : E) : DifferentiableAt ℝ (fun y => B y (J i)) x :=
    hbd.clm_apply (differentiableAt_const _)
  have ht (i j : E) : DifferentiableAt ℝ (fun y => T J B y i j) x :=
    (T_smooth J hB i j).differentiableAt (by simp)
  have h (i j k : E) := pair_diff (hw i) (ht j k)
  unfold C triVariation
  rw [fderiv_fun_add ((h v w z).fun_add (h w z v)) (h z v w),
      fderiv_fun_add (h v w z) (h w z v),add_apply,add_apply,
      derivative_pair (hw v) (ht w z) B,derivative_pair (hw w) (ht z v) B,
      derivative_pair (hw z) (ht v w) B]
  simp only [U_eq J hbd,V]
  rfl

end ComplexFiberBundle.Geometry.HarmonicMetrics.Siu
end
