import NonlinearBKNMorphism.Geometry.HarmonicMetrics.SiuTraceDifferentiation

noncomputable section
open Set Filter
open scoped Matrix Matrix.Norms.Frobenius Topology ContDiff
namespace ComplexFiberBundle.Geometry.HarmonicMetrics.Siu

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ} {E : Type*}

local notation "Mat" => Matrix (Fin n) (Fin n) ℂ


variable [NormedAddCommGroup E] [NormedSpace ℝ E]


local instance matrixTopologySC : TopologicalSpace Mat :=
  (inferInstance : NormedAddCommGroup Mat).toUniformSpace.toTopologicalSpace
local instance matrixModuleSC : Module ℝ Mat :=
  (inferInstance : NormedSpace ℝ Mat).toModule



variable {B : E → E →L[ℝ] Matrix (Fin n) (Fin n) ℂ} {x : E}
  {f g : E → Matrix (Fin n) (Fin n) ℂ}


/-- The logarithmic derivative B obeys the Maurer–Cartan identity. -/
def FlatAt (B : E → E →L[ℝ] Mat) (x : E) : Prop :=
  ∀ u v, fderiv ℝ B x u v - fderiv ℝ B x v u = -br (B x u) (B x v)

theorem D_sub (B : E → E →L[ℝ] Mat) (u : E) (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) :
    D B u (fun y => f y - g y) x = D B u f x - D B u g x := by
  simp only [D,fderiv_fun_sub hf hg,sub_apply,br_sub',smul_sub]
  abel

theorem D_twice (hB : DifferentiableAt ℝ B x) (hf : ContDiffAt ℝ ∞ f x) (u v : E) :
    D B u (D B v f) x =
    fderiv ℝ (fderiv ℝ f) x u v +
    (1/2:ℝ) • (br (fderiv ℝ B x u v) (f x) + br (B x v) (fderiv ℝ f x u))
    + (1/2:ℝ) • (br (B x u) (fderiv ℝ f x v) +
    (1/2:ℝ) • br (B x u) (br (B x v) (f x))) := by
  have hv : DifferentiableAt ℝ (fun y => B y v) x :=
    hB.clm_apply (differentiableAt_const _)
  have hd := hf.differentiableAt (by simp)
  have h₂ : ContDiffAt ℝ ∞ (fderiv ℝ f) x := hf.fderiv_right (by simp)
  have h₂' := h₂.differentiableAt (by simp)
  have h₁ : DifferentiableAt ℝ (fun y => fderiv ℝ f y v) x :=
    h₂'.clm_apply (differentiableAt_const _)
  unfold D
  rw [fderiv_fun_add h₁ ((bracket_diff hv hd).fun_const_smul (1/2:ℝ)),
    fderiv_fun_const_smul (bracket_diff hv hd),add_apply,smul_apply,derivative_br hv hd,
    derivative_apply h₂',derivative_apply hB,br_add',br_smul']

theorem D_curvature (hB : DifferentiableAt ℝ B x) (hmc : FlatAt B x)
    (hf : ContDiffAt ℝ ∞ f x) (u v : E) :
    D B u (D B v f) x - D B v (D B u f) x =
    (-(1/4:ℝ)) • br (br (B x u) (B x v)) (f x) := by
  have h1 : br (fderiv ℝ B x u v) (f x) =
      -br (br (B x u) (B x v)) (f x) + br (fderiv ℝ B x v u) (f x) := by
    rw [← sub_eq_iff_eq_add,← br_sub,hmc u v,br_neg]
  have h2 := sub_eq_iff_eq_add.mp (jacobi (B x u) (B x v) (f x))
  rw [D_twice hB hf,D_twice hB hf,(hf.isSymmSndFDerivAt (by simp)).eq u v,h1,h2]
  module

theorem V_as_difference (J : E →L[ℝ] E) (hB : ContDiffAt ℝ ∞ B x) (u v w : E) :
    V J B x u v w =
    D B u (D B v (rot J B w)) x - D B u (D B w (rot J B v)) x := by
  have he (a b : E) : D B u (fun y => U J B y a b) x = D B u (D B a (rot J B b)) x := by
    have h' : ContDiffAt ℝ 1 B x := hB.of_le (by simp)
    have h : (fun y => U J B y a b) =ᶠ[𝓝 x] D B a (rot J B b) :=
      (h'.eventually (by simp)).mono fun _ hy => U_eq J (hy.differentiableAt (by simp)) a b
    unfold D at *
    rw [h.fderiv_eq,h.self_of_nhds]
  unfold V T
  rw [D_sub B u ((U_smooth J hB v w).differentiableAt (by simp))
    ((U_smooth J hB w v).differentiableAt (by simp)),he,he]

theorem V_cyclic (J : E →L[ℝ] E) (hB : ContDiffAt ℝ ∞ B x) (hmc : FlatAt B x)
    (u v w : E) :
    V J B x u v w + V J B x v w u + V J B x w u v =
    cyclicCurv (B x) (fun i => B x (J i)) u v w := by
  have hw (i : E) : ContDiffAt ℝ ∞ (rot J B i) x := hB.clm_apply contDiffAt_const
  have h (i j k : E) := D_curvature (hB.differentiableAt (by simp)) hmc (hw k) i j
  unfold cyclicCurv
  rw [smul_add,smul_add]
  change _ = (-(1/4:ℝ)) • br (br (B x u) (B x v)) (rot J B w x)
    + (-(1/4:ℝ)) • br (br (B x v) (B x w)) (rot J B u x)
    + (-(1/4:ℝ)) • br (br (B x w) (B x u)) (rot J B v x)
  rw [← h,← h,← h]
  simp only [V_as_difference J hB]
  abel


theorem U_symmetric (hmc : FlatAt B x) (u v : E) :
    fderiv ℝ B x u v + (1/2:ℝ) • br (B x u) (B x v) =
    fderiv ℝ B x v u + (1/2:ℝ) • br (B x v) (B x u) := by
  rw [sub_eq_iff_eq_add.mp (hmc u v),br_flip (B x u) (B x v)]
  module

theorem T_JJ (J : E →L[ℝ] E) (hJ : ∀ u, J (J u) = -u) (hmc : FlatAt B x)
    (u v : E) : T J B x (J u) (J v) = T J B x u v := by
  simp only [T,U,hJ,map_neg,br_neg',smul_neg]
  rw [← neg_add,← neg_add,U_symmetric hmc (J u) v,U_symmetric hmc (J v) u]
  abel

theorem T_J (J : E →L[ℝ] E) (hJ : ∀ u, J (J u) = -u) (hmc : FlatAt B x)
    (u v : E) : T J B x (J u) v = -T J B x u (J v) := by
  have h := T_JJ J hJ hmc (J u) v
  rw [hJ,← neg_one_smul ℝ u,T_smul,neg_one_smul] at h
  exact h.symm

/-- Local Siu identity in two arbitrary complex directions. In a harmonic
trace, the first product has zero double sum, while the last two squares
are squares of skew-adjoint matrices. -/
theorem siuIdentity (J : E →L[ℝ] E) (hJ : ∀ u, J (J u) = -u)
    (hB : ContDiffAt ℝ ∞ B x) (hmc : FlatAt B x) (u v : E) :
    dC J B x u (J u) v (J v) =
    let A := br (B x u) (B x v) - br (B x (J u)) (B x (J v))
    let P := br (B x u) (B x (J v)) + br (B x (J u)) (B x v)
    2 * (pair (T J B x u (J u)) (T J B x v (J v)) -
      pair (T J B x u v) (T J B x u v) -
      pair (T J B x u (J v)) (T J B x u (J v))) + (pair A A + pair P P) / 2 := by
  let W := fun i => B x (J i)
  have hV (a b c : E) : V J B x a c b = -V J B x a b c := by
    rw [V_as_difference J hB,V_as_difference J hB,neg_sub]
  have h := alternating_variation W (U J B x) (T J B x) (V J B x)
    (cyclicCurv (B x) W) (fun _ _ => rfl) (T_flip J B x) hV (V_cyclic J hB hmc)
    u (J u) v (J v)
  have hW (a : E) : W (J a) = -B x a := by simp [W,hJ]
  have hs := curvature_squares (B x) W u (J u) v (J v) rfl (hW u) rfl (hW v)
  rw [T_JJ J hJ hmc,T_J J hJ hmc u v,pair_neg'] at h
  unfold dC
  simp only [derivative_C J hB]
  change triVariation W (U J B x) (T J B x) (V J B x) u (J u) v (J v) -
    triVariation W (U J B x) (T J B x) (V J B x) (J u) u v (J v) +
    triVariation W (U J B x) (T J B x) (V J B x) v u (J u) (J v) -
    triVariation W (U J B x) (T J B x) (V J B x) (J v) u (J u) v = _
  linarith only [h,hs]

end ComplexFiberBundle.Geometry.HarmonicMetrics.Siu
end
