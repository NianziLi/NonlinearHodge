import NonlinearBKNMorphism.Geometry.HarmonicMetric.ChernMetricChange

/-!
# Tensor powers of a Hermitian holomorphic line

The transition functions and squared frame lengths are raised to
the same integral power. The Levi form of the log length scales
linearly, and any other metric on this power changes its Chern
form by an exact form.
-/

noncomputable section
namespace NonlinearBKNMorphism.Bochner.Line

open Complex Filter Topology Coupling.Global Subfibrations
open scoped Manifold ContDiff

variable {B M : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
    [IsScalarTower ℝ ℂ B] [TopologicalSpace M] [ChartedSpace B M]

omit [IsScalarTower ℝ ℂ B] in
theorem Regular.mul {f g : M → ℂ} {x : M}
    (hf : Regular (B := B) f x) (hg : Regular (B := B) g x) :
    Regular (B := B) (f * g) x := by
  have hm : ContDiff ℝ ∞ (fun p : ℂ × ℂ => p.1 * p.2) :=
    contDiff_fst.mul contDiff_snd
  refine ⟨hm.contMDiff.contMDiffAt.comp x (hf.1.prodMk_space hg.1),?_⟩
  have eq (v : B) : D B ℂ (f * g) x v =
      f x * D B ℂ g x v + g x * D B ℂ f x v :=
    DFunLike.congr_fun (((hf.1.mdifferentiableAt (by simp)).hasMFDerivAt.mul
      (hg.1.mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv) v
  intro v
  rw [eq,eq,hf.2,hg.2]
  ring

omit [IsScalarTower ℝ ℂ B] in
theorem Regular.pow {f : M → ℂ} {x : M} (hf : Regular (B := B) f x) (n : ℕ) :
    Regular (B := B) (f ^ n) x := by
  induction n with
  | zero =>
    rw [pow_zero]
    refine ⟨contMDiffAt_const,?_⟩
    intro v
    have h (b : B) : D B ℂ (1 : M → ℂ) x b = 0 :=
      DFunLike.congr_fun (mfderiv_const (I := 𝓘(ℝ,B)) (I' := 𝓘(ℝ,ℂ))
        (x := x) (c := (1:ℂ))) b
    rw [h,h,mul_zero]
  | succ n ih =>
    rw [pow_succ]
    exact ih.mul hf

namespace Atlas

variable (L : Atlas B M)

/-- The n-fold tensor power with its induced metric. -/
def tensorPower (n : ℕ) : Atlas B M where
  U := L.U
  opened := L.opened
  center := L.center
  g i j := L.g i j ^ n
  reg i j s hi hj := (L.reg i j s hi hj).pow n
  diag i s hi := by rw [Pi.pow_apply,L.diag _ _ hi,one_pow]
  cocycle i j k s hi hj hk := by
    rw [Pi.pow_apply,Pi.pow_apply,Pi.pow_apply,← mul_pow,L.cocycle _ _ _ _ hi hj hk]
  h i := L.h i ^ n
  pos i s hi := by rw [Pi.pow_apply]; exact pow_pos (L.pos _ _ hi) _
  smooth i s hi := by
    induction n with
    | zero => rw [pow_zero]; exact contMDiffAt_const
    | succ n ih => rw [pow_succ]; exact ih.mul (L.smooth i s hi)
  metric i j s hi hj := by
    rw [Pi.pow_apply,Pi.pow_apply,Pi.pow_apply,L.metric _ _ _ hi hj,mul_pow,norm_pow,
      ← pow_mul,← pow_mul,mul_comm 2 n]

private theorem levi_multiple {f : B → ℝ} {x : B} (hf : ContDiffAt ℝ ∞ f x) (a : ℝ) :
    levi (a • f) x = a • levi f x := by
  have h : fderiv ℝ (a • f) =ᶠ[𝓝 x] a • fderiv ℝ f := by
    filter_upwards [(hf.of_le (m := 1) (by simp)).eventually (by simp)] with y hy
    exact fderiv_const_smul (hy.differentiableAt one_ne_zero) a
  have h' := (hf.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  apply two_ext
  intro v w
  have hd : ContDiffAt ℝ ∞ (a • f) x := hf.const_smul a
  rw [levi_apply hd,h.fderiv_eq]
  erw [fderiv_const_smul h',
    ContinuousAlternatingMap.smul_apply,levi_apply hf]
  simp only [smul_apply,smul_sub]

variable [FiniteDimensional ℂ B] [IsManifold 𝓘(ℂ,B) 1 M]

theorem c₁_tensorPower (n : ℕ) : (L.tensorPower n).c₁ = (n : ℝ) • L.c₁ := by
  funext s
  have h : (L.tensorPower n).weightChart s s = (n : ℝ) • L.weightChart s s := by
    funext y
    change Real.log (L.h s ((chartAt B s).symm y) ^ n) =
      (n : ℝ) * Real.log (L.h s ((chartAt B s).symm y))
    rw [Real.log_pow]
  have hs := mem_chart_source B s
  have hu : (chartAt B s).symm (chartAt B s s) ∈ L.U s := by
    rw [(chartAt B s).left_inv hs]
    exact L.center _
  rw [c₁,Pi.smul_apply,c₁,h,levi_multiple (L.chart_log _ ((chartAt B s).map_source hs) hu),
    smul_comm]
  rfl

theorem c₁_power_exact (n : ℕ) (K : Atlas B M)
    (hU : K.U = L.U)
    (hg : ∀ i j x, x ∈ L.U i → x ∈ L.U j → K.g i j x = L.g i j x ^ n) :
    ExactTwo (K.c₁ - (n : ℝ) • L.c₁) := by
  rw [← L.c₁_tensorPower n]
  let A : Atlas B M := {
    L.tensorPower n with
    h := K.h
    pos := fun i x hx => K.pos i x (by rw [hU]; exact hx)
    smooth := fun i x hx => K.smooth i x (by rw [hU]; exact hx)
    metric := by
      intro i j x hi hj
      change x ∈ L.U i at hi
      change x ∈ L.U j at hj
      rw [K.metric i j x (by rwa [hU]) (by rwa [hU]),hg i j x hi hj]
      rfl }
  exact A.c₁_metric_exact (L.tensorPower n) rfl rfl

end Atlas
end NonlinearBKNMorphism.Bochner.Line
