import NonlinearBKNMorphism.Analysis.ChernLu.ChernGluing
import NonlinearBKNMorphism.Analysis.Schwarz.SuspensionSections

/-!
# The normal-frame calculation for the relative Schwarz estimates

In holomorphic frames whose Gram matrices have zero first jet at the
centre, the base and fibre contributions are second derivatives of the
metrics. Holomorphicity cancels the pure second derivatives of the
columns on the two real axes of each complex line.
-/

noncomputable section
namespace NonlinearBKNMorphism.ChernLu.Normal

open Complex Filter
open scoped Manifold Topology ContDiff

section Second
variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {x : E}

def dir (f : E → F) (X y : E) : F := fderiv ℝ f y X

def second (f : E → F) (x X : E) : F := dir (dir f X) X x

private theorem dir_diff {f : E → F} (hf : ContDiffAt ℝ 2 f x) (X : E) :
    DifferentiableAt ℝ (dir f X) x :=
  ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).clm_apply
    (differentiableAt_const _)

private theorem dir_add {f g : E → F} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (X : E) :
    dir (fun y => f y + g y) X x = dir f X x + dir g X x := by
  rw [dir, fderiv_fun_add hf hg]
  rfl

private theorem dir_germ {f g : E → F} (h : f =ᶠ[𝓝 x] g) (X : E) :
    dir f X x = dir g X x := by rw [dir, dir, h.fderiv_eq]

private theorem second_sum {ι : Type*} [Fintype ι] {f : ι → E → F}
    (h : ∀ i, ContDiffAt ℝ 2 (f i) x) (X : E) :
    second (fun y => ∑ i, f i y) x X = ∑ i, second (f i) x X := by
  have he : dir (fun y => ∑ i, f i y) X =ᶠ[𝓝 x] fun y => ∑ i, dir (f i) X y := by
    filter_upwards [eventually_all.mpr fun i => (h i).eventually (by simp)] with y hy
    simp only [dir, fderiv_fun_sum (fun i _ => (hy i).differentiableAt (by norm_num)),
      _root_.sum_apply]
  rw [second, dir_germ he]
  rw [dir, fderiv_fun_sum (fun i _ => dir_diff (h i) X), _root_.sum_apply]
  rfl

private theorem second_apply {A : E → F →L[ℝ] G} {f : E → F}
    (hA : ContDiffAt ℝ 2 A x) (hf : ContDiffAt ℝ 2 f x)
    (h₀ : fderiv ℝ A x = 0) (X : E) :
    second (fun y => A y (f y)) x X =
      A x (second f x X) + second A x X (f x) := by
  have he : dir (fun y => A y (f y)) X =ᶠ[𝓝 x]
      fun y => A y (dir f X y) + dir A X y (f y) := by
    filter_upwards [hA.eventually (by simp), hf.eventually (by simp)] with y hy hz
    rw [dir, fderiv_clm_apply (hy.differentiableAt (by norm_num)) (hz.differentiableAt (by norm_num))]
    rfl
  have ha := hA.differentiableAt (by norm_num)
  have hb := hf.differentiableAt (by norm_num)
  rw [second, dir_germ he, dir_add (ha.clm_apply (dir_diff hf X)) ((dir_diff hA X).clm_apply hb)]
  rw [dir, dir, fderiv_clm_apply ha (dir_diff hf X), fderiv_clm_apply (dir_diff hA X) hb]
  have hx : dir A X x = 0 := by simp [dir,h₀]
  simp only [h₀, hx, _root_.add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, _root_.zero_apply, zero_add, add_zero]
  rfl

private theorem second_comp {A : F → G} {f : E → F}
    (hA : ContDiffAt ℝ 2 A (f x)) (hf : ContDiffAt ℝ 2 f x)
    (h₀ : fderiv ℝ A (f x) = 0) (X : E) :
    second (A ∘ f) x X = second A (f x) (dir f X x) := by
  have he : dir (A ∘ f) X =ᶠ[𝓝 x]
      fun y => fderiv ℝ A (f y) (dir f X y) := by
    filter_upwards [hf.continuousAt.eventually (hA.eventually (by simp)),
      hf.eventually (by simp)] with y hy hz
    rw [dir, fderiv_comp _ (hy.differentiableAt (by norm_num)) (hz.differentiableAt (by norm_num))]
    rfl
  have ha := (hA.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hb := hf.differentiableAt (by norm_num)
  have h := ((ha.hasFDerivAt.comp x hb.hasFDerivAt).clm_apply (dir_diff hf X).hasFDerivAt)
  rw [second, dir_germ he, dir]
  have hd := DFunLike.congr_fun h.fderiv X
  simp only [Function.comp_apply, h₀, _root_.add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, _root_.zero_apply, zero_add] at hd
  rw [second, dir]
  have hd' := (ha.hasFDerivAt.clm_apply (hasFDerivAt_const (dir f X x) (f x))).fderiv
  simp only [ContinuousLinearMap.comp_zero, zero_add] at hd'
  exact hd.trans (DFunLike.congr_fun hd' _).symm

private theorem second_mul {u v : E → ℂ}
    (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x)
    (h₀ : fderiv ℝ u x = 0) (X : E) :
    second (fun y => u y * v y) x X =
      u x * second v x X + second u x X * v x := by
  have he : dir (fun y => u y * v y) X =ᶠ[𝓝 x]
      fun y => u y * dir v X y + v y * dir u X y := by
    filter_upwards [hu.eventually (by simp), hv.eventually (by simp)] with y hy hz
    rw [dir, fderiv_fun_mul (hy.differentiableAt (by norm_num)) (hz.differentiableAt (by norm_num))]
    rfl
  have ha := hu.differentiableAt (by norm_num)
  have hb := hv.differentiableAt (by norm_num)
  rw [second, dir_germ he, dir_add (f := fun y => u y * dir v X y) (g := fun y => v y * dir u X y)
    (ha.mul (dir_diff hv X)) (hb.mul (dir_diff hu X))]
  rw [dir, dir, fderiv_fun_mul ha (dir_diff hv X), fderiv_fun_mul hb (dir_diff hu X)]
  have hx : dir u X x = 0 := by simp [dir,h₀]
  simp only [h₀, hx, _root_.add_apply, _root_.smul_apply, smul_eq_mul,
    _root_.zero_apply, mul_zero, zero_mul, add_zero]
  rw [mul_comm (v x)]
  rfl

private theorem second_re {u : E → ℂ} (hu : ContDiffAt ℝ 2 u x) (X : E) :
    second (fun y => (u y).re) x X = (second u x X).re := by
  have he : dir (reCLM ∘ u) X =ᶠ[𝓝 x] reCLM ∘ dir u X := by
    filter_upwards [hu.eventually (by simp)] with y hy
    rw [dir, fderiv_comp _ reCLM.differentiableAt (hy.differentiableAt (by norm_num)), reCLM.fderiv]
    rfl
  change second (reCLM ∘ u) x X = _
  rw [second, dir_germ he, dir, fderiv_comp _ reCLM.differentiableAt (dir_diff hu X), reCLM.fderiv]
  rfl

end Second

section Complex
variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] {x : E}

private theorem second_inner {u v : E → V} (hu : ContDiffAt ℝ 2 u x)
    (hv : ContDiffAt ℝ 2 v x) (X : E) :
    second (fun z => inner ℂ (u z) (v z)) x X =
      inner ℂ (u x) (second v x X) + inner ℂ (second u x X) (v x) +
        2 * inner ℂ (dir u X x) (dir v X x) := by
  have he : dir (fun z => inner ℂ (u z) (v z)) X =ᶠ[𝓝 x]
      fun y => inner ℂ (u y) (dir v X y) + inner ℂ (dir u X y) (v y) := by
    filter_upwards [hu.eventually (by simp), hv.eventually (by simp)] with y hy hz
    exact fderiv_inner_apply ℂ (hy.differentiableAt (by norm_num))
      (hz.differentiableAt (by norm_num)) _
  have ha := hu.differentiableAt (by norm_num)
  have hb := hv.differentiableAt (by norm_num)
  rw [second, dir_germ he, dir_add (ha.inner ℂ (dir_diff hv X)) ((dir_diff hu X).inner ℂ hb)]
  rw [dir, dir, fderiv_inner_apply ℂ ha (dir_diff hv X), fderiv_inner_apply ℂ (dir_diff hu X) hb]
  unfold second dir
  ring

private theorem imag_dir {u : E → V} (hu : DifferentiableAt ℂ u x) (X : E) :
    dir u (I • X) x = I • dir u X x := by
  rw [dir, dir, hu.fderiv_restrictScalars ℝ]
  exact map_smul (fderiv ℂ u x) I X

private theorem hol_second {u : E → V} (hu : ContDiffAt ℂ 2 u x) (X : E) :
    second u x (I • X) = -second u x X := by
  have he (Z : E) : dir u Z =ᶠ[𝓝 x] fun y => fderiv ℂ u y Z := by
    filter_upwards [hu.eventually (by simp)] with y hy
    rw [dir, (hy.differentiableAt (by norm_num)).fderiv_restrictScalars ℝ]
    rfl
  have h : DifferentiableAt ℂ (dir u X) x :=
    (((hu.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).clm_apply
      (differentiableAt_const X)).congr_of_eventuallyEq (he X)
  have hi : dir u (I • X) =ᶠ[𝓝 x] fun y => I • dir u X y := by
    filter_upwards [hu.eventually (by simp)] with y hy
    exact imag_dir (hy.differentiableAt (by norm_num)) X
  rw [second, dir_germ hi, dir, fderiv_fun_const_smul (h.restrictScalars ℝ)]
  change I • dir (dir u X) (I • X) x = _
  rw [imag_dir h, smul_smul, I_mul_I, neg_one_smul]
  rfl

variable (G : V → V →L[ℝ] V) (u : E → V)

/-- The target Gram endomorphism is in a normal holomorphic frame. -/
structure NormalAt (y : V) : Prop where
  smooth : ContDiffAt ℝ 2 G y
  value : G y = ContinuousLinearMap.id ℝ V
  flat : fderiv ℝ G y = 0

private theorem weighted_inner {a b : E → V}
    (hG : NormalAt G (u x)) (hu : ContDiffAt ℂ 2 u x)
    (ha : ContDiffAt ℂ 2 a x) (hb : ContDiffAt ℂ 2 b x) (X : E) :
    second (fun z => inner ℂ (G (u z) (a z)) (b z)) x X =
      inner ℂ (a x) (second b x X) +
        inner ℂ (second a x X + second G (u x) (dir u X x) (a x)) (b x) +
        2 * inner ℂ (dir a X x) (dir b X x) := by
  have h := hG.smooth.comp x (hu.restrict_scalars ℝ)
  have h₀ : fderiv ℝ (G ∘ u) x = 0 := by
    rw [fderiv_comp _ (hG.smooth.differentiableAt (by norm_num))
      ((hu.restrict_scalars ℝ).differentiableAt (by norm_num)), hG.flat,
      ContinuousLinearMap.zero_comp]
  have hv : dir (fun z => (G ∘ u) z (a z)) X x = dir a X x := by
    rw [dir, fderiv_clm_apply (h.differentiableAt (by norm_num))
      ((ha.restrict_scalars ℝ).differentiableAt (by norm_num))]
    simp [h₀, hG.value, dir]
  change second (fun z => inner ℂ ((G ∘ u) z (a z)) (b z)) x X = _
  rw [second_inner (h.clm_apply (ha.restrict_scalars ℝ)) (hb.restrict_scalars ℝ),
    second_apply h (ha.restrict_scalars ℝ) h₀, second_comp hG.smooth (hu.restrict_scalars ℝ) hG.flat,
    hv, Function.comp_apply, hG.value]
  rfl

end Complex

section Entry

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] {x : E}
    {G : V → V →L[ℝ] V} {u a b : E → V} {H : E → ℂ}

/-- Signed bisectional curvature −2⟨F(r,rbar)b,b⟩ in a normal frame. -/
def fiberTerm (G : V → V →L[ℝ] V) (y r b : V) : ℝ :=
  ((inner ℂ (second G y r b) b).re + (inner ℂ (second G y (I • r) b) b).re) / 2

def plane (H : E → ℂ) (x X : E) : ℂ :=
  (second H x X + second H x (I • X)) / 2

def entry (H : E → ℂ) (G : V → V →L[ℝ] V) (u a b : E → V) (z : E) : ℝ :=
  (H z * inner ℂ (G (u z) (a z)) (b z)).re

private theorem entry_smooth (hH : ContDiffAt ℝ 2 H x) (hG : NormalAt G (u x))
    (hu : ContDiffAt ℂ 2 u x) (ha : ContDiffAt ℂ 2 a x) (hb : ContDiffAt ℂ 2 b x) :
    ContDiffAt ℝ 2 (entry H G u a b) x :=
  reCLM.contDiff.contDiffAt.comp x
    (hH.mul (ContDiffAt.inner ℂ ((hG.smooth.comp x (hu.restrict_scalars ℝ)).clm_apply
      (ha.restrict_scalars ℝ)) (hb.restrict_scalars ℝ)))

private theorem entry_second (hH : ContDiffAt ℝ 2 H x) (h₀ : fderiv ℝ H x = 0)
    (hG : NormalAt G (u x)) (hu : ContDiffAt ℂ 2 u x) (ha : ContDiffAt ℂ 2 a x)
    (hb : ContDiffAt ℂ 2 b x) (X : E) :
    second (entry H G u a b) x X =
      (H x * (inner ℂ (a x) (second b x X) +
        inner ℂ (second a x X + second G (u x) (dir u X x) (a x)) (b x) +
        2 * inner ℂ (dir a X x) (dir b X x)) +
        second H x X * inner ℂ (a x) (b x)).re := by
  have hz : ContDiffAt ℝ 2 (fun z => inner ℂ (G (u z) (a z)) (b z)) x :=
    ContDiffAt.inner ℂ ((hG.smooth.comp x (hu.restrict_scalars ℝ)).clm_apply
      (ha.restrict_scalars ℝ)) (hb.restrict_scalars ℝ)
  have he : ContDiffAt ℝ 2 (fun z => H z * inner ℂ (G (u z) (a z)) (b z)) x := hH.mul hz
  unfold entry
  rw [second_re he, second_mul hH hz h₀, weighted_inner G u hG hu ha hb, hG.value]
  rfl

private theorem entry_diag (hH : ContDiffAt ℝ 2 H x) (h₀ : fderiv ℝ H x = 0) (h₁ : H x = 1)
    (hG : NormalAt G (u x)) (hu : ContDiffAt ℂ 2 u x) (ha : ContDiffAt ℂ 2 a x) (X : E) :
    (second (entry H G u a a) x X + second (entry H G u a a) x (I • X)) / 2 =
      (plane H x X * inner ℂ (a x) (a x)).re +
      (2 * ‖dir a X x‖ ^ 2 + fiberTerm G (u x) (dir u X x) (a x)) := by
  have hv : inner ℂ (I • dir a X x) (I • dir a X x) = inner ℂ (dir a X x) (dir a X x) := by
    rw [inner_smul_left, inner_smul_right, conj_I, ← mul_assoc, neg_mul, I_mul_I, neg_neg, one_mul]
  have hnorm (z : V) : (inner ℂ z z).re = ‖z‖ ^ 2 := by
    simpa using (inner_self_eq_norm_sq (𝕜 := ℂ) z)
  simp only [entry_second hH h₀ hG hu ha ha, h₁, one_mul, hol_second ha,
    imag_dir (hu.differentiableAt (by norm_num)), imag_dir (ha.differentiableAt (by norm_num)),
    hv, inner_add_left, inner_neg_left, inner_neg_right, plane, fiberTerm,
    two_mul, add_re, neg_re, mul_re, hnorm, add_im, div_ofNat_re, div_ofNat_im]
  ring

end Entry

section Metric

variable {E V ι : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] {x : E}

/-- Normal local data for a holomorphic tensor. The cotangent Gram
entries are H and G is the tangent Gram endomorphism on the fibre. -/
structure Metric (ι : Type*) (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (x : E) where
  u : E → V
  a : ι → E → V
  H : ι → ι → E → ℂ
  G : V → V →L[ℝ] V
  hol : ContDiffAt ℂ 2 u x
  sectionHol : ∀ j, ContDiffAt ℂ 2 (a j) x
  smooth : ∀ j k, ContDiffAt ℝ 2 (H j k) x
  value : ∀ j, H j j x = 1
  orthogonal : ∀ j k, j ≠ k → H j k x = 0
  flat : ∀ j k, fderiv ℝ (H j k) x = 0
  normal : NormalAt G (u x)

namespace Metric
variable (m : Metric ι V x)

def size (z : E) : ℝ :=
  ∑ j, ∑ k, entry (m.H j k) m.G m.u (m.a j) (m.a k) z

theorem smooth_size : ContDiffAt ℝ 2 m.size x := by
  apply ContDiffAt.sum
  intro j _
  apply ContDiffAt.sum
  exact fun k _ => entry_smooth (m.smooth j k) m.normal m.hol (m.sectionHol j) (m.sectionHol k)

omit [Fintype ι] in
private theorem trace_entry (X : E) (j k : ι) [DecidableEq ι] :
    (second (entry (m.H j k) m.G m.u (m.a j) (m.a k)) x X +
      second (entry (m.H j k) m.G m.u (m.a j) (m.a k)) x (I • X)) / 2 =
      (plane (m.H j k) x X * inner ℂ (m.a j x) (m.a k x)).re +
      if j = k then
        2 * ‖dir (m.a j) X x‖ ^ 2 + fiberTerm m.G (m.u x) (dir m.u X x) (m.a j x) else 0 := by
  by_cases h : j = k
  · subst k
    rw [ite_eq_left rfl]
    exact entry_diag (m.smooth j j) (m.flat j j) (m.value j) m.normal m.hol (m.sectionHol j) X
  · simp only [h, ite_false, entry_second (m.smooth j k) (m.flat j k) m.normal m.hol
      (m.sectionHol j) (m.sectionHol k), m.orthogonal j k h, zero_mul, zero_add, add_zero,
      plane, mul_re, div_ofNat_re, div_ofNat_im, add_re, add_im]
    ring

theorem trace_size (X : E) :
    (second m.size x X + second m.size x (I • X)) / 2 =
    (∑ j, ∑ k, (plane (m.H j k) x X * inner ℂ (m.a j x) (m.a k x)).re) +
    (∑ j, (2 * ‖dir (m.a j) X x‖ ^ 2 + fiberTerm m.G (m.u x) (dir m.u X x) (m.a j x))) := by
  classical
  have hs (j k : ι) := entry_smooth (m.smooth j k) m.normal m.hol
    (m.sectionHol j) (m.sectionHol k)
  have hr (j : ι) : ContDiffAt ℝ 2 (fun z =>
      ∑ k, entry (m.H j k) m.G m.u (m.a j) (m.a k) z) x :=
    ContDiffAt.sum fun k _ => hs j k
  unfold size
  rw [second_sum hr, second_sum hr, ← Finset.sum_add_distrib, Finset.sum_div,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [second_sum (hs j), second_sum (hs j), ← Finset.sum_add_distrib, Finset.sum_div]
  simp only [trace_entry, Finset.sum_add_distrib, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]

end Metric
end Metric

section Atlas

open scoped ComplexConjugate

variable {E V ι M : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [TopologicalSpace M] [ChartedSpace E M]
    {x : E} (B : M → Module.Basis ι ℂ E)

local notation "center" => (fun p : M => chartAt E p p)

private theorem line_second {f : E → ℝ} (hf : ContDiffAt ℝ 2 f x) (X : E) :
    deriv (deriv (fun t : ℝ => f (x + t • X))) 0 = second f x X := by
  let l := fun t : ℝ => x + t • X
  have h (t : ℝ) : HasDerivAt l X t := by
    simpa [l] using ((hasDerivAt_id' t).smul_const X).const_add x
  have h0 : l 0 = x := by simp [l]
  have he : deriv (fun t : ℝ => f (l t)) =ᶠ[𝓝 0] dir f X ∘ l := by
    have ht : Tendsto l (𝓝 0) (𝓝 x) := h0 ▸ (h 0).continuousAt
    filter_upwards [ht.eventually (hf.eventually (by simp))] with t ht'
    exact ((ht'.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t (h t)).deriv
  have hd : DifferentiableAt ℝ (dir f X) (l 0) := h0.symm ▸ dir_diff hf X
  rw [he.deriv_eq, (hd.hasFDerivAt.comp_hasDerivAt 0 (h 0)).deriv, h0]
  rfl

/-- Change from the normal holomorphic coordinates to the unitary ones
at another point. The Gram identities are those of the two factors. -/
structure Realizes (m : Metric ι V x) (y : E) (v : ι → V) where
  L : ι → ι → ℂ
  R : V ≃ₗ[ℂ] V
  base : ∀ j k, m.H j k y = ∑ i, conj (L i j) * L i k
  target : ∀ a b, inner ℂ (m.G (m.u y) a) b = inner ℂ (R a) (R b)
  column : ∀ i, v i = ∑ j, L i j • R (m.a j y)

theorem Realizes.size {m : Metric ι V x} {y : E} {v : ι → V} (h : Realizes m y v) :
    ∑ i, ‖v i‖ ^ 2 = m.size y := by
  have hnorm (z : V) : ‖z‖ ^ 2 = (inner ℂ z z).re := by
    simpa using (inner_self_eq_norm_sq (𝕜 := ℂ) z).symm
  have he (i : ι) : ‖v i‖ ^ 2 =
      ∑ j, ∑ k, (conj (h.L i j) * (h.L i k *
        inner ℂ (h.R (m.a j y)) (h.R (m.a k y)))).re := by
    rw [hnorm, h.column, sum_inner]
    simp only [inner_sum, inner_smul_left, inner_smul_right, re_sum, mul_assoc, mul_comm]
  simp only [Metric.size, entry, h.base, h.target, he, Finset.sum_mul, re_sum, mul_assoc]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

/-- A local normal representation of the holomorphic differential.
The value and transition laws only compare the individual columns. -/
structure Atlas (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℂ V] where
  localMetric : ∀ p : M, Metric ι V (center p)
  columns : ∀ p i, dir (localMetric p).u (B p i) (center p) = (localMetric p).a i (center p)
  transition : ∀ p : M, ∀ᶠ y in 𝓝 (center p), Nonempty (Realizes (localMetric p) y
    (fun i => (localMetric ((chartAt E p).symm y)).a i (center ((chartAt E p).symm y))))

namespace Atlas

variable {B} (a : Atlas B V)

def v (p : M) (j : ι) := (a.localMetric p).a j (center p)

theorem local_norm (p : M) :
    Schwarz.energy a.v ∘ (chartAt E p).symm =ᶠ[𝓝 (center p)] (a.localMetric p).size := by
  filter_upwards [a.transition p] with y hy
  exact hy.some.size

def cotangent (p : M) (j k : ι) : ℂ :=
  ∑ i, plane ((a.localMetric p).H j k) (center p) (B p i)

def fiber (p : M) : V → V → ℝ :=
  fiberTerm (a.localMetric p).G ((a.localMetric p).u (center p))

def base (p : M) : ℝ :=
  ∑ j, (inner ℂ (a.v p j) (∑ k, a.cotangent p j k • a.v p k)).re

def grad (p : M) : ℝ :=
  ∑ i, ∑ j, ‖dir ((a.localMetric p).a j) (B p i) (center p)‖ ^ 2

theorem grad_nonneg (p : M) : 0 ≤ a.grad p :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

private theorem trace_base (p : M) : (∑ i, ∑ j, ∑ k,
    (plane ((a.localMetric p).H j k) (center p) (B p i) *
      inner ℂ (a.v p j) (a.v p k)).re) = a.base p := by
  simp only [base, cotangent, inner_sum, inner_smul_right, Finset.sum_mul, re_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

/-- Chern–Lu formula with the cotangent and fibre curvature in normal
holomorphic frames. Neither a connection nor a Laplacian is prescribed. -/
theorem laplacian (p : M) :
    Schwarz.laplacian B (Schwarz.energy a.v) p =
      2 * a.grad p + a.base p + ∑ i, ∑ j, a.fiber p (a.v p i) (a.v p j) := by
  let m := a.localMetric p
  have hd (X : E) :
      deriv (deriv (Schwarz.energy a.v ∘ Schwarz.chartLine p X)) 0 = second m.size (center p) X := by
    have h : Tendsto (fun t : ℝ => center p + t • X) (𝓝 0) (𝓝 (center p)) := by
      simpa using (show Continuous (fun t : ℝ => center p + t • X) by fun_prop).tendsto 0
    exact ((a.local_norm p).comp_tendsto h).deriv.deriv_eq.trans (line_second m.smooth_size X)
  rw [Schwarz.laplacian, Fintype.sum_prod_type, Finset.sum_div]
  have he (i : ι) :
      (∑ j, deriv (deriv (Schwarz.energy a.v ∘ Schwarz.axis B p (i,j))) 0) / 2 =
      (second m.size (center p) (B p i) + second m.size (center p) (I • B p i)) / 2 := by
    simp only [Fintype.sum_bool, Schwarz.axis, Bool.false_eq_true, ite_false, ite_true, hd]
    ring
  simp only [he, Metric.trace_size, m, a.columns, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [← a.trace_base]
  unfold v grad fiber
  ring

variable [IsManifold 𝓘(ℝ,E) 2 M]

theorem smooth_energy : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) 2 (Schwarz.energy a.v) := by
  intro p
  have hc : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) 2 (chartAt E p) p :=
    contMDiffOn_chart.contMDiffAt ((chartAt E p).open_source.mem_nhds (mem_chart_source E p))
  have hg := ((a.localMetric p).smooth_size.congr_of_eventuallyEq (a.local_norm p)).contMDiffAt
  apply (hg.comp p hc).congr_of_eventuallyEq
  filter_upwards [(chartAt E p).open_source.mem_nhds (mem_chart_source E p)] with q hq
  simp [Function.comp_def, (chartAt E p).left_inv hq]

end Atlas

end Atlas

namespace Atlas

variable {E V ι M : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    [TopologicalSpace M] [ChartedSpace E M] {B : M → Module.Basis ι ℂ E}
    (a : Atlas B V) {μ κ : ℝ}

theorem base_bound (h : ∀ p, Frame.LowerBound (a.cotangent p) μ) (p : M) :
    μ * Schwarz.energy a.v p ≤ a.base p :=
  Frame.tensor_lower_bound (stdOrthonormalBasis ℂ V) (h p) (a.v p)

omit [FiniteDimensional ℂ V] in
theorem identity : Schwarz.ChernLu B a.v a.grad a.base (fun p r b => -a.fiber p r b / 2) := by
  intro p
  rw [a.laplacian]
  simp only [← Finset.sum_div, Finset.sum_neg_distrib]
  ring

variable [IsManifold 𝓘(ℝ,E) 2 M]

/-- Theorem 3.19. The curvature bounds are on the two metric factors,
and no differential inequality on the section is assumed. -/
theorem schwarz (hM : CompactSpace M ∨ Schwarz.OmoriYau B)
    (hm : 0 ≤ μ) (hb : ∀ p, Frame.LowerBound (a.cotangent p) (-μ))
    (hk : 0 < κ) (hc : ∀ p r b, κ * ‖r‖ ^ 2 * ‖b‖ ^ 2 ≤ a.fiber p r b) :
    Schwarz.TraceAndForm a.v (κ⁻¹ * μ) ∧ (μ = 0 → ∀ p i, a.v p i = 0) :=
  Schwarz.relativeYauSchwarz B a.v hM a.smooth_energy a.identity a.grad_nonneg hm
    (a.base_bound hb) hk (fun p r b => (hc p r b).trans_eq (by ring))

/-- Corollary 3.22. For Kähler target curvature it suffices to test
the bound on holomorphic sectional curvature. -/
theorem flat (hM : CompactSpace M) (T : M → Schwarz.KahlerTensor V)
    (hT : ∀ p r b, a.fiber p r b = 2 * (T p).K r b)
    (hm : 0 ≤ μ) (hb : ∀ p, Frame.LowerBound (a.cotangent p) μ)
    (hk : 0 ≤ κ) (hc : ∀ p r, κ * ‖r‖ ^ 4 ≤ (T p).K r r)
    (hpos : 0 < μ + κ) : ∀ p i, a.v p i = 0 := by
  have h : Schwarz.ChernLu B a.v a.grad a.base (fun p r b => -(T p).K r b) := by
    have he : (fun p r b => -a.fiber p r b / 2) = (fun p r b => -(T p).K r b) := by
      funext p r b
      rw [hT]
      ring
    exact he ▸ a.identity
  exact Schwarz.flatOfCurvature B a.v T hM a.smooth_energy h a.grad_nonneg hm
    (a.base_bound hb) hk hc hpos

end Atlas

end NonlinearBKNMorphism.ChernLu.Normal
