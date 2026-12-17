import ComplexFiberBundle.Geometry.ComplexBundles.VectorBundleDolbeaultLift
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

noncomputable section

open Filter TopologicalSpace
open Complex (I)
open scoped Topology ContDiff ComplexConjugate BigOperators
open NzLean.ComplexGeometry.BundleLift
open NonlinearHodge.PaperGeometry.SimpsonReduction (plus minus)

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000

namespace NzLean.RelativelyKahlerFibrations.NormSquare417

/-!
Li–Sheng, arXiv 2602.13838v3, §4, Example 4.17, ex:chern_conn,
source line 1666.

We use the vector bundle atlas and connection of Example 2.17.
A smooth positive Hermitian matrix in each holomorphic frame describes
the metric. The first matrix index denotes the unbarred input.

The two Wirtinger derivatives are projections of the real Fréchet
derivative. Alternating the mixed coefficient on two real tangent
vectors implements the wedge convention of the paper. We compute the
curvature from the exterior derivative and commutator of the connection.

The parent is Example 4.17. The arbitrary curve-family moduli spaces and
nonabelian Hodge comparison needed for Theorem 1.16 = 6.32 remain
separate from this calculation.
-/

section RealCalculus

variable {U W Z : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

abbrev Reg (f : U → W) (x : U) := ContDiffAt ℝ ∞ f x

def dr (f : U → W) (a x : U) : W := fderiv ℝ f x a

private theorem diff {f : U → W} {x : U} (h : Reg f x) :
    DifferentiableAt ℝ f x := h.differentiableAt (by simp)

private theorem cc (x : U) (w : W) : Reg (fun _ : U => w) x :=
  contDiffAt_const

private theorem cfst (p : U × W) : Reg (@Prod.fst U W) p :=
  (ContinuousLinearMap.fst ℝ U W).contDiff.contDiffAt

private theorem csnd (p : U × W) : Reg (@Prod.snd U W) p :=
  (ContinuousLinearMap.snd ℝ U W).contDiff.contDiffAt

private theorem cbase (f : U → Z) {x : U} (hf : Reg f x) (w : W) :
    Reg (fun p : U × W => f p.1) (x,w) := by
  change ContDiffAt ℝ ∞ (f ∘ (@Prod.fst U W)) (x,w)
  exact ContDiffAt.comp (x,w) hf (cfst (x,w))

private theorem cpost (L : W →L[ℝ] Z) {f : U → W} {x : U}
    (hf : Reg f x) : Reg (fun t => L (f t)) x := by
  change ContDiffAt ℝ ∞ (⇑L ∘ f) x
  exact ContDiffAt.comp x L.contDiff.contDiffAt hf

private theorem cgerm {f g : U → W} {x : U} (e : f =ᶠ[𝓝 x] g)
    (h : Reg g x) : Reg f x := by
  first
  | exact h.congr_of_eventuallyEq e
  | exact h.congr_of_eventuallyEq e.symm

private theorem germAround {f g : U → W} {x : U} (e : f =ᶠ[𝓝 x] g) :
    ∀ᶠ y in 𝓝 x, f =ᶠ[𝓝 y] g := by
  have he : {y | f y = g y} ∈ 𝓝 x := e
  obtain ⟨s, hs, ho, hx⟩ := mem_nhds_iff.mp he
  filter_upwards [ho.mem_nhds hx] with y hy
  show {z | f z = g z} ∈ 𝓝 y
  exact Filter.mem_of_superset (ho.mem_nhds hy) hs

private theorem dgerm {f g : U → W} {x : U} (e : f =ᶠ[𝓝 x] g) (a : U) :
    dr f a x = dr g a x := by
  unfold dr
  rw [e.fderiv_eq]

private theorem dconst (w : W) (a x : U) : dr (fun _ : U => w) a x = 0 := by
  simp [dr]

private theorem dpost (L : W →L[ℝ] Z) {f : U → W} {x : U}
    (hf : DifferentiableAt ℝ f x) (a : U) :
    dr (fun y => L (f y)) a x = L (dr f a x) := by
  exact DFunLike.congr_fun (L.hasFDerivAt.comp x hf.hasFDerivAt).fderiv a

private theorem dcomp {f : W → Z} {g : U → W} {x : U}
    (hf : DifferentiableAt ℝ f (g x)) (hg : DifferentiableAt ℝ g x) (a : U) :
    dr (fun y => f (g y)) a x = dr f (dr g a x) (g x) := by
  exact DFunLike.congr_fun (hf.hasFDerivAt.comp x hg.hasFDerivAt).fderiv a

private theorem dadd {f g : U → W} {x : U}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (a : U) :
    dr (fun y => f y + g y) a x = dr f a x + dr g a x := by
  exact DFunLike.congr_fun (hf.hasFDerivAt.add hg.hasFDerivAt).fderiv a

private theorem dsub {f g : U → W} {x : U}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (a : U) :
    dr (fun y => f y - g y) a x = dr f a x - dr g a x := by
  exact DFunLike.congr_fun (hf.hasFDerivAt.sub hg.hasFDerivAt).fderiv a

private theorem dapp {f : U → W →L[ℝ] Z} {g : U → W} {x : U}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (a : U) :
    dr (fun y => f y (g y)) a x = dr f a x (g x) + f x (dr g a x) := by
  have e := DFunLike.congr_fun (hf.hasFDerivAt.clm_apply hg.hasFDerivAt).fderiv a
  first
  | exact e
  | exact e.trans (add_comm _ _)

private theorem cderiv {f : U → W} {x : U} (h : Reg f x) :
    Reg (fderiv ℝ f) x := h.fderiv_right (by simp)

private theorem cdr {f : U → W} {x : U} (h : Reg f x) (a : U) :
    Reg (dr f a) x := by
  change ContDiffAt ℝ ∞ (fun y => fderiv ℝ f y a) x
  exact (cderiv h).clm_apply (cc x a)

private theorem ddeval {f : U → W} {x : U} (h : Reg f x) (a b : U) :
    dr (dr f a) b x = dr (fderiv ℝ f) b x a := by
  change dr (fun y => fderiv ℝ f y a) b x = _
  rw [dapp (diff (cderiv h)) (diff (cc x a)), dconst, map_zero, add_zero]

private theorem ddsym {f : U → W} {x : U} (h : Reg f x) (a b : U) :
    dr (dr f a) b x = dr (dr f b) a x := by
  rw [ddeval h, ddeval h]
  have hs := h.isSymmSndFDerivAt (by
    first
    | exact WithTop.coe_le_coe.mpr (le_top : (2 : ENat) ≤ ⊤)
    | norm_num)
  exact hs b a

private theorem dfst (p a : U × W) : dr (@Prod.fst U W) a p = a.1 := by
  have hd : HasFDerivAt (@Prod.fst U W) (ContinuousLinearMap.fst ℝ U W) p :=
    (ContinuousLinearMap.fst ℝ U W).hasFDerivAt
  exact DFunLike.congr_fun hd.fderiv a

private theorem dsnd (p a : U × W) : dr (@Prod.snd U W) a p = a.2 := by
  have hd : HasFDerivAt (@Prod.snd U W) (ContinuousLinearMap.snd ℝ U W) p :=
    (ContinuousLinearMap.snd ℝ U W).hasFDerivAt
  exact DFunLike.congr_fun hd.fderiv a

private theorem dbase (p : U × W) {f : U → Z}
    (hf : DifferentiableAt ℝ f p.1) (a : U × W) :
    dr (fun y : U × W => f y.1) a p = dr f a.1 p.1 := by
  rw [dcomp (g := @Prod.fst U W) (x := p) hf (diff (cfst p)), dfst]

private theorem csum {ι : Type} (s : Finset ι) (f : ι → U → W) (x : U)
    (h : ∀ i ∈ s, Reg (f i) x) : Reg (fun t => ∑ i ∈ s, f i t) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact contDiffAt_const
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add
      (ih (fun j hj => h j (Finset.mem_insert.mpr (Or.inr hj))))

end RealCalculus

section Wirtinger

variable {U W : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedSpace ℂ U] [IsScalarTower ℝ ℂ U]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedSpace ℂ W] [IsScalarTower ℝ ℂ W]

private theorem realAct (r : ℝ) (w : W) : (r : ℂ) • w = r • w := by
  have h : r • (1 : ℂ) = (r : ℂ) := by
    rw [Algebra.smul_def, mul_one] <;> rfl
  rw [← h, smul_assoc, one_smul]

private theorem commReal (c : ℂ) (r : ℝ) (w : W) :
    c • r • w = r • c • w := by
  rw [← realAct r w, ← realAct r (c • w), smul_comm c (r : ℂ)]

private theorem splitScalar (c : ℂ) (w : W) :
    c • w = c.re • w + c.im • I • w := by
  calc
    c • w = ((c.re : ℂ) + (c.im : ℂ) * I) • w := by rw [Complex.re_add_im]
    _ = _ := by rw [add_smul, mul_smul, realAct, realAct]

private theorem iSquared (w : W) : I • I • w = -w := by
  rw [smul_smul, Complex.I_mul_I, neg_one_smul]

private theorem iHalf (w : W) :
    I • (1 / 2 : ℂ) • w = (1 / 2 : ℂ) • I • w :=
  smul_comm _ _ _

private theorem conjTwo : conj (2 : ℂ) = 2 := by
  have e : (2 : ℂ) = 1 + 1 := by norm_num
  rw [e, map_add, map_one]

private def scaleR (c : ℂ) : W →L[ℝ] W where
  toFun w := c • w
  map_add' := smul_add c
  map_smul' r w := commReal c r w
  cont := continuous_const.smul continuous_id

private theorem cscale (c : ℂ) {f : U → W} {x : U} (hf : Reg f x) :
    Reg (fun y => c • f y) x :=
  cpost (scaleR (W := W) c) hf

private theorem dscale (c : ℂ) {f : U → W} {x : U}
    (hf : DifferentiableAt ℝ f x) (a : U) :
    dr (fun y => c • f y) a x = c • dr f a x :=
  dpost (scaleR (W := W) c) hf a

/-- The complex-linear projection of the real differential. -/
def pp (f : U → W) (a x : U) : W :=
  (1 / 2 : ℂ) • (dr f a x - I • dr f (I • a) x)

/-- The conjugate-linear projection of the real differential. -/
def qq (f : U → W) (a x : U) : W :=
  (1 / 2 : ℂ) • (dr f a x + I • dr f (I • a) x)

private theorem pgerm {f g : U → W} {x : U} (e : f =ᶠ[𝓝 x] g) (a : U) :
    pp f a x = pp g a x := by
  unfold pp
  rw [dgerm e, dgerm e]

private theorem qgerm {f g : U → W} {x : U} (e : f =ᶠ[𝓝 x] g) (a : U) :
    qq f a x = qq g a x := by
  unfold qq
  rw [dgerm e, dgerm e]

private theorem cp {f : U → W} {x : U} (h : Reg f x) (a : U) :
    Reg (pp f a) x := by
  have hd : Reg (fun y => dr f a y - I • dr f (I • a) y) x :=
    (cdr h a).sub (cscale I (cdr h (I • a)))
  exact cscale (1 / 2) hd

private theorem cq {f : U → W} {x : U} (h : Reg f x) (a : U) :
    Reg (qq f a) x := by
  have hd : Reg (fun y => dr f a y + I • dr f (I • a) y) x :=
    (cdr h a).add (cscale I (cdr h (I • a)))
  exact cscale (1 / 2) hd

private theorem dsplit (f : U → W) (a x : U) :
    dr f a x = pp f a x + qq f a x := by
  unfold pp qq
  rw [← smul_add]
  have e : dr f a x - I • dr f (I • a) x +
      (dr f a x + I • dr f (I • a) x) = dr f a x + dr f a x := by abel
  rw [e, ← two_smul ℂ (dr f a x), smul_smul]
  norm_num

private theorem pconst (w : W) (a x : U) : pp (fun _ : U => w) a x = 0 := by
  simp [pp, dconst]

private theorem qconst (w : W) (a x : U) : qq (fun _ : U => w) a x = 0 := by
  simp [qq, dconst]

private theorem pzero (f : U → W) (x : U) : pp f 0 x = 0 := by
  simp [pp, dr]

private theorem qzero (f : U → W) (x : U) : qq f 0 x = 0 := by
  simp [qq, dr]

private theorem padd (f : U → W) (a b x : U) :
    pp f (a + b) x = pp f a x + pp f b x := by
  simp only [pp, dr, smul_add, map_add, smul_sub] <;> abel

private theorem qadd (f : U → W) (a b x : U) :
    qq f (a + b) x = qq f a x + qq f b x := by
  simp only [qq, dr, smul_add, map_add] <;> abel

private theorem piAct (f : U → W) (a x : U) :
    pp f (I • a) x = I • pp f a x := by
  unfold pp dr
  rw [iHalf]
  apply congrArg (fun w : W => (1 / 2 : ℂ) • w)
  simp only [iSquared, map_neg, smul_neg, smul_sub] <;> abel

private theorem qiAct (f : U → W) (a x : U) :
    qq f (I • a) x = -(I • qq f a x) := by
  unfold qq dr
  rw [iHalf, ← smul_neg]
  apply congrArg (fun w : W => (1 / 2 : ℂ) • w)
  simp only [iSquared, map_neg, smul_neg, smul_add] <;> abel

private theorem prAct (f : U → W) (r : ℝ) (a x : U) :
    pp f (r • a) x = r • pp f a x := by
  unfold pp dr
  rw [commReal I r a, map_smul, map_smul, commReal I r,
    ← smul_sub, commReal (1 / 2 : ℂ) r]

private theorem qrAct (f : U → W) (r : ℝ) (a x : U) :
    qq f (r • a) x = r • qq f a x := by
  unfold qq dr
  rw [commReal I r a, map_smul, map_smul, commReal I r,
    ← smul_add, commReal (1 / 2 : ℂ) r]

private theorem pscalar (f : U → W) (c : ℂ) (a x : U) :
    pp f (c • a) x = c • pp f a x := by
  rw [splitScalar c a, padd, prAct, prAct, piAct, splitScalar c (pp f a x)]

private theorem qscalar (f : U → W) (c : ℂ) (a x : U) :
    qq f (c • a) x = conj c • qq f a x := by
  rw [splitScalar c a, qadd, qrAct, qrAct, qiAct, splitScalar (conj c) (qq f a x)]
  simp only [Complex.conj_re, Complex.conj_im, neg_smul, smul_neg]

private theorem qsum {f g : U → W} {x : U} (hf : Reg f x) (hg : Reg g x)
    (a : U) : qq (fun y => f y + g y) a x = qq f a x + qq g a x := by
  unfold qq
  rw [dadd (diff hf) (diff hg), dadd (diff hf) (diff hg)]
  simp only [smul_add] <;> abel

private theorem qscale (c : ℂ) {f : U → W} {x : U} (hf : Reg f x) (a : U) :
    qq (fun y => c • f y) a x = c • qq f a x := by
  unfold qq
  rw [dscale c (diff hf), dscale c (diff hf), smul_comm I c,
    ← smul_add, smul_comm (1 / 2 : ℂ) c]

private theorem dp {f : U → W} {x : U} (h : Reg f x) (a b : U) :
    dr (pp f a) b x = (1 / 2 : ℂ) •
      (dr (dr f a) b x - I • dr (dr f (I • a)) b x) := by
  have h₁ := cdr h a
  have h₂ := cdr h (I • a)
  have hd : Reg (fun y => dr f a y - I • dr f (I • a) y) x :=
    h₁.sub (cscale I h₂)
  unfold pp
  rw [dscale (1 / 2) (diff hd) b, dsub (diff h₁) (diff (cscale I h₂)) b,
    dscale I (diff h₂) b]

private theorem dq {f : U → W} {x : U} (h : Reg f x) (a b : U) :
    dr (qq f a) b x = (1 / 2 : ℂ) •
      (dr (dr f a) b x + I • dr (dr f (I • a)) b x) := by
  have h₁ := cdr h a
  have h₂ := cdr h (I • a)
  have hd : Reg (fun y => dr f a y + I • dr f (I • a) y) x :=
    h₁.add (cscale I h₂)
  unfold qq
  rw [dscale (1 / 2) (diff hd) b, dadd (diff h₁) (diff (cscale I h₂)) b,
    dscale I (diff h₂) b]

theorem exchange {f : U → W} {x : U} (h : Reg f x) (a b : U) :
    pp (qq f b) a x = qq (pp f a) b x := by
  change (1 / 2 : ℂ) • (dr (qq f b) a x - I • dr (qq f b) (I • a) x) =
    (1 / 2 : ℂ) • (dr (pp f a) b x + I • dr (pp f a) (I • b) x)
  rw [dq h, dq h, dp h, dp h, ddsym h b a, ddsym h (I • b) a,
    ddsym h b (I • a), ddsym h (I • b) (I • a)]
  simp only [smul_sub, smul_add, iHalf, smul_neg] <;> abel

private theorem ppcomm {f : U → W} {x : U} (h : Reg f x) (a b : U) :
    pp (pp f a) b x = pp (pp f b) a x := by
  change (1 / 2 : ℂ) • (dr (pp f a) b x - I • dr (pp f a) (I • b) x) =
    (1 / 2 : ℂ) • (dr (pp f b) a x - I • dr (pp f b) (I • a) x)
  rw [dp h, dp h, dp h, dp h, ddsym h a b, ddsym h (I • a) b,
    ddsym h a (I • b), ddsym h (I • a) (I • b)]
  simp only [smul_sub, smul_add, iHalf, smul_neg] <;> abel

private theorem qqcomm {f : U → W} {x : U} (h : Reg f x) (a b : U) :
    qq (qq f a) b x = qq (qq f b) a x := by
  change (1 / 2 : ℂ) • (dr (qq f a) b x + I • dr (qq f a) (I • b) x) =
    (1 / 2 : ℂ) • (dr (qq f b) a x + I • dr (qq f b) (I • a) x)
  rw [dq h, dq h, dq h, dq h, ddsym h a b, ddsym h (I • a) b,
    ddsym h a (I • b), ddsym h (I • a) (I • b)]
  simp only [smul_add, iHalf, smul_neg] <;> abel

private theorem realDiff {f : U → W} {x : U} (h : DifferentiableAt ℂ f x) :
    DifferentiableAt ℝ f x := (h.hasFDerivAt.restrictScalars ℝ).differentiableAt

private theorem dhol {f : U → W} {x : U} (h : DifferentiableAt ℂ f x) (a : U) :
    dr f a x = fderiv ℂ f x a := by
  exact DFunLike.congr_fun (h.hasFDerivAt.restrictScalars ℝ).fderiv a

private theorem qhol {f : U → W} {x : U} (h : DifferentiableAt ℂ f x) (a : U) :
    qq f a x = 0 := by
  rw [qq, dhol h, dhol h, map_smul, iSquared, add_neg_cancel, smul_zero]

private theorem dconj {f : U → ℂ} {x : U} (hf : Reg f x) (a : U) :
    dr (fun y => conj (f y)) a x = conj (dr f a x) :=
  dpost Complex.conjCLE.toContinuousLinearMap (diff hf) a

private theorem pconj {f : U → ℂ} {x : U} (hf : Reg f x) (a : U) :
    pp (fun y => conj (f y)) a x = conj (qq f a x) := by
  simp [pp, qq, dconj hf, smul_eq_mul, conjTwo] <;> ring

private theorem qconj {f : U → ℂ} {x : U} (hf : Reg f x) (a : U) :
    qq (fun y => conj (f y)) a x = conj (pp f a x) := by
  simp [pp, qq, dconj hf, smul_eq_mul, conjTwo] <;> ring

end Wirtinger

section LeviCalculus

variable {U W : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedSpace ℂ U] [IsScalarTower ℝ ℂ U]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedSpace ℂ W] [IsScalarTower ℝ ℂ W]

/-- The coefficient of ∂∂̄f on an unbarred and a barred direction. -/
def levi (f : U → ℂ) (a b x : U) : ℂ := pp (qq f b) a x

/-- Evaluation of i∂∂̄f on two real tangent vectors. -/
def omegaForm (f : U → ℂ) (a b x : U) : ℂ :=
  I * (levi f a b x - levi f b a x)

private theorem levHerm {f : U → ℂ} {x : U}
    (hs : ∀ᶠ y in 𝓝 x, Reg f y) (hr : (fun y => conj (f y)) =ᶠ[𝓝 x] f)
    (a b : U) : conj (levi f a b x) = levi f b a x := by
  have e : (fun y => conj (qq f b y)) =ᶠ[𝓝 x] pp f b := by
    filter_upwards [hs, germAround hr] with y hy he
    exact (pconj hy b).symm.trans (pgerm he b)
  unfold levi
  rw [← qconj (cq hs.self_of_nhds b) a, qgerm e, ← exchange hs.self_of_nhds]

private theorem levLinear (f : U → ℂ) (x a b : U) (c : ℂ) :
    levi f (c • a) b x = c * levi f a b x :=
  pscalar (qq f b) c a x

private theorem levRotate {f : U → ℂ} {x : U}
    (hs : ∀ᶠ y in 𝓝 x, Reg f y) (hr : (fun y => conj (f y)) =ᶠ[𝓝 x] f)
    (a b : U) : levi f (I • a) (I • b) x = levi f a b x := by
  rw [levLinear, ← levHerm hs hr (I • b) a, levLinear, map_mul,
    Complex.conj_I, levHerm hs hr b a, ← mul_assoc, mul_neg, Complex.I_mul_I,
    neg_neg, one_mul]

private theorem exactOmega {f : U → ℂ} {x : U} (h : Reg f x) (a b : U) :
    omegaForm f a b x = I * (dr (qq f b) a x - dr (qq f a) b x) := by
  rw [dsplit (qq f b), dsplit (qq f a), qqcomm h a b]
  unfold omegaForm levi
  ring

private theorem dOmega {f : U → ℂ} {x : U} (hs : ∀ᶠ y in 𝓝 x, Reg f y)
    (a b c : U) : dr (omegaForm f a b) c x =
      I * (dr (dr (qq f b) a) c x - dr (dr (qq f a) b) c x) := by
  have e : omegaForm f a b =ᶠ[𝓝 x]
      (fun y => I • (dr (qq f b) a y - dr (qq f a) b y)) := by
    filter_upwards [hs] with y hy
    exact exactOmega hy a b
  have h₁ := cdr (cq hs.self_of_nhds b) a
  have h₂ := cdr (cq hs.self_of_nhds a) b
  have hd : Reg (fun y => dr (qq f b) a y - dr (qq f a) b y) x := h₁.sub h₂
  rw [dgerm e, dscale I (diff hd), dsub (diff h₁) (diff h₂)] <;> rfl

private theorem closedOmega {f : U → ℂ} {x : U} (hs : ∀ᶠ y in 𝓝 x, Reg f y)
    (a b c : U) : dr (omegaForm f b c) a x + dr (omegaForm f c a) b x +
      dr (omegaForm f a b) c x = 0 := by
  rw [dOmega hs, dOmega hs, dOmega hs,
    ddsym (cq hs.self_of_nhds c) b a,
    ddsym (cq hs.self_of_nhds b) c a,
    ddsym (cq hs.self_of_nhds a) c b]
  ring

private theorem pcompHol {T : U → W} {f : W → ℂ} {x : U}
    (hf : Reg f (T x)) (ht : DifferentiableAt ℂ T x) (a : U) :
    pp (fun y => f (T y)) a x = pp f (fderiv ℂ T x a) (T x) := by
  unfold pp
  rw [dcomp (diff hf) (realDiff ht), dcomp (diff hf) (realDiff ht),
    dhol ht, dhol ht, map_smul]

private theorem varyingDirection {T b : U → W} {f : W → ℂ} {x : U}
    (hf : Reg f (T x)) (ht : DifferentiableAt ℝ T x)
    (hb : DifferentiableAt ℝ b x) (v : U) :
    dr (fun y => pp f (b y) (T y)) v x =
      dr (pp f (b x)) (dr T v x) (T x) + pp f (dr b v x) (T x) := by
  let A := fun y => fderiv ℝ f (T y)
  have ha : DifferentiableAt ℝ A x :=
    ((diff (cderiv hf)).hasFDerivAt.comp x ht.hasFDerivAt).differentiableAt
  have hi : DifferentiableAt ℝ (fun y => I • b y) x :=
    ((scaleR (W := W) I).hasFDerivAt.comp x hb.hasFDerivAt).differentiableAt
  have h₁ : DifferentiableAt ℝ (fun y => A y (b y)) x :=
    (ha.hasFDerivAt.clm_apply hb.hasFDerivAt).differentiableAt
  have h₂ : DifferentiableAt ℝ (fun y => A y (I • b y)) x :=
    (ha.hasFDerivAt.clm_apply hi.hasFDerivAt).differentiableAt
  have h₃ : DifferentiableAt ℝ (fun y => I • A y (I • b y)) x :=
    ((scaleR (W := ℂ) I).hasFDerivAt.comp x h₂.hasFDerivAt).differentiableAt
  have hd : DifferentiableAt ℝ (fun y => A y (b y) - I • A y (I • b y)) x :=
    h₁.sub h₃
  change dr (fun y => (1 / 2 : ℂ) • (A y (b y) - I • A y (I • b y))) v x = _
  rw [dscale (1 / 2) hd v, dsub h₁ h₃ v, dscale I h₂ v,
    dapp ha hb v, dapp ha hi v, dscale I hb v]
  have e : dr A v x = dr (fderiv ℝ f) (dr T v x) (T x) :=
    dcomp (f := fderiv ℝ f) (g := T) (diff (cderiv hf)) ht v
  rw [e, dp hf, ddeval hf, ddeval hf]
  simp only [pp, dr, A, smul_eq_mul] <;> ring

/-- Tensoriality of the mixed second derivative under holomorphic changes. -/
private theorem leviChange {T : U → W} {f : W → ℂ} {g : U → ℂ} {x : U}
    (hg : Reg g x) (hf : ∀ᶠ y in 𝓝 (T x), Reg f y)
    (ht : ContDiffAt ℂ ∞ T x)
    (hn : ∀ᶠ y in 𝓝 x, DifferentiableAt ℂ T y)
    (he : g =ᶠ[𝓝 x] (fun y => f (T y))) (a b : U) :
    levi g a b x = levi f (fderiv ℂ T x a) (fderiv ℂ T x b) (T x) := by
  let B := fun y => fderiv ℂ T y a
  have hD : ContDiffAt ℂ ∞ (fderiv ℂ T) x := ht.fderiv_right (by simp)
  have hB : ContDiffAt ℂ ∞ B x :=
    hD.clm_apply (show ContDiffAt ℂ ∞ (fun _ : U => a) x from contDiffAt_const)
  have hT := ht.differentiableAt (by simp)
  have hb := hB.differentiableAt (by simp)
  have ep : pp g a =ᶠ[𝓝 x] (fun y => pp f (B y) (T y)) := by
    filter_upwards [germAround he, hn, ht.continuousAt.eventually hf] with y ey hy fy
    exact (pgerm ey a).trans (pcompHol fy hy a)
  have de (v : U) : dr (fun y => pp f (B y) (T y)) v x =
      dr (pp f (B x)) (fderiv ℂ T x v) (T x) + pp f (fderiv ℂ B x v) (T x) := by
    rw [varyingDirection hf.self_of_nhds (realDiff hT) (realDiff hb), dhol hT, dhol hb]
  unfold levi
  rw [exchange hg, exchange hf.self_of_nhds, qgerm ep]
  change qq (fun y => pp f (B y) (T y)) b x =
    qq (pp f (B x)) (fderiv ℂ T x b) (T x)
  unfold qq
  apply congrArg (fun t : ℂ => (1 / 2 : ℂ) • t)
  rw [de b, de (I • b), map_smul, map_smul, pscalar]
  simp only [smul_add, iSquared] <;> abel

end LeviCalculus

section Matrices

variable {m : ℕ}

abbrev Op (m : ℕ) := V m →L[ℂ] V m

def basisVec (i : Fin m) : V m := fun j => if j = i then 1 else 0

def entry (T : Op m) (a b : Fin m) : ℂ := T (basisVec a) b

def slot (z w : V m) : ℂ := ∑ j, z j * conj (w j)

private theorem basisSum (z : V m) : ∑ i, z i • basisVec i = z := by
  funext j
  rw [Finset.sum_apply]
  simp [basisVec, Pi.smul_apply, smul_eq_mul, mul_ite]

theorem coordOp (T : Op m) (z : V m) (i : Fin m) :
    T z i = ∑ j, entry T j i * z j := by
  calc
    T z i = T (∑ j, z j • basisVec j) i := by rw [basisSum]
    _ = _ := by
      rw [map_sum, Finset.sum_apply]
      simp only [map_smul, Pi.smul_apply, smul_eq_mul, entry]
      exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)

theorem coordPair (T : Op m) (z w : V m) :
    slot (T z) w = ∑ b, (∑ a, entry T a b * z a) * conj (w b) := by
  unfold slot
  exact Finset.sum_congr rfl (fun b _ => congrArg (fun c => c * conj (w b)) (coordOp T z b))

private theorem s0l (w : V m) : slot 0 w = 0 := by simp [slot]
private theorem s0r (z : V m) : slot z 0 = 0 := by simp [slot]

private theorem sal (z w v : V m) : slot (z + w) v = slot z v + slot w v := by
  simp [slot, add_mul, Finset.sum_add_distrib]

private theorem sar (z w v : V m) : slot z (w + v) = slot z w + slot z v := by
  simp [slot, mul_add, Finset.sum_add_distrib]

private theorem ssl (z w v : V m) : slot (z - w) v = slot z v - slot w v := by
  simp [slot, sub_mul, Finset.sum_sub_distrib]

private theorem ssr (z w v : V m) : slot z (w - v) = slot z w - slot z v := by
  simp [slot, mul_sub, Finset.sum_sub_distrib]

private theorem snl (z w : V m) : slot (-z) w = -slot z w := by
  simp [slot, Finset.sum_neg_distrib]

private theorem scl (c : ℂ) (z w : V m) : slot (c • z) w = c * slot z w := by
  unfold slot
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

private theorem scr (c : ℂ) (z w : V m) : slot z (c • w) = conj c * slot z w := by
  unfold slot
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [Pi.smul_apply, smul_eq_mul, map_mul]
  ring

private def slotR (z : V m) : V m →L[ℝ] ℂ :=
  ({ toFun := slot z
     map_add' := sar z
     map_smul' := by
       intro r w
       change slot z (r • w) = r • slot z w
       rw [← realAct r w, scr, Complex.conj_ofReal, ← realAct r (slot z w), smul_eq_mul]
   } : V m →ₗ[ℝ] ℂ).toContinuousLinearMap

private def slotMap (m : ℕ) : V m →L[ℝ] V m →L[ℝ] ℂ :=
  ({ toFun := slotR
     map_add' := by
       intro z w
       apply ContinuousLinearMap.ext
       intro v
       exact sal z w v
     map_smul' := by
       intro r z
       apply ContinuousLinearMap.ext
       intro w
       change slot (r • z) w = r • slot z w
       rw [← realAct r z, scl, ← realAct r (slot z w), smul_eq_mul]
   } : V m →ₗ[ℝ] (V m →L[ℝ] ℂ)).toContinuousLinearMap

private def restrictOp (m : ℕ) : Op m →L[ℝ] (V m →L[ℝ] V m) := by
  let P : Op m →ₗ[ℝ] (V m →L[ℝ] V m) :=
    { toFun := fun T => T.restrictScalars ℝ
      map_add' := by
        intro T L
        apply ContinuousLinearMap.ext
        intro z
        rfl
      map_smul' := by
        intro r T
        apply ContinuousLinearMap.ext
        intro z
        rfl }
  refine P.mkContinuous 1 ?_
  intro T
  rw [one_mul]
  exact (P T).opNorm_le_bound (norm_nonneg T) (fun z => T.le_opNorm z)

variable {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]

private theorem cslot {f g : U → V m} {x : U} (hf : Reg f x) (hg : Reg g x) :
    Reg (fun y => slot (f y) (g y)) x := by
  have h := cpost (slotMap m) hf
  exact h.clm_apply hg

private theorem dslot {f g : U → V m} {x : U} (hf : Reg f x) (hg : Reg g x)
    (a : U) : dr (fun y => slot (f y) (g y)) a x =
      slot (dr f a x) (g x) + slot (f x) (dr g a x) := by
  have h := diff (cpost (slotMap m) hf)
  change dr (fun y => slotMap m (f y) (g y)) a x = _
  rw [dapp h (diff hg), dpost (slotMap m) (diff hf)] <;> rfl

private theorem cact {f : U → Op m} {g : U → V m} {x : U}
    (hf : Reg f x) (hg : Reg g x) : Reg (fun y => f y (g y)) x := by
  have h := cpost (restrictOp m) hf
  exact h.clm_apply hg

private theorem dact {f : U → Op m} {g : U → V m} {x : U}
    (hf : Reg f x) (hg : Reg g x) (a : U) :
    dr (fun y => f y (g y)) a x = dr f a x (g x) + f x (dr g a x) := by
  have h := diff (cpost (restrictOp m) hf)
  change dr (fun y => restrictOp m (f y) (g y)) a x = _
  rw [dapp h (diff hg), dpost (restrictOp m) (diff hf)] <;> rfl

private def column (i : Fin m) : V m →L[ℝ] Op m :=
  ({ toFun := fun w => (ContinuousLinearMap.proj i : V m →L[ℂ] ℂ).smulRight w
     map_add' := by
       intro v w
       apply ContinuousLinearMap.ext
       intro z
       change z i • (v + w) = z i • v + z i • w
       exact smul_add _ _ _
     map_smul' := by
       intro r w
       apply ContinuousLinearMap.ext
       intro z
       change z i • r • w = r • z i • w
       exact commReal _ _ _
   } : V m →ₗ[ℝ] Op m).toContinuousLinearMap

private theorem columnSum (L : Op m) :
    ∑ i, column i (L (basisVec i)) = L := by
  apply ContinuousLinearMap.ext
  intro z
  have e (s : Finset (Fin m)) :
      (∑ i ∈ s, column i (L (basisVec i))) z = ∑ i ∈ s, z i • L (basisVec i) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi, add_apply, ih] <;> rfl
  rw [e]
  have h := congrArg (fun v => L v) (basisSum z)
  simpa only [map_sum, map_smul] using h

private theorem cop {f : U → Op m} {x : U}
    (h : ∀ z, Reg (fun y => f y z) x) : Reg f x := by
  have a : Reg (fun y => ∑ i, column i (f y (basisVec i))) x :=
    csum Finset.univ (fun i y => column i (f y (basisVec i))) x
      (fun i _ => cpost (column i) (h (basisVec i)))
  have e : (fun y => ∑ i, column i (f y (basisVec i))) = f :=
    funext (fun y => columnSum (f y))
  rw [e] at a
  exact a

private theorem dentry {M : U → Op m} {x : U} (h : Reg M x)
    (i j : Fin m) (u : U) :
    dr (fun y => entry (M y) i j) u x = entry (dr M u x) i j := by
  have e := dpost (ContinuousLinearMap.proj j : V m →L[ℝ] ℂ)
    (diff (cact h (cc x (basisVec i)))) u
  rw [dact h (cc x (basisVec i)), dconst, map_zero, add_zero] at e
  exact e

variable [NormedSpace ℂ U] [IsScalarTower ℝ ℂ U]

private theorem pslot {f g : U → V m} {x : U} (hf : Reg f x) (hg : Reg g x)
    (a : U) : pp (fun y => slot (f y) (g y)) a x =
      slot (pp f a x) (g x) + slot (f x) (qq g a x) := by
  simp [pp, qq, dslot hf hg, scl, scr, ssl, sar, smul_eq_mul, conjTwo] <;> ring

private theorem qslot {f g : U → V m} {x : U} (hf : Reg f x) (hg : Reg g x)
    (a : U) : qq (fun y => slot (f y) (g y)) a x =
      slot (qq f a x) (g x) + slot (f x) (pp g a x) := by
  simp [pp, qq, dslot hf hg, scl, scr, sal, ssr, smul_eq_mul, conjTwo] <;> ring

private theorem pact {f : U → Op m} {g : U → V m} {x : U}
    (hf : Reg f x) (hg : Reg g x) (a : U) :
    pp (fun y => f y (g y)) a x = pp f a x (g x) + f x (pp g a x) := by
  simp only [pp, dact hf hg, smul_apply, sub_apply, map_smul, map_sub,
    smul_add, smul_sub] <;> abel

private theorem qact {f : U → Op m} {g : U → V m} {x : U}
    (hf : Reg f x) (hg : Reg g x) (a : U) :
    qq (fun y => f y (g y)) a x = qq f a x (g x) + f x (qq g a x) := by
  simp only [qq, dact hf hg, smul_apply, add_apply, map_smul, map_add,
    smul_add] <;> abel

theorem pentry {M : U → Op m} {x : U} (h : Reg M x)
    (i j : Fin m) (u : U) :
    pp (fun y => entry (M y) i j) u x = entry (pp M u x) i j := by
  unfold pp
  rw [dentry h, dentry h] <;> rfl

theorem qentry {M : U → Op m} {x : U} (h : Reg M x)
    (i j : Fin m) (u : U) :
    qq (fun y => entry (M y) i j) u x = entry (qq M u x) i j := by
  unfold qq
  rw [dentry h, dentry h] <;> rfl

end Matrices

section Chern

variable {n m : ℕ}

/-- Smoothness, Hermitian symmetry and strict positivity of the metric. -/
structure Good (M : V n → Op m) (x : V n) : Prop where
  smooth : Reg M x
  herm : ∀ z w, conj (slot (M x z) w) = slot (M x w) z
  pos : ∀ z : V m, z ≠ 0 → 0 < (slot (M x z) z).re

abbrev NearGood (M : V n → Op m) (x : V n) := ∀ᶠ y in 𝓝 x, Good M y

variable {M : V n → Op m} {x : V n}

private theorem bijMetric (g : Good M x) : Function.Bijective (M x) := by
  have hi : Function.Injective (M x) := by
    intro z w e
    by_contra ne
    have a := g.pos (z - w) (sub_ne_zero.mpr ne)
    rw [map_sub, e, sub_self, s0l] at a
    simp at a
  have he := LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (M x).toLinearMap) rfl
  exact ⟨hi, he.mp hi⟩

def dualInv (T : Op m) : Op m := by
  classical
  exact if h : Function.Bijective T then
    (LinearEquiv.ofBijective T.toLinearMap h).symm.toLinearMap.toContinuousLinearMap
  else 0

private theorem invRight {T : Op m} (h : Function.Bijective T) (z : V m) :
    T (dualInv T z) = z := by
  classical
  rw [dualInv, dif_pos h]
  exact (LinearEquiv.ofBijective T.toLinearMap h).apply_symm_apply z

private theorem invLeft {T : Op m} (h : Function.Bijective T) (z : V m) :
    dualInv T (T z) = z := by
  classical
  rw [dualInv, dif_pos h]
  exact (LinearEquiv.ofBijective T.toLinearMap h).symm_apply_apply z

private def realEquiv (T : Op m) (ht : Function.Bijective T) : V m ≃L[ℝ] V m :=
  (LinearEquiv.ofBijective (restrictOp m T).toLinearMap ht).toContinuousLinearEquiv

/-- The inverse is smooth on the invertible locus. Evaluation on the
frame vectors recovers the complex operator from the real inverse. -/
private theorem invSmooth (h : NearGood M x) :
    Reg (fun y => dualInv (M y)) x := by
  let R : V n → (V m →L[ℝ] V m) := fun y => restrictOp m (M y)
  let J : (V m →L[ℝ] V m) → (V m →L[ℝ] V m) := ContinuousLinearMap.inverse
  have hR : ContDiffAt ℝ ∞ R x := cpost (restrictOp m) h.self_of_nhds.smooth
  have hi : ContDiffAt ℝ ∞ J (R x) :=
    contDiffAt_map_inverse (realEquiv (M x) (bijMetric h.self_of_nhds))
  have hd : ContDiffAt ℝ ∞ (J ∘ R) x := ContDiffAt.comp x hi hR
  apply cop
  intro z
  refine cgerm ?_ (hd.clm_apply (cc x z))
  filter_upwards [h] with y hy
  let e := realEquiv (M y) (bijMetric hy)
  change dualInv (M y) z = ContinuousLinearMap.inverse (e : V m →L[ℝ] V m) z
  rw [ContinuousLinearMap.inverse_equiv]
  change dualInv (M y) z = e.symm z
  apply e.injective
  rw [e.apply_symm_apply]
  exact invRight (bijMetric hy) z

/-- The matrix h⁻¹∂h in the chosen index convention. -/
def theta (M : V n → Op m) (x u : V n) : Op m :=
  (dualInv (M x)).comp (pp M u x)

def gamma (M : V n → Op m) (x u : V n) (z : V m) : V m := -theta M x u z

private theorem thetaEq (g : Good M x) (u : V n) (z : V m) :
    M x (theta M x u z) = pp M u x z := invRight (bijMetric g) _

private theorem thetaAdd (M : V n → Op m) (x u v : V n) :
    theta M x (u + v) = theta M x u + theta M x v := by
  apply ContinuousLinearMap.ext
  intro z
  change dualInv (M x) (pp M (u + v) x z) =
    dualInv (M x) (pp M u x z) + dualInv (M x) (pp M v x z)
  rw [padd, add_apply, map_add]

private theorem thetaScalar (M : V n → Op m) (x : V n) (c : ℂ) (u : V n) :
    theta M x (c • u) = c • theta M x u := by
  apply ContinuousLinearMap.ext
  intro z
  change dualInv (M x) (pp M (c • u) x z) = c • dualInv (M x) (pp M u x z)
  rw [pscalar, smul_apply, map_smul]

private theorem ctheta (h : NearGood M x) (u : V n) :
    Reg (fun t => theta M t u) x := by
  apply cop
  intro z
  have h₁ := cact (cp h.self_of_nhds.smooth u) (cc x z)
  have h₂ := cact (invSmooth h) h₁
  exact h₂

def oneForm (M : V n → Op m) (x : V n) : Form n m where
  toFun u := (theta M x u).toLinearMap
  map_add' := by
    intro u v
    rw [thetaAdd]
    rfl
  map_smul' := by
    intro r u
    apply LinearMap.ext
    intro z
    change theta M x (r • u) z = r • theta M x u z
    rw [← realAct r u, thetaScalar, smul_apply, realAct]

private theorem thetaCoord (M : V n → Op m) (x u : V n) (z : V m) (a : Fin m) :
    theta M x u z a = ∑ b, entry (dualInv (M x)) b a *
      (∑ c, entry (pp M u x) c b * z c) := by
  change dualInv (M x) (pp M u x z) a = _
  rw [coordOp]
  simp only [coordOp (pp M u x) z]

private theorem gammaCoord (M : V n → Op m) (x u : V n) (z : V m) (a : Fin m) :
    gamma M x u z a = -(∑ b, entry (dualInv (M x)) b a *
      (∑ c, entry (pp M u x) c b * z c)) := by
  change -(theta M x u z a) = _
  rw [thetaCoord]

private theorem plusGamma (M : V n → Op m) (x u : V n) (z : V m) :
    -(plus (oneForm M x) u z) = gamma M x u z := by
  change -((1 / 2 : ℝ) • (theta M x u z - I • theta M x (I • u) z)) = -theta M x u z
  rw [thetaScalar, smul_apply, smul_smul I I, Complex.I_mul_I,
    neg_one_smul, sub_neg_eq_add, ← two_smul ℝ, smul_smul]
  norm_num

private theorem minusZero (M : V n → Op m) (x u : V n) (z : V m) :
    minus (oneForm M x) u z = 0 := by
  change (1 / 2 : ℝ) • (theta M x u z + I • theta M x (I • u) z) = (0 : V m)
  rw [thetaScalar, smul_apply, smul_smul I I,
    Complex.I_mul_I, neg_one_smul, add_neg_cancel, smul_zero]

private theorem relativeHol (M : V n → Op m) (x u : V n) (z v : V m) :
    qq (gamma M x u) v z = 0 := by
  have e : DifferentiableAt ℂ (gamma M x u) z :=
    (-theta M x u).differentiableAt
  exact qhol e v

private theorem pmetric (g : Good M x) (u : V n) (z w : V m) :
    pp (fun y => slot (M y z) w) u x = slot (pp M u x z) w := by
  rw [pslot (cact g.smooth (cc x z)) (cc x w), pact g.smooth (cc x z),
    pconst, qconst, map_zero, add_zero, s0r, add_zero]

private theorem qmetric (g : Good M x) (u : V n) (z w : V m) :
    qq (fun y => slot (M y z) w) u x = slot (qq M u x z) w := by
  rw [qslot (cact g.smooth (cc x z)) (cc x w), qact g.smooth (cc x z),
    qconst, pconst, map_zero, add_zero, s0r, add_zero]

private theorem adjoint (h : NearGood M x) (u : V n) (z w : V m) :
    slot (M x z) (theta M x u w) = slot (qq M u x z) w := by
  have g := h.self_of_nhds
  have he : (fun y => slot (M y z) w) =ᶠ[𝓝 x] (fun y => conj (slot (M y w) z)) := by
    filter_upwards [h] with y hy
    exact (hy.herm w z).symm
  have e := qgerm he u
  rw [qmetric g, qconj (cslot (cact g.smooth (cc x w)) (cc x z)), pmetric g] at e
  rw [← g.herm (theta M x u w) z, thetaEq g]
  exact e.symm

private theorem metricCompatible (h : NearGood M x) (u : V n) (z w : V m) :
    dr (fun y => slot (M y z) w) u x =
      slot (M x (oneForm M x u z)) w + slot (M x z) (oneForm M x u w) := by
  have g := h.self_of_nhds
  change _ = slot (M x (theta M x u z)) w + slot (M x z) (theta M x u w)
  rw [dsplit, pmetric g, qmetric g, thetaEq g, adjoint h]

/-- Metric compatibility and type (1,0) uniquely determine the Chern
connection matrix in a holomorphic frame. -/
private theorem uniqueChern (h : NearGood M x) (B : Form n m)
    (hB : ∀ u z, B (I • u) z = I • B u z)
    (hc : ∀ u z w, dr (fun y => slot (M y z) w) u x =
      slot (M x (B u z)) w + slot (M x z) (B u w)) :
    B = oneForm M x := by
  have g := h.self_of_nhds
  apply LinearMap.ext
  intro u
  apply LinearMap.ext
  intro z
  change B u z = theta M x u z
  have ep (w : V m) : slot (M x (B u z)) w = slot (pp M u x z) w := by
    rw [← pmetric g, pp, hc u z w, hc (I • u) z w, hB u z, hB u w,
      map_smul, scl, scr, Complex.conj_I]
    simp only [smul_eq_mul, mul_add, ← mul_assoc, mul_neg, Complex.I_mul_I]
    ring
  by_contra hn
  have hp := g.pos (B u z - theta M x u z) (sub_ne_zero.mpr hn)
  rw [map_sub, ssl, thetaEq g, ep, sub_self] at hp
  simp at hp

private theorem pqentry (h : NearGood M x) (i j : Fin m) (u v : V n) :
    pp (qq (fun t => entry (M t) i j) v) u x = entry (pp (qq M v) u x) i j := by
  have e : qq (fun t => entry (M t) i j) v =ᶠ[𝓝 x]
      (fun t => entry (qq M v t) i j) := by
    filter_upwards [h] with y hy
    exact qentry hy.smooth i j v
  exact (pgerm e u).trans (pentry (cq h.self_of_nhds.smooth v) i j u)

end Chern

section Potential

variable {n m : ℕ} {M : V n → Op m} {x : V n}

/-- The squared norm in a frame, embedded in the complex numbers. -/
def sq (M : V n → Op m) (p : X n m) : ℂ := slot (M p.1 p.2) p.2

private theorem csq (g : Good M x) (z : V m) : Reg (sq M) (x,z) :=
  cslot (cact (cbase M g.smooth z) (csnd (x,z))) (csnd (x,z))

private theorem pullGood (h : NearGood M x) (z : V m) :
    ∀ᶠ p in 𝓝 (x,z), Good M p.1 :=
  (cfst (x,z)).continuousAt.eventually h

private theorem nearSq (h : NearGood M x) (z : V m) :
    ∀ᶠ p in 𝓝 (x,z), Reg (sq M) p := by
  filter_upwards [pullGood h z] with p hp
  exact csq hp p.2

private theorem realSq (h : NearGood M x) (z : V m) :
    (fun p => conj (sq M p)) =ᶠ[𝓝 (x,z)] sq M := by
  filter_upwards [pullGood h z] with p hp
  exact hp.herm p.2 p.2

private theorem pbase (p : X n m) {F : V n → Op m} (h : Reg F p.1)
    (a : X n m) : pp (fun y : X n m => F y.1) a p = pp F a.1 p.1 := by
  unfold pp
  rw [dbase p (diff h), dbase p (diff h)]
  rfl

private theorem qbase (p : X n m) {F : V n → Op m} (h : Reg F p.1)
    (a : X n m) : qq (fun y : X n m => F y.1) a p = qq F a.1 p.1 := by
  unfold qq
  rw [dbase p (diff h), dbase p (diff h)]
  rfl

private theorem psnd (p a : X n m) : pp (@Prod.snd (V n) (V m)) a p = a.2 := by
  rw [pp, dsnd, dsnd]
  change (1 / 2 : ℂ) • (a.2 - I • I • a.2) = a.2
  rw [smul_smul I I, Complex.I_mul_I, neg_one_smul, sub_neg_eq_add,
    ← two_smul ℂ, smul_smul]
  norm_num

private theorem qsnd (p a : X n m) : qq (@Prod.snd (V n) (V m)) a p = 0 := by
  rw [qq, dsnd, dsnd]
  change (1 / 2 : ℂ) • (a.2 + I • I • a.2) = 0
  rw [smul_smul I I, Complex.I_mul_I, neg_one_smul, add_neg_cancel, smul_zero]

private theorem firstSq (g : Good M x) (z : V m) (a : X n m) :
    pp (sq M) a (x,z) = slot (pp M a.1 x z + M x a.2) z := by
  have hm : Reg (fun p : X n m => M p.1) (x,z) := cbase M g.smooth z
  have hz := csnd (x,z)
  unfold sq
  rw [pslot (cact hm hz) hz, pact hm hz, pbase (x,z) g.smooth,
    psnd, qsnd, s0r, add_zero]

/-- The vertical block and both mixed blocks of ω. -/
def common (M : V n → Op m) (x : V n) (z : V m) (a b : X n m) : ℂ :=
  slot (M x a.2) b.2 + slot (qq M b.1 x a.2) z + slot (pp M a.1 x z) b.2

/-- The base block involving the mixed derivative of h. -/
def hessianBlock (M : V n → Op m) (x : V n) (z : V m) (a b : X n m) : ℂ :=
  slot (pp (qq M b.1) a.1 x z) z

/-- The base block involving the inverse metric and two first derivatives. -/
def productBlock (M : V n → Op m) (x : V n) (z : V m) (a b : X n m) : ℂ :=
  slot (qq M b.1 x (theta M x a.1 z)) z

theorem squaredNormBlocks (h : NearGood M x) (z : V m) (a b : X n m) :
    levi (sq M) a b (x,z) = common M x z a b + hessianBlock M x z a b := by
  have g := h.self_of_nhds
  have e : pp (sq M) a =ᶠ[𝓝 (x,z)]
      (fun p => slot (pp M a.1 p.1 p.2 + M p.1 a.2) p.2) := by
    filter_upwards [pullGood h z] with p hp
    exact firstSq hp p.2 a
  have hm : Reg (fun p : X n m => M p.1) (x,z) := cbase M g.smooth z
  have hp : Reg (fun p : X n m => pp M a.1 p.1) (x,z) :=
    cbase (pp M a.1) (cp g.smooth a.1) z
  have hz := csnd (x,z)
  have hc := cc (x,z) a.2
  have h₁ : Reg (fun p : X n m => pp M a.1 p.1 p.2) (x,z) := cact hp hz
  have h₂ : Reg (fun p : X n m => M p.1 a.2) (x,z) := cact hm hc
  have ha : Reg (fun p : X n m => pp M a.1 p.1 p.2 + M p.1 a.2) (x,z) := h₁.add h₂
  rw [levi, exchange (csq g z), qgerm e, qslot ha hz, qsum h₁ h₂,
    qact hp hz, qact hm hc, qbase (x,z) (cp g.smooth a.1), qbase (x,z) g.smooth,
    qsnd, qconst, psnd]
  unfold common hessianBlock
  rw [exchange g.smooth]
  simp only [map_zero, add_zero, sal]
  ring

/-- The vertical projection along the real horizontal graph of Γ. -/
def vert (M : V n → Op m) (x : V n) (z : V m) (a : X n m) : V m :=
  a.2 - gamma M x a.1 z

def completed (M : V n → Op m) (x : V n) (z : V m) (a b : X n m) : ℂ :=
  slot (M x (vert M x z a)) (vert M x z b)

def connForm (M : V n → Op m) (x : V n) (z : V m) (a b : X n m) : ℂ :=
  I * (completed M x z a b - completed M x z b a)

private theorem vertZero (M : V n → Op m) (x : V n) (z w : V m) :
    vert M x z (0,w) = w := by
  simp [vert, gamma, theta, pzero]

private theorem mixed (h : NearGood M x) (z : V m) (a : X n m) (w : V m) :
    levi (sq M) a (0,w) (x,z) = slot (M x (vert M x z a)) w := by
  have g := h.self_of_nhds
  rw [squaredNormBlocks h]
  unfold common hessianBlock vert gamma
  rw [exchange g.smooth]
  simp only [qzero, zero_apply, s0l, add_zero, sub_neg_eq_add,
    map_add, sal, thetaEq g]

private theorem vertical (h : NearGood M x) (z v w : V m) :
    levi (sq M) (0,v) (0,w) (x,z) = slot (M x v) w := by
  rw [mixed h, vertZero]

private theorem rotateTest (h : NearGood M x) (z : V m) (a : X n m) :
    omegaForm (sq M) a (0,I • vert M x z a) (x,z) =
      2 * slot (M x (vert M x z a)) (vert M x z a) := by
  let w := vert M x z a
  change I * (levi (sq M) a (0,I • w) (x,z) - levi (sq M) (0,I • w) a (x,z)) =
    2 * slot (M x w) w
  rw [← levHerm (nearSq h z) (realSq h z) a (0,I • w), mixed h]
  change I * (slot (M x w) (I • w) - conj (slot (M x w) (I • w))) = _
  rw [scr, Complex.conj_I, map_mul, map_neg, Complex.conj_I, h.self_of_nhds.herm w w]
  calc
    _ = (-2 * (I * I)) * slot (M x w) w := by ring
    _ = _ := by rw [Complex.I_mul_I]; ring

private theorem verticalPositive (h : NearGood M x) (z w : V m) (hw : w ≠ 0) :
    0 < (omegaForm (sq M) (0,w) (0,I • w) (x,z)).re := by
  have e := rotateTest h z (0,w)
  rw [vertZero] at e
  rw [e, two_mul, Complex.add_re]
  exact add_pos (h.self_of_nhds.pos w hw) (h.self_of_nhds.pos w hw)

/-- Orthogonality to the vertical tangent space determines the Chern lift. -/
theorem orthogonalGraph (h : NearGood M x) (z : V m) (a : X n m) :
    (∀ w : V m, omegaForm (sq M) a (0,w) (x,z) = 0) ↔ a.2 = gamma M x a.1 z := by
  constructor
  · intro ha
    by_contra hn
    have nz : vert M x z a ≠ 0 := sub_ne_zero.mpr hn
    have he := ha (I • vert M x z a)
    rw [rotateTest h] at he
    have hp := h.self_of_nhds.pos _ nz
    rw [(mul_eq_zero.mp he).resolve_left (by norm_num)] at hp
    simp at hp
  · intro ha w
    have hv : vert M x z a = 0 := sub_eq_zero.mpr ha
    rw [omegaForm, ← levHerm (nearSq h z) (realSq h z) a (0,w), mixed h,
      hv, map_zero, s0l]
    simp

private theorem completedWedge (M : V n → Op m) (x : V n) (z : V m) (a b : X n m) :
    completed M x z a b = slot (M x a.2) b.2 - slot (M x a.2) (gamma M x b.1 z) -
      slot (M x (gamma M x a.1 z)) b.2 +
      slot (M x (gamma M x a.1 z)) (gamma M x b.1 z) := by
  simp only [completed, vert, map_sub, ssl, ssr]
  ring

theorem completedBlocks (h : NearGood M x) (z : V m) (a b : X n m) :
    completed M x z a b = common M x z a b + productBlock M x z a b := by
  unfold completed vert gamma common productBlock
  simp only [sub_neg_eq_add, map_add, sal, sar]
  rw [adjoint h b.1 a.2 z, adjoint h b.1 (theta M x a.1 z) z,
    thetaEq h.self_of_nhds]
  abel

private theorem productCoordinates (M : V n → Op m) (x : V n) (z : V m) (a b : X n m) :
    productBlock M x z a b =
      ∑ j, (∑ i, entry (qq M b.1 x) i j *
        (∑ k, entry (dualInv (M x)) k i * (∑ l, entry (pp M a.1 x) l k * z l))) *
        conj (z j) := by
  rw [productBlock, coordPair]
  simp only [thetaCoord]

private theorem connectionProjection (h : NearGood M x) (z : V m) (a b : X n m) :
    connForm M x z a b = omegaForm (sq M) (0,vert M x z a) (0,vert M x z b) (x,z) := by
  rw [omegaForm, vertical h, vertical h]
  rfl

private theorem cgamma (h : NearGood M x) (z : V m) (u : V n) :
    Reg (fun p : X n m => gamma M p.1 u p.2) (x,z) := by
  have hc : Reg (fun p : X n m => theta M p.1 u) (x,z) :=
    cbase (fun t => theta M t u) (ctheta h u) z
  exact (cact hc (csnd (x,z))).neg

private theorem cvert (h : NearGood M x) (z : V m) (a : X n m) :
    Reg (fun p : X n m => vert M p.1 p.2 a) (x,z) :=
  (cc (x,z) a.2).sub (cgamma h z a.1)

private theorem ccompleted (h : NearGood M x) (z : V m) (a b : X n m) :
    Reg (fun p : X n m => completed M p.1 p.2 a b) (x,z) :=
  cslot (cact (cbase M h.self_of_nhds.smooth z) (cvert h z a)) (cvert h z b)

end Potential

section Curvature

variable {n m : ℕ} {M : V n → Op m} {x : V n}

/-- Mixed curvature coefficient in the order ds ∧ d-s-bar. -/
def f11 (M : V n → Op m) (x u v : V n) : Op m :=
  -qq (fun t => theta M t u) v x

/-- The full curvature dθ + θ ∧ θ on fixed real coordinate fields. -/
def curvature (M : V n → Op m) (x u v : V n) (z : V m) : V m :=
  dr (fun t => theta M t v) u x z - dr (fun t => theta M t u) v x z +
    theta M x u (theta M x v z) - theta M x v (theta M x u z)

private theorem covP (h : NearGood M x) (u v : V n) (z : V m) :
    pp M v x (theta M x u z) + M x (pp (fun y => theta M y u) v x z) =
      pp (pp M u) v x z := by
  have e : (fun y => M y (theta M y u z)) =ᶠ[𝓝 x] (fun y => pp M u y z) := by
    filter_upwards [h] with y hy
    exact thetaEq hy u z
  have he := pgerm e v
  have g := h.self_of_nhds
  rw [pact g.smooth (cact (ctheta h u) (cc x z)), pact (ctheta h u) (cc x z),
    pact (cp g.smooth u) (cc x z)] at he
  simpa only [pconst, map_zero, add_zero] using he

private theorem covQ (h : NearGood M x) (u v : V n) (z : V m) :
    qq M v x (theta M x u z) + M x (qq (fun y => theta M y u) v x z) =
      qq (pp M u) v x z := by
  have e : (fun y => M y (theta M y u z)) =ᶠ[𝓝 x] (fun y => pp M u y z) := by
    filter_upwards [h] with y hy
    exact thetaEq hy u z
  have he := qgerm e v
  have g := h.self_of_nhds
  rw [qact g.smooth (cact (ctheta h u) (cc x z)), qact (ctheta h u) (cc x z),
    qact (cp g.smooth u) (cc x z)] at he
  simpa only [qconst, map_zero, add_zero] using he

private theorem cancel20 (h : NearGood M x) (u v : V n) (z : V m) :
    pp (fun t => theta M t v) u x z + theta M x u (theta M x v z) =
      pp (fun t => theta M t u) v x z + theta M x v (theta M x u z) := by
  have g := h.self_of_nhds
  have e (a b : V n) : M x (pp (fun t => theta M t a) b x z +
      theta M x b (theta M x a z)) = pp (pp M a) b x z := by
    rw [map_add, thetaEq g, add_comm]
    exact covP h a b z
  apply (bijMetric g).1
  rw [e, e, ppcomm g.smooth v u]

theorem curvature11 (h : NearGood M x) (u v : V n) (z : V m) :
    curvature M x u v z = f11 M x u v z - f11 M x v u z := by
  unfold curvature f11
  rw [dsplit (fun t => theta M t v), dsplit (fun t => theta M t u)]
  simp only [add_apply, neg_apply]
  rw [eq_sub_of_add_eq (cancel20 h u v z)]
  abel

private theorem correction (h : NearGood M x) (z : V m) (a b : X n m) :
    hessianBlock M x z a b - productBlock M x z a b =
      -slot (M x (f11 M x a.1 b.1 z)) z := by
  unfold hessianBlock productBlock f11
  rw [exchange h.self_of_nhds.smooth, ← covQ h a.1 b.1 z, sal,
    neg_apply, map_neg, snl]
  ring

private theorem defect (h : NearGood M x) (z : V m) (a b : X n m) :
    levi (sq M) a b (x,z) - completed M x z a b =
      -slot (M x (f11 M x a.1 b.1 z)) z := by
  rw [squaredNormBlocks h, completedBlocks h, ← correction h]
  ring

private theorem expandedDifference (h : NearGood M x) (z : V m) (a b : X n m) :
    omegaForm (sq M) a b (x,z) - connForm M x z a b =
      I * ((hessianBlock M x z a b - productBlock M x z a b) -
        (hessianBlock M x z b a - productBlock M x z b a)) := by
  rw [omegaForm, connForm, squaredNormBlocks h, squaredNormBlocks h,
    completedBlocks h, completedBlocks h]
  ring

theorem curvaturePairing (h : NearGood M x) (z : V m) (a b : X n m) :
    omegaForm (sq M) a b (x,z) - connForm M x z a b =
      -I * slot (M x (curvature M x a.1 b.1 z)) z := by
  rw [expandedDifference h, correction h, correction h, curvature11 h, map_sub, ssl]
  ring

structure CurvatureType (M : V n → Op m) (x : V n) : Prop where
  smooth : ∀ u v, Reg (fun t => f11 M t u v) x
  addLeft : ∀ u v w, f11 M x (u + v) w = f11 M x u w + f11 M x v w
  addRight : ∀ u v w, f11 M x u (v + w) = f11 M x u v + f11 M x u w
  linear : ∀ (c : ℂ) u v, f11 M x (c • u) v = c • f11 M x u v
  conjugateLinear : ∀ (c : ℂ) u v, f11 M x u (c • v) = conj c • f11 M x u v
  evaluates : ∀ u v z, curvature M x u v z = f11 M x u v z - f11 M x v u z

private theorem curvatureType (h : NearGood M x) : CurvatureType M x where
  smooth u v := (cq (ctheta h u) v).neg
  addLeft u v w := by
    have e : (fun t => theta M t (u + v)) = (fun t => theta M t u + theta M t v) :=
      funext (fun t => thetaAdd M t u v)
    unfold f11
    rw [e, qsum (ctheta h u) (ctheta h v)]
    abel
  addRight u v w := by
    unfold f11
    rw [qadd]
    abel
  linear c u v := by
    have e : (fun t => theta M t (c • u)) = (fun t => c • theta M t u) :=
      funext (fun t => thetaScalar M t c u)
    unfold f11
    rw [e, qscale c (ctheta h u), smul_neg]
  conjugateLinear c u v := by
    unfold f11
    rw [qscalar, smul_neg]
  evaluates := curvature11 h

end Curvature

section LocalConclusions

variable {n m : ℕ} {M : V n → Op m} {x : V n}

/-- Coordinate conditions for a smooth closed real (1,1)-form with
positive restriction to every vertical tangent space. The cyclic identity
is its exterior derivative evaluated on coordinate fields. -/
structure RelativeKahlerAt (M : V n → Op m) (x : V n) : Prop where
  potentialSmooth : ∀ z, Reg (sq M) (x,z)
  potentialRealSmooth : ∀ z, Reg (fun p => (sq M p).re) (x,z)
  potentialReal : ∀ z, conj (sq M (x,z)) = sq M (x,z)
  potentialFormula : ∀ z, sq M (x,z) =
    ∑ b, (∑ a, entry (M x) a b * z a) * conj (z b)
  smooth : ∀ z a b, Reg (omegaForm (sq M) a b) (x,z)
  coefficientsSmooth : ∀ z a b, Reg (levi (sq M) a b) (x,z)
  hermitian : ∀ z a b, conj (levi (sq M) a b (x,z)) = levi (sq M) b a (x,z)
  additive : ∀ z a b c, levi (sq M) (a + b) c (x,z) =
    levi (sq M) a c (x,z) + levi (sq M) b c (x,z)
  linear : ∀ z a b (c : ℂ), levi (sq M) (c • a) b (x,z) = c * levi (sq M) a b (x,z)
  reality : ∀ z a b, conj (omegaForm (sq M) a b (x,z)) = omegaForm (sq M) a b (x,z)
  alternating : ∀ z a b, omegaForm (sq M) a b (x,z) = -omegaForm (sq M) b a (x,z)
  typeEleven : ∀ z a b, omegaForm (sq M) (I • a) (I • b) (x,z) =
    omegaForm (sq M) a b (x,z)
  exactForm : ∀ z a b, omegaForm (sq M) a b (x,z) =
    I * (dr (qq (sq M) b) a (x,z) - dr (qq (sq M) a) b (x,z))
  closed : ∀ z a b c, dr (omegaForm (sq M) b c) a (x,z) +
    dr (omegaForm (sq M) c a) b (x,z) + dr (omegaForm (sq M) a b) c (x,z) = 0
  restriction : ∀ z v w, levi (sq M) (0,v) (0,w) (x,z) = slot (M x v) w
  positive : ∀ z w, w ≠ 0 → 0 < (omegaForm (sq M) (0,w) (0,I • w) (x,z)).re

private theorem relativeKahler (h : NearGood M x) : RelativeKahlerAt M x where
  potentialSmooth := csq h.self_of_nhds
  potentialRealSmooth z := cpost Complex.reCLM (csq h.self_of_nhds z)
  potentialReal z := h.self_of_nhds.herm z z
  potentialFormula z := coordPair (M x) z z
  smooth z a b := cscale I
    ((cp (cq (csq h.self_of_nhds z) b) a).sub (cp (cq (csq h.self_of_nhds z) a) b))
  coefficientsSmooth z a b := cp (cq (csq h.self_of_nhds z) b) a
  hermitian z := levHerm (nearSq h z) (realSq h z)
  additive z a b c := padd (qq (sq M) c) a b (x,z)
  linear z a b c := levLinear (sq M) (x,z) a b c
  reality z a b := by
    rw [omegaForm, map_mul, Complex.conj_I, map_sub,
      levHerm (nearSq h z) (realSq h z), levHerm (nearSq h z) (realSq h z)]
    ring
  alternating z a b := by unfold omegaForm; ring
  typeEleven z a b := by
    unfold omegaForm
    rw [levRotate (nearSq h z) (realSq h z), levRotate (nearSq h z) (realSq h z)]
  exactForm z := exactOmega (csq h.self_of_nhds z)
  closed z := closedOmega (nearSq h z)
  restriction := vertical h
  positive := verticalPositive h

/-- Local assertions of Example 4.17. Vanishing of the vertical
antiholomorphic derivative is the criterion of lem:curv_def_rel_hol. -/
structure ChartResult (M : V n → Op m) (x : V n) : Prop where
  kahler : RelativeKahlerAt M x
  inverseLeft : ∀ z, dualInv (M x) (M x z) = z
  inverseRight : ∀ z, M x (dualInv (M x) z) = z
  inverseSmooth : Reg (fun y => dualInv (M y)) x
  holomorphicDerivative : ∀ i j u, pp (fun t => entry (M t) i j) u x = entry (pp M u x) i j
  barredDerivative : ∀ i j u, qq (fun t => entry (M t) i j) u x = entry (qq M u x) i j
  mixedDerivative : ∀ i j u v,
    pp (qq (fun t => entry (M t) i j) v) u x = entry (pp (qq M v) u x) i j
  blocks : ∀ z a b, levi (sq M) a b (x,z) = common M x z a b + hessianBlock M x z a b
  commonFormula : ∀ z a b, common M x z a b =
    (∑ j, (∑ i, entry (M x) i j * a.2 i) * conj (b.2 j)) +
    (∑ j, (∑ i, entry (qq M b.1 x) i j * a.2 i) * conj (z j)) +
    (∑ j, (∑ i, entry (pp M a.1 x) i j * z i) * conj (b.2 j))
  hessianFormula : ∀ z a b, hessianBlock M x z a b =
    ∑ j, (∑ i, entry (pp (qq M b.1) a.1 x) i j * z i) * conj (z j)
  smoothConnection : ∀ u, Reg (fun y => theta M y u) x
  typeTen : ∀ (c : ℂ) u, theta M x (c • u) = c • theta M x u
  chernMatrix : ∀ u z, oneForm M x u z = dualInv (M x) (pp M u x z)
  chernEntries : ∀ u c a, entry (theta M x u) c a =
    ∑ b, entry (dualInv (M x)) b a * entry (pp M u x) c b
  compatibility : ∀ u z w, dr (fun y => slot (M y z) w) u x =
    slot (M x (oneForm M x u z)) w + slot (M x z) (oneForm M x u w)
  uniqueness : ∀ B : Form n m, (∀ u z, B (I • u) z = I • B u z) →
    (∀ u z w, dr (fun y => slot (M y z) w) u x =
      slot (M x (B u z)) w + slot (M x z) (B u w)) → B = oneForm M x
  smoothSlope : ∀ z u, Reg (fun p : X n m => gamma M p.1 u p.2) (x,z)
  horizontal : ∀ z a, (∀ w, omegaForm (sq M) a (0,w) (x,z) = 0) ↔
    a.2 = gamma M x a.1 z
  induced : ∀ u z, -(plus (oneForm M x) u z) = gamma M x u z
  orthogonalInduced : ∀ z a, (∀ w, omegaForm (sq M) a (0,w) (x,z) = 0) ↔
    a.2 = -(plus (oneForm M x) a.1 z)
  barredPart : ∀ u z, minus (oneForm M x) u z = 0
  coefficients : ∀ u z a, gamma M x u z a =
    -(∑ b, entry (dualInv (M x)) b a * (∑ c, entry (pp M u x) c b * z c))
  fiberHolomorphic : ∀ u z, DifferentiableAt ℂ (gamma M x u) z
  relativelyHolomorphic : ∀ u z v, qq (gamma M x u) v z = 0
  lifting : Lifting x (almost (oneForm M x)) id
  connectionProjection : ∀ z a b, connForm M x z a b =
    omegaForm (sq M) (0,vert M x z a) (0,vert M x z b) (x,z)
  connectionSmooth : ∀ z a b, Reg (fun p : X n m => connForm M p.1 p.2 a b) (x,z)
  wedgeExpansion : ∀ z a b, completed M x z a b =
    slot (M x a.2) b.2 - slot (M x a.2) (gamma M x b.1 z) -
      slot (M x (gamma M x a.1 z)) b.2 +
      slot (M x (gamma M x a.1 z)) (gamma M x b.1 z)
  substitutedExpansion : ∀ z a b, completed M x z a b =
    common M x z a b + productBlock M x z a b
  productFormula : ∀ z a b, productBlock M x z a b =
    ∑ j, (∑ i, entry (qq M b.1 x) i j *
      (∑ k, entry (dualInv (M x)) k i * (∑ l, entry (pp M a.1 x) l k * z l))) *
      conj (z j)
  curvatureType : CurvatureType M x
  difference : ∀ z a b, omegaForm (sq M) a b (x,z) - connForm M x z a b =
    I * ((hessianBlock M x z a b - productBlock M x z a b) -
      (hessianBlock M x z b a - productBlock M x z b a))
  pairing : ∀ z a b, omegaForm (sq M) a b (x,z) - connForm M x z a b =
    -I * slot (M x (curvature M x a.1 b.1 z)) z

private theorem chartResult (h : NearGood M x) : ChartResult M x where
  kahler := relativeKahler h
  inverseLeft := invLeft (bijMetric h.self_of_nhds)
  inverseRight := invRight (bijMetric h.self_of_nhds)
  inverseSmooth := invSmooth h
  holomorphicDerivative := pentry h.self_of_nhds.smooth
  barredDerivative := qentry h.self_of_nhds.smooth
  mixedDerivative := pqentry h
  blocks := squaredNormBlocks h
  commonFormula z a b := by simp only [common, coordPair]
  hessianFormula z a b := coordPair (pp (qq M b.1) a.1 x) z z
  smoothConnection := ctheta h
  typeTen := thetaScalar M x
  chernMatrix _ _ := rfl
  chernEntries u c a := coordOp (dualInv (M x)) (pp M u x (basisVec c)) a
  compatibility := metricCompatible h
  uniqueness := uniqueChern h
  smoothSlope := cgamma h
  horizontal := orthogonalGraph h
  induced := plusGamma M x
  orthogonalInduced z a := by
    rw [plusGamma]
    exact orthogonalGraph h z a
  barredPart := minusZero M x
  coefficients := gammaCoord M x
  fiberHolomorphic u _ := (-theta M x u).differentiableAt
  relativelyHolomorphic := relativeHol M x
  lifting := lifting10 x (oneForm M x)
  connectionProjection := connectionProjection h
  connectionSmooth z a b := cscale I ((ccompleted h z a b).sub (ccompleted h z b a))
  wedgeExpansion := completedWedge M x
  substitutedExpansion := completedBlocks h
  productFormula := productCoordinates M x
  curvatureType := curvatureType h
  difference := expandedDifference h
  pairing := curvaturePairing h

end LocalConclusions

section Bundle

universe u v w

variable {n m : ℕ} {S : Type u} [TopologicalSpace S] [T2Space S]
  [SecondCountableTopology S] {E : S → Type v}
  [∀ s, AddCommGroup (E s)] [∀ s, Module ℂ (E s)] {ι : Type w}
  {A : Atlas n m S E ι}

/-- The total-space transition in product coordinates. -/
def changeCoord (A : Atlas n m S E ι) (i j : ι) (p : X n m) : X n m :=
  (A.chart j ((A.chart i).symm p.1), gauge A i j ((A.chart i).symm p.1) p.2)

/-- Holomorphicity of the product transitions, including the base component. -/
def HolomorphicAtlas (A : Atlas n m S E ι) : Prop :=
  ∀ i j s, s ∈ (A.chart i).source → s ∈ (A.chart j).source → ∀ z : V m,
    ContDiffAt ℂ ∞ (changeCoord A i j) (A.chart i s,z)

/-- A Hermitian bundle metric in the given frames. -/
structure Metric (A : Atlas n m S E ι) where
  matrix : ι → V n → Op m
  good : ∀ i x, x ∈ (A.chart i).target → Good (matrix i) x
  change : ∀ i j s, s ∈ (A.chart i).source → s ∈ (A.chart j).source →
    ∀ z w, slot (matrix i (A.chart i s) z) w =
      slot (matrix j (A.chart j s) (gauge A i j s z)) (gauge A i j s w)

private theorem goodNear (h : Metric A) (i : ι) {x : V n}
    (hx : x ∈ (A.chart i).target) : NearGood (h.matrix i) x := by
  filter_upwards [(A.chart i).open_target.mem_nhds hx] with y hy
  exact h.good i y hy

private theorem goodSource (h : Metric A) (i : ι) {s : S}
    (hi : s ∈ (A.chart i).source) : NearGood (h.matrix i) (A.chart i s) :=
  goodNear h i ((A.chart i).map_source hi)

private theorem frameTransport (A : Atlas n m S E ι) (i j : ι) (s : S)
    (hi : s ∈ (A.chart i).source) (hj : s ∈ (A.chart j).source) (e : E s) :
    gauge A i j s (A.frame i s hi e) = A.frame j s hj e := by
  classical
  unfold gauge overlapMatrix
  rw [dif_pos (And.intro hi hj)]
  change A.frame j s hj ((A.frame i s hi).symm (A.frame i s hi e)) = _
  rw [LinearEquiv.symm_apply_apply]

private theorem gaugeOnto (A : Atlas n m S E ι) (i j : ι) (s : S)
    (hi : s ∈ (A.chart i).source) (hj : s ∈ (A.chart j).source) :
    Function.Surjective (gauge A i j s) := by
  intro z
  obtain ⟨e,he⟩ := (A.frame j s hj).surjective z
  exact ⟨A.frame i s hi e, (frameTransport A i j s hi hj e).trans he⟩

/-- The squared norm on the actual fibers. The following frame formula
establishes independence of the chosen chart. -/
def phi (h : Metric A) (s : S) (e : E s) : ℝ :=
  let i := Classical.choose (A.cover s)
  let hi : s ∈ (A.chart i).source := Classical.choose_spec (A.cover s)
  (sq (h.matrix i) (A.chart i s,A.frame i s hi e)).re

private theorem realComplex (t : ℂ) (ht : conj t = t) : (t.re : ℂ) = t := by
  apply Complex.ext
  · rfl
  · rw [Complex.ofReal_im]
    have he := congrArg Complex.im ht
    rw [Complex.conj_im] at he
    have hz : (2 : ℝ) * t.im = 0 := by
      calc
        _ = t.im + t.im := two_mul _
        _ = -t.im + t.im := congrArg (fun a : ℝ => a + t.im) he.symm
        _ = 0 := neg_add_cancel _
    exact ((mul_eq_zero.mp hz).resolve_left (by norm_num)).symm

theorem phiInFrame (h : Metric A) (i : ι) (s : S)
    (hi : s ∈ (A.chart i).source) (e : E s) :
    (phi h s e : ℂ) = sq (h.matrix i) (A.chart i s,A.frame i s hi e) := by
  let j := Classical.choose (A.cover s)
  let hj : s ∈ (A.chart j).source := Classical.choose_spec (A.cover s)
  let z := A.frame j s hj e
  have hr : conj (sq (h.matrix j) (A.chart j s,z)) = sq (h.matrix j) (A.chart j s,z) :=
    (goodSource h j hj).self_of_nhds.herm z z
  have he := h.change j i s hj hi (A.frame j s hj e) (A.frame j s hj e)
  rw [frameTransport A j i s hj hi e] at he
  exact (realComplex _ hr).trans he

private theorem overlapNear (A : Atlas n m S E ι) (i j : ι) (s : S)
    (hi : s ∈ (A.chart i).source) (hj : s ∈ (A.chart j).source) (z : V m) :
    ∀ᶠ p : X n m in 𝓝 (A.chart i s,z), p.1 ∈ (A.chart i).target ∧
      (A.chart i).symm p.1 ∈ (A.chart j).source := by
  have hx := (A.chart i).map_source hi
  have hy : (A.chart i).symm (A.chart i s) ∈ (A.chart j).source := by
    rw [(A.chart i).left_inv hi]
    exact hj
  have h₁ : ∀ᶠ y in 𝓝 (A.chart i s), y ∈ (A.chart i).target :=
    (A.chart i).open_target.mem_nhds hx
  have h₂ : ∀ᶠ t in 𝓝 ((A.chart i).symm (A.chart i s)), t ∈ (A.chart j).source :=
    (A.chart j).open_source.mem_nhds hy
  have h₃ := ((A.chart i).symm.continuousAt hx).eventually h₂
  exact (cfst (A.chart i s,z)).continuousAt.eventually (h₁.and h₃)

private theorem changeValue (A : Atlas n m S E ι) (i j : ι) (s : S)
    (hi : s ∈ (A.chart i).source) (z : V m) :
    changeCoord A i j (A.chart i s,z) = (A.chart j s,gauge A i j s z) := by
  simp only [changeCoord, (A.chart i).left_inv hi]

/-- The differential of the transition (s,z) ↦ (s',G(s)z). -/
def tangentChange (A : Atlas n m S E ι) (i j : ι) (s : S) (z : V m)
    (a : X n m) : X n m :=
  (jac A i j s a.1, dGauge A i j s a.1 z + gauge A i j s a.2)

private theorem tangentFormula (H : HolomorphicAtlas A) (i j : ι) (s : S)
    (hi : s ∈ (A.chart i).source) (hj : s ∈ (A.chart j).source)
    (z : V m) (a : X n m) :
    fderiv ℂ (changeCoord A i j) (A.chart i s,z) a = tangentChange A i j s z a := by
  have ht := (H i j s hi hj z).differentiableAt (by simp)
  have hb : DifferentiableAt ℂ (fun t => A.chart j ((A.chart i).symm t)) (A.chart i s) :=
    A.hol i j s hi hj
  have hg : Reg (gaugeCurve A i j) (A.chart i s) := A.smooth i j s hi hj
  have hgp : Reg (fun p : X n m => gaugeCurve A i j p.1) (A.chart i s,z) :=
    cbase (gaugeCurve A i j) hg z
  rw [← dhol ht]
  apply Prod.ext
  · refine (dpost (ContinuousLinearMap.fst ℝ (V n) (V m)) (realDiff ht) a).symm.trans ?_
    change dr (fun p : X n m => A.chart j ((A.chart i).symm p.1)) a (A.chart i s,z) =
      jac A i j s a.1
    exact (dbase (A.chart i s,z) (realDiff hb) a).trans (dhol hb a.1)
  · refine (dpost (ContinuousLinearMap.snd ℝ (V n) (V m)) (realDiff ht) a).symm.trans ?_
    change dr (fun p : X n m => gaugeCurve A i j p.1 p.2) a (A.chart i s,z) =
      dGauge A i j s a.1 z + gauge A i j s a.2
    rw [dapp (diff hgp) (diff (csnd (A.chart i s,z))),
      dbase (A.chart i s,z) (diff hg), dsnd]
    change dGauge A i j s a.1 z + gauge A i j ((A.chart i).symm (A.chart i s)) a.2 = _
    rw [(A.chart i).left_inv hi]

/-- Identification with the tangent transition in Example 2.17. -/
private theorem differentialStep (H : HolomorphicAtlas A) (i j : ι) (s : S)
    (hi : s ∈ (A.chart i).source) (hj : s ∈ (A.chart j).source)
    (z : V m) (a : X n m) :
    fderiv ℂ (changeCoord A i j) (A.chart i s,z) a = step A i j s z a := by
  have ht := (H i j s hi hj z).differentiableAt (by simp)
  have hb := A.hol i j s hi hj
  rw [← dhol ht]
  apply Prod.ext
  · refine (dpost (ContinuousLinearMap.fst ℝ (V n) (V m)) (realDiff ht) a).symm.trans ?_
    change dr (fun p : X n m => A.chart j ((A.chart i).symm p.1)) a (A.chart i s,z) =
      jac A i j s a.1
    exact (dbase (A.chart i s,z) (realDiff hb) a).trans (dhol hb a.1)
  · exact (dpost (ContinuousLinearMap.snd ℝ (V n) (V m)) (realDiff ht) a).symm

private theorem tangentVertical (A : Atlas n m S E ι) (i j : ι) (s : S) (z w : V m) :
    tangentChange A i j s z (0,w) = (0,gauge A i j s w) := by
  simp [tangentChange, dGauge]

private theorem leviOverlap (H : HolomorphicAtlas A) (h : Metric A)
    (i j : ι) (s : S) (hi : s ∈ (A.chart i).source) (hj : s ∈ (A.chart j).source)
    (z : V m) (a b : X n m) :
    levi (sq (h.matrix i)) a b (A.chart i s,z) =
      levi (sq (h.matrix j)) (tangentChange A i j s z a) (tangentChange A i j s z b)
        (A.chart j s,gauge A i j s z) := by
  have hn := overlapNear A i j s hi hj z
  have e : sq (h.matrix i) =ᶠ[𝓝 (A.chart i s,z)]
      (fun p => sq (h.matrix j) (changeCoord A i j p)) := by
    filter_upwards [hn] with p hp
    have he := h.change i j ((A.chart i).symm p.1)
      ((A.chart i).map_target hp.1) hp.2 p.2 p.2
    rw [(A.chart i).right_inv hp.1] at he
    exact he
  have ht : ∀ᶠ p in 𝓝 (A.chart i s,z), DifferentiableAt ℂ (changeCoord A i j) p := by
    filter_upwards [hn] with p hp
    have he := H i j ((A.chart i).symm p.1) ((A.chart i).map_target hp.1) hp.2 p.2
    rw [(A.chart i).right_inv hp.1] at he
    exact he.differentiableAt (by simp)
  have hf : ∀ᶠ y in 𝓝 (changeCoord A i j (A.chart i s,z)), Reg (sq (h.matrix j)) y := by
    rw [changeValue A i j s hi]
    exact nearSq (goodSource h j hj) _
  have r := leviChange (csq (goodSource h i hi).self_of_nhds z) hf
    (H i j s hi hj z) ht e a b
  rw [changeValue A i j s hi, tangentFormula H i j s hi hj,
    tangentFormula H i j s hi hj] at r
  exact r

private theorem vertOverlap (H : HolomorphicAtlas A) (h : Metric A)
    (i j : ι) (s : S) (hi : s ∈ (A.chart i).source) (hj : s ∈ (A.chart j).source)
    (z : V m) (a : X n m) :
    vert (h.matrix j) (A.chart j s) (gauge A i j s z) (tangentChange A i j s z a) =
      gauge A i j s (vert (h.matrix i) (A.chart i s) z a) := by
  let v := vert (h.matrix j) (A.chart j s) (gauge A i j s z) (tangentChange A i j s z a)
  let w := gauge A i j s (vert (h.matrix i) (A.chart i s) z a)
  have gi := goodSource h i hi
  have gj := goodSource h j hj
  have e (b : V m) : slot (h.matrix j (A.chart j s) v) (gauge A i j s b) =
      slot (h.matrix j (A.chart j s) w) (gauge A i j s b) := by
    dsimp only [v,w]
    rw [← h.change i j s hi hj, ← mixed gj, ← mixed gi,
      leviOverlap H h i j s hi hj, tangentVertical]
  change v = w
  by_contra hn
  have hp := gj.self_of_nhds.pos (v - w) (sub_ne_zero.mpr hn)
  obtain ⟨b,hb⟩ := gaugeOnto A i j s hi hj (v - w)
  have ee := e b
  rw [hb] at ee
  rw [map_sub, ssl, ee, sub_self] at hp
  simp at hp

private theorem completedOverlap (H : HolomorphicAtlas A) (h : Metric A)
    (i j : ι) (s : S) (hi : s ∈ (A.chart i).source) (hj : s ∈ (A.chart j).source)
    (z : V m) (a b : X n m) :
    completed (h.matrix i) (A.chart i s) z a b =
      completed (h.matrix j) (A.chart j s) (gauge A i j s z)
        (tangentChange A i j s z a) (tangentChange A i j s z b) := by
  unfold completed
  rw [vertOverlap H h i j s hi hj, vertOverlap H h i j s hi hj,
    h.change i j s hi hj]

/-- The Chern connection. Its frame transformation law follows from
tensoriality of the Levi form and uniqueness of the vertical projection. -/
def chern (H : HolomorphicAtlas A) (h : Metric A) : Connection A where
  form i := oneForm (h.matrix i)
  smooth := by
    intro i s hi u
    have e := cpost (restrictOp m) (ctheta (goodSource h i hi) u)
    exact e
  law := by
    intro i j s hi hj z u
    have e := vertOverlap H h i j s hi hj z (u,0)
    change (dGauge A i j s u z + gauge A i j s 0) -
      (-theta (h.matrix j) (A.chart j s) (jac A i j s u) (gauge A i j s z)) =
      gauge A i j s (0 - (-theta (h.matrix i) (A.chart i s) u z)) at e
    change dGauge A i j s u z +
      theta (h.matrix j) (A.chart j s) (jac A i j s u) (gauge A i j s z) =
      gauge A i j s (theta (h.matrix i) (A.chart i s) u z)
    simp only [map_zero, add_zero, sub_neg_eq_add, zero_add] at e
    exact e

/- Polarization for arbitrary complex sesquilinear forms allows us to
recover the full curvature endomorphism from its diagonal pairing. -/
private theorem diagonalDetermines {M : V n → Op m} {x : V n} (g : Good M x)
    (G L R : Mat m) (hs : Function.Surjective G)
    (hd : ∀ z, slot (M x (L z)) (G z) = slot (M x (R z)) (G z)) :
    ∀ z, L z = R z := by
  let T : Mat m := (M x).toLinearMap.comp (L - R)
  have hz (z : V m) : slot (T z) (G z) = 0 := by
    change slot (M x (L z - R z)) (G z) = 0
    rw [map_sub, ssl, hd, sub_self]
  have ha (z w : V m) : slot (T z) (G w) + slot (T w) (G z) = 0 := by
    have e := hz (z + w)
    rw [map_add, map_add, sal, sar, sar, hz, hz, zero_add, add_zero] at e
    exact e
  have hb (z w : V m) : slot (T z) (G w) = 0 := by
    have e := ha z (I • w)
    have hn : slot (T w) (G z) = -slot (T z) (G w) := by
      rw [← sub_eq_zero, sub_neg_eq_add, ha]
    rw [map_smul, map_smul, scr, scl, Complex.conj_I, hn] at e
    have hel : (-2 * I) * slot (T z) (G w) = 0 := by
      calc
        _ = -I * slot (T z) (G w) + I * (-slot (T z) (G w)) := by ring
        _ = 0 := e
    exact (mul_eq_zero.mp hel).resolve_left (mul_ne_zero (by norm_num) Complex.I_ne_zero)
  intro z
  by_contra hn
  have hp := g.pos (L z - R z) (sub_ne_zero.mpr hn)
  obtain ⟨w,hw⟩ := hs (L z - R z)
  have he := hb z w
  rw [hw] at he
  change slot (M x (L z - R z)) (L z - R z) = 0 at he
  rw [he] at hp
  simp at hp

private theorem curvatureOverlap (H : HolomorphicAtlas A) (h : Metric A)
    (i j : ι) (s : S) (hi : s ∈ (A.chart i).source) (hj : s ∈ (A.chart j).source)
    (u v : V n) : ∀ z,
    gauge A i j s (f11 (h.matrix i) (A.chart i s) u v z) =
      f11 (h.matrix j) (A.chart j s) (jac A i j s u) (jac A i j s v) (gauge A i j s z) := by
  let G := gauge A i j s
  let L := G.comp (f11 (h.matrix i) (A.chart i s) u v).toLinearMap
  let R := (f11 (h.matrix j) (A.chart j s) (jac A i j s u)
    (jac A i j s v)).toLinearMap.comp G
  have gi := goodSource h i hi
  have gj := goodSource h j hj
  apply diagonalDetermines gj.self_of_nhds G L R (gaugeOnto A i j s hi hj)
  intro z
  have e₁ := defect gi z (u,0) (v,0)
  have e₂ := defect gj (G z) (tangentChange A i j s z (u,0))
    (tangentChange A i j s z (v,0))
  rw [leviOverlap H h i j s hi hj, completedOverlap H h i j s hi hj] at e₁
  have he := neg_inj.mp (e₁.symm.trans e₂)
  exact (h.change i j s hi hj (f11 (h.matrix i) (A.chart i s) u v z) z).symm.trans he

/-- Compatibility of the potential, the two forms, the horizontal
projection and the End(E)-valued curvature on frame overlaps. -/
structure OverlapResult (h : Metric A) (i j : ι) (s : S) : Prop where
  normInFrame : ∀ (hi : s ∈ (A.chart i).source) (e : E s),
    (phi h s e : ℂ) = sq (h.matrix i) (A.chart i s,A.frame i s hi e)
  potential : ∀ z, sq (h.matrix i) (A.chart i s,z) =
    sq (h.matrix j) (A.chart j s,gauge A i j s z)
  tangent : ∀ z a, fderiv ℂ (changeCoord A i j) (A.chart i s,z) a =
    tangentChange A i j s z a
  bundleTangent : ∀ z a, fderiv ℂ (changeCoord A i j) (A.chart i s,z) a =
    step A i j s z a
  leviTensor : ∀ z a b, levi (sq (h.matrix i)) a b (A.chart i s,z) =
    levi (sq (h.matrix j)) (tangentChange A i j s z a) (tangentChange A i j s z b)
      (A.chart j s,gauge A i j s z)
  omega : ∀ z a b, omegaForm (sq (h.matrix i)) a b (A.chart i s,z) =
    omegaForm (sq (h.matrix j)) (tangentChange A i j s z a) (tangentChange A i j s z b)
      (A.chart j s,gauge A i j s z)
  projection : ∀ z a, vert (h.matrix j) (A.chart j s) (gauge A i j s z)
    (tangentChange A i j s z a) = gauge A i j s (vert (h.matrix i) (A.chart i s) z a)
  omegaConnection : ∀ z a b, connForm (h.matrix i) (A.chart i s) z a b =
    connForm (h.matrix j) (A.chart j s) (gauge A i j s z)
      (tangentChange A i j s z a) (tangentChange A i j s z b)
  endomorphismCurvature : ∀ u v z, gauge A i j s (f11 (h.matrix i) (A.chart i s) u v z) =
    f11 (h.matrix j) (A.chart j s) (jac A i j s u) (jac A i j s v) (gauge A i j s z)

private theorem overlapResult (H : HolomorphicAtlas A) (h : Metric A)
    (i j : ι) (s : S) (hi : s ∈ (A.chart i).source) (hj : s ∈ (A.chart j).source) :
    OverlapResult h i j s where
  normInFrame := phiInFrame h i s
  potential z := h.change i j s hi hj z z
  tangent := tangentFormula H i j s hi hj
  bundleTangent := differentialStep H i j s hi hj
  leviTensor := leviOverlap H h i j s hi hj
  omega z a b := by
    unfold omegaForm
    rw [leviOverlap H h i j s hi hj, leviOverlap H h i j s hi hj]
  projection := vertOverlap H h i j s hi hj
  omegaConnection z a b := by
    unfold connForm
    rw [completedOverlap H h i j s hi hj, completedOverlap H h i j s hi hj]
  endomorphismCurvature := curvatureOverlap H h i j s hi hj

/-- Example 4.17. The Chern connection of the holomorphic bundle with
its Hermitian metric induces the orthogonal lift of i∂∂̄|z|².
The chart assertions include positivity, closedness, relative
holomorphicity, the two block expansions and the curvature pairing.
The overlap identities give the global forms and curvature in the
bundle atlas. Example 2.17 supplies the global splittings and quotient
compatibility for the Chern connection constructed here. -/
theorem example417 (H : HolomorphicAtlas A) (h : Metric A) :
    ∃ D : Connection A,
      (∀ i, D.form i = oneForm (h.matrix i)) ∧
      (∀ s (e : E s), GlobalAt D s e) ∧
      QuotientGluing D ∧
      (∀ i s, s ∈ (A.chart i).source → LocalResult (D.form i) (A.chart i s)) ∧
      (∀ i x, x ∈ (A.chart i).target → ChartResult (h.matrix i) x) ∧
      (∀ i j s, s ∈ (A.chart i).source → s ∈ (A.chart j).source → OverlapResult h i j s) := by
  let D := chern H h
  have lift := NzLean.ComplexGeometry.BundleLift.example217 D
  refine ⟨D, fun _ => rfl, lift.1, lift.2.1, lift.2.2.2.2.1, ?_, ?_⟩
  · intro i x hx
    exact chartResult (goodNear h i hx)
  · intro i j s hi hj
    exact overlapResult H h i j s hi hj

end Bundle

end NzLean.RelativelyKahlerFibrations.NormSquare417

end
