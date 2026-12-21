import NonlinearBKNMorphism.Geometry.Mabuchi.KahlerVolumeLieDerivative
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension

noncomputable section

open Filter
open scoped ContDiff Topology BigOperators
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative

namespace ComplexFiberBundle.Geometry.Mabuchi.IntegralTransport

/- Real frames for the alternating formula for ωⁿ/n! used in the
   Mabuchi calculation of Li–Sheng, §5, near Proposition 5.27. -/

abbrev AxisIndex (n : ℕ) := Fin n × Bool

variable {n : ℕ}

def realAxes (n : ℕ) : RealCoord n ≃L[ℝ] Coord n :=
  let e : RealCoord n ≃ₗ[ℝ] Coord n :=
    { toFun := complexify
      invFun := fun z j => if j.2 = true then (z j.1).im else (z j.1).re
      map_add' := by
        intro x y
        funext i
        simp [complexify, add_mul] <;> ring
      map_smul' := by
        intro a x
        funext i
        simp [complexify, Complex.real_smul, mul_add, mul_assoc] <;> ring
      left_inv := by
        intro x
        funext j
        rcases j with ⟨i,b⟩
        cases b <;> simp [complexify, Complex.mul_re, Complex.mul_im]
      right_inv := by
        intro z
        funext i
        exact Complex.re_add_im (z i) }
  e.toContinuousLinearEquiv

lemma realAxes_apply (x : RealCoord n) : realAxes n x = complexify x := rfl

def basisRay (i : AxisIndex n) : RealCoord n := Pi.single i 1

lemma basisRay_apply (i j : AxisIndex n) :
    basisRay i j = if j = i then 1 else 0 := by
  simp [basisRay, Pi.single_apply]

lemma realAxes_ray (i : AxisIndex n) : realAxes n (basisRay i) = axis i := by
  funext k
  rcases i with ⟨j,b⟩
  cases b <;> by_cases h : k = j <;>
    simp [realAxes_apply, complexify, basisRay_apply, axis, h]

lemma axes_inverse (i : AxisIndex n) : (realAxes n).symm (axis i) = basisRay i := by
  rw [← realAxes_ray, ContinuousLinearEquiv.symm_apply_apply]

lemma expandReal (v : RealCoord n) :
    (∑ i : AxisIndex n, v i • basisRay i) = v := by
  funext j
  simp [Finset.sum_apply, basisRay_apply, Pi.smul_apply]

lemma expandCoord (v : Coord n) :
    (∑ i : AxisIndex n, (realAxes n).symm v i • axis i) = v := by
  have h := congrArg (realAxes n) (expandReal ((realAxes n).symm v))
  simpa only [map_sum, map_smul, realAxes_ray,
    ContinuousLinearEquiv.apply_symm_apply] using h

lemma covEval (l : Coord n →L[ℝ] ℝ) (v : Coord n) :
    l v = ∑ i : AxisIndex n, (realAxes n).symm v i * l (axis i) := by
  have h := congrArg l (expandCoord v)
  simpa only [map_sum, map_smul, smul_eq_mul] using h.symm

section Smooth

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma smoothSum {ι : Type*} {x : E} (s : Finset ι) (f : ι → E → F)
    (h : ∀ i, ContDiffAt ℝ ∞ (f i) x) :
    ContDiffAt ℝ ∞ (fun y => ∑ i ∈ s, f i y) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using
      (show ContDiffAt ℝ ∞ (fun _ : E => (0 : F)) x from contDiffAt_const)
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

lemma smoothProduct {ι : Type*} {x : E} (s : Finset ι) (f : ι → E → ℝ)
    (h : ∀ i, ContDiffAt ℝ ∞ (f i) x) :
    ContDiffAt ℝ ∞ (fun y => ∏ i ∈ s, f i y) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty] using
      (show ContDiffAt ℝ ∞ (fun _ : E => (1 : ℝ)) x from contDiffAt_const)
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (h i).mul ih

lemma clmAt (L : E →L[ℝ] F) (x : E) : ContDiffAt ℝ ∞ L x :=
  L.contDiff.contDiffAt

lemma dSmooth {f : E → F} {x : E} (hf : ContDiffAt ℝ ∞ f x) :
    ContDiffAt ℝ ∞ (fderiv ℝ f) x :=
  hf.fderiv_right (by simp)

lemma curveCompD (f : ℝ → E) (g : E → F) {v : E} {L : E →L[ℝ] F} {t : ℝ}
    (hf : HasDerivAt f v t) (hg : HasFDerivAt g L (f t)) :
    HasDerivAt (fun s => g (f s)) (L v) t :=
  HasFDerivAt.comp_hasDerivAt t hg hf

end Smooth

lemma coeffSmooth (A : Bilinear n) :
    ContDiffAt ℝ ∞ (volumeCoefficient (m := n)) A := by
  have hid : ContDiffAt ℝ ∞ (fun B : Bilinear n => B) A := contDiffAt_id
  unfold volumeCoefficient
  simp only [div_eq_mul_inv]
  refine ContDiffAt.mul ?_ contDiffAt_const
  apply smoothSum
  intro σ
  refine ContDiffAt.mul contDiffAt_const ?_
  apply smoothProduct
  intro i
  exact (hid.clm_apply contDiffAt_const).clm_apply contDiffAt_const

lemma detCols {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) :
    M.det = ∑ σ : Equiv.Perm ι, ((Equiv.Perm.sign σ : ℤ) : ℝ) *
      ∏ i, M (σ i) i := by
  classical
  simpa only [Units.smul_def, zsmul_eq_mul] using Matrix.det_apply M

private lemma detRows {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) :
    M.det = ∑ σ : Equiv.Perm ι, ((Equiv.Perm.sign σ : ℤ) : ℝ) *
      ∏ i, M i (σ i) := by
  simpa only [Matrix.det_transpose, Matrix.transpose_apply] using detCols M.transpose

lemma smoothDet {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype ι] [DecidableEq ι] {x : E} (M : E → Matrix ι ι ℝ)
    (h : ∀ i j, ContDiffAt ℝ ∞ (fun y => M y i j) x) :
    ContDiffAt ℝ ∞ (fun y => (M y).det) x := by
  simp only [detCols]
  apply smoothSum
  intro σ
  refine ContDiffAt.mul contDiffAt_const ?_
  apply smoothProduct
  intro i
  exact h _ _

def frameMatrix (P : Coord n →L[ℝ] Coord n) :
    Matrix (AxisIndex n) (AxisIndex n) ℝ :=
  Matrix.of fun i j => (realAxes n).symm (P (axis j)) i

lemma frameId (n : ℕ) : frameMatrix (ContinuousLinearMap.id ℝ (Coord n)) = 1 := by
  ext i j
  change (realAxes n).symm (axis j) i = _
  rw [axes_inverse, basisRay_apply, Matrix.one_apply]

private def picked (M : Matrix (AxisIndex n) (AxisIndex n) ℝ)
    (k : Fin n → AxisIndex n × AxisIndex n) : Matrix (AxisIndex n) (AxisIndex n) ℝ :=
  Matrix.of fun i j => M (if i.2 = true then (k i.1).2 else (k i.1).1) j

private lemma picked_mul (M : Matrix (AxisIndex n) (AxisIndex n) ℝ)
    (k : Fin n → AxisIndex n × AxisIndex n) : picked M k = picked 1 k * M := by
  ext i j
  simp [picked, Matrix.mul_apply, Matrix.one_apply, ite_mul]

private lemma pairExpansion (A : Bilinear n) (P : Coord n →L[ℝ] Coord n)
    (a b : AxisIndex n) :
    A (P (axis a)) (P (axis b)) =
      ∑ q : AxisIndex n × AxisIndex n,
        (frameMatrix P q.1 a * frameMatrix P q.2 b) * A (axis q.1) (axis q.2) := by
  rw [Fintype.sum_prod_type]
  calc
    _ = ∑ i : AxisIndex n, frameMatrix P i a * A (axis i) (P (axis b)) :=
      covEval (A.flip (P (axis b))) (P (axis a))
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      rw [covEval (A (axis i)) (P (axis b)), Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      exact (mul_assoc _ _ _).symm

private lemma prodAll {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (f : ι → κ → ℝ) :
    (∏ i, ∑ j, f i j) = ∑ k : ι → κ, ∏ i, f i (k i) := by
  classical
  first
  | exact Fintype.prod_sum f
  | rw [Finset.prod_univ_sum]; simp

private lemma volumeExpansion (A : Bilinear n) (P : Coord n →L[ℝ] Coord n) :
    volumeCoefficient (frameForm A P) =
      (∑ k : Fin n → AxisIndex n × AxisIndex n,
        (picked (frameMatrix P) k).det * ∏ i : Fin n, A (axis (k i).1) (axis (k i).2)) /
        ((2 : ℝ)^n * (n.factorial : ℝ)) := by
  classical
  unfold volumeCoefficient
  apply congrArg (fun a : ℝ => a / ((2 : ℝ)^n * (n.factorial : ℝ)))
  simp only [frameForm_apply, pairExpansion, prodAll, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  rw [detRows, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro σ _
  have hp : (∏ j : AxisIndex n, picked (frameMatrix P) k j (σ j)) =
      ∏ i : Fin n, frameMatrix P (k i).1 (σ (i,false)) *
        frameMatrix P (k i).2 (σ (i,true)) := by
    rw [Fintype.prod_prod_type]
    apply Finset.prod_congr rfl
    intro i _
    have hb : (Finset.univ : Finset Bool) = {false,true} := by
      ext b
      cases b <;> simp
    rw [hb]
    simp [picked]
  rw [Finset.prod_mul_distrib, hp]
  exact (mul_assoc _ _ _).symm

/-- Evaluation of the imported alternating sum on an arbitrary real frame. -/
theorem volumeInFrame (A : Bilinear n) (P : Coord n →L[ℝ] Coord n) :
    volumeCoefficient (frameForm A P) = (frameMatrix P).det * volumeCoefficient A := by
  have hid : frameForm A (ContinuousLinearMap.id ℝ (Coord n)) = A := by
    apply ContinuousLinearMap.ext
    intro a
    apply ContinuousLinearMap.ext
    intro b
    rfl
  have he := volumeExpansion A (ContinuousLinearMap.id ℝ (Coord n))
  rw [hid, frameId] at he
  rw [volumeExpansion, he, ← mul_div_assoc]
  apply congrArg (fun a : ℝ => a / ((2 : ℝ)^n * (n.factorial : ℝ)))
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [picked_mul, Matrix.det_mul]
  ring

lemma moveOther {ι : Type*} {σ : Equiv.Perm ι} (hσ : σ ≠ 1) (i : ι) :
    ∃ j, j ≠ i ∧ σ j ≠ j := by
  classical
  by_contra h
  have hf (j : ι) (hj : j ≠ i) : σ j = j :=
    Classical.byContradiction (fun hn => h ⟨j,hj,hn⟩)
  apply hσ
  apply Equiv.ext
  intro j
  change σ j = j
  by_cases hj : j = i
  · subst j
    by_contra hn
    exact hn (σ.injective (hf (σ i) hn))
  exact hf j hj

private lemma sumD {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (d : ι → ℝ)
    (h : ∀ i, HasDerivAt (f i) (d i) 0) :
    HasDerivAt (fun t => ∑ i ∈ s, f i t) (∑ i ∈ s, d i) 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasDerivAt_const (0 : ℝ) (0 : ℝ)
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

lemma affineLineD {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a b : E) (t : ℝ) : HasDerivAt (fun s : ℝ => a + s • b) b t := by
  have h := (hasDerivAt_const t a).add
    ((hasDerivAt_id t).smul (hasDerivAt_const t b))
  simp only [one_smul,smul_zero,zero_add,add_zero] at h
  exact h

lemma affineLineSmooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a b : E) (t : ℝ) : ContDiffAt ℝ ∞ (fun s : ℝ => a + s • b) t := by
  have hi : ContDiffAt ℝ ∞ (fun s : ℝ => s) t := contDiffAt_id
  exact contDiffAt_const.add (hi.smul contDiffAt_const)

private lemma quadraticLineD {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a b c : E) : HasDerivAt (fun s : ℝ => a + s • b + (s*s) • c) b 0 := by
  have hi := hasDerivAt_id (0 : ℝ)
  have h := (affineLineD a b 0).add
    ((hi.mul hi).smul (hasDerivAt_const (0 : ℝ) c))
  simp only [id_eq,Pi.mul_apply,zero_mul,mul_zero,zero_add,add_zero,zero_smul,smul_zero] at h
  exact h

private lemma scalarLine (a b : ℝ) : HasDerivAt (fun s : ℝ => a + s*b) b 0 :=
  affineLineD a b 0

private lemma diagonalD {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    HasDerivAt (fun t : ℝ => ∏ i ∈ s, (1 + t * f i)) (∑ i ∈ s, f i) 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasDerivAt_const (0 : ℝ) (1 : ℝ)
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi,Finset.sum_insert hi]
    have h := (scalarLine 1 (f i)).mul ih
    simp only [zero_mul,add_zero,Finset.prod_const_one,mul_one,one_mul] at h
    exact h

private lemma offDiagonalD {ι : Type*} [Fintype ι] (p : ι → ℝ → ℝ)
    (hp : ∀ i, DifferentiableAt ℝ (p i) 0) (i j : ι) (hne : j ≠ i)
    (hi : p i 0 = 0) (hj : p j 0 = 0) :
    HasDerivAt (fun t => ∏ k, p k t) 0 0 := by
  classical
  have hd (s : Finset ι) : DifferentiableAt ℝ (fun t => ∏ k ∈ s, p k t) 0 := by
    induction s using Finset.induction_on with
    | empty => simp only [Finset.prod_empty]; exact differentiableAt_const _
    | @insert a s ha ih =>
      simp only [Finset.prod_insert ha]
      exact (hp a).mul ih
  have hm : j ∈ (Finset.univ : Finset ι).erase i := Finset.mem_erase.mpr ⟨hne,Finset.mem_univ _⟩
  have he : (fun t => ∏ k, p k t) = (fun t =>
      p i t * (p j t * ∏ k ∈ (Finset.univ.erase i).erase j, p k t)) := by
    funext t
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), ← Finset.mul_prod_erase _ _ hm]
  rw [he]
  have h := (hp i).hasDerivAt.mul
    ((hp j).hasDerivAt.mul (hd ((Finset.univ.erase i).erase j)).hasDerivAt)
  simp only [Pi.mul_apply,hi,hj,zero_mul,mul_zero,add_zero] at h
  exact h

def frameTrace (P : Coord n →L[ℝ] Coord n) : ℝ :=
  ∑ i : AxisIndex n, frameMatrix P i i

lemma frameDetD (P : Coord n →L[ℝ] Coord n) :
    HasDerivAt (fun s : ℝ =>
      (frameMatrix (ContinuousLinearMap.id ℝ (Coord n) + s • P)).det) (frameTrace P) 0 := by
  classical
  have hm (s : ℝ) (i j : AxisIndex n) :
      frameMatrix (ContinuousLinearMap.id ℝ (Coord n) + s • P) i j =
        (if i = j then 1 else 0) + s * frameMatrix P i j := by
    change (realAxes n).symm (axis j + s • P (axis j)) i = _
    rw [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, axes_inverse, basisRay_apply]
    rfl
  let p := fun (σ : Equiv.Perm (AxisIndex n)) (i : AxisIndex n) (s : ℝ) =>
    (if σ i = i then (1 : ℝ) else 0) + s * frameMatrix P (σ i) i
  let f := fun (σ : Equiv.Perm (AxisIndex n)) (s : ℝ) =>
    ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, p σ i s
  let d := fun σ : Equiv.Perm (AxisIndex n) => if σ = 1 then frameTrace P else 0
  have hd (σ) : HasDerivAt (f σ) (d σ) 0 := by
    by_cases hσ : σ = 1
    · subst σ
      simpa [f,p,d,frameTrace] using diagonalD Finset.univ (fun i => frameMatrix P i i)
    · have hx : ∃ i, σ i ≠ i := by
        by_contra h
        apply hσ
        apply Equiv.ext
        intro i
        exact Classical.byContradiction (fun hn => h ⟨i,hn⟩)
      obtain ⟨i,hi⟩ := hx
      obtain ⟨j,hji,hj⟩ := moveOther hσ i
      have hp (k) : DifferentiableAt ℝ (p σ k) 0 := (scalarLine _ _).differentiableAt
      have h0 := offDiagonalD (p σ) hp i j hji (by simp [p,hi]) (by simp [p,hj])
      simpa [f,d,hσ] using h0.const_mul ((Equiv.Perm.sign σ : ℤ) : ℝ)
  simp only [detCols, hm]
  simpa [f,p,d] using sumD Finset.univ f d hd

def firstFrame (A : Bilinear n) (P : Coord n →L[ℝ] Coord n) : Bilinear n :=
  A.comp P + (A.flip.comp P).flip

lemma firstFrame_apply (A : Bilinear n) (P : Coord n →L[ℝ] Coord n) (a b : Coord n) :
    firstFrame A P a b = A (P a) b + A a (P b) := rfl

set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2400000

/-- The differential of the top exterior power in a frame direction. -/
theorem dVolume_frame (A : Bilinear n) (P : Coord n →L[ℝ] Coord n) :
    fderiv ℝ volumeCoefficient A (firstFrame A P) = frameTrace P * volumeCoefficient A := by
  let L := fun s : ℝ => ContinuousLinearMap.id ℝ (Coord n) + s • P
  have he (s : ℝ) : frameForm A (L s) =
      A + s • firstFrame A P + (s*s) • frameForm A P := by
    apply ContinuousLinearMap.ext
    intro a
    apply ContinuousLinearMap.ext
    intro b
    change A (a + s • P a) (b + s • P b) =
      A a b + s * (A (P a) b + A a (P b)) + s*s*A (P a) (P b)
    simp only [map_add, map_smul, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, smul_eq_mul]
    ring
  have h0 : frameForm A (L 0) = A := by
    apply ContinuousLinearMap.ext
    intro a
    apply ContinuousLinearMap.ext
    intro b
    change A (a + (0 : ℝ) • P a) (b + (0 : ℝ) • P b) = A a b
    simp only [zero_smul,add_zero]
  have hd : HasDerivAt (fun s => frameForm A (L s)) (firstFrame A P) 0 := by
    simp only [he]
    exact quadraticLineD A (firstFrame A P) (frameForm A P)
  have hv : HasFDerivAt (volumeCoefficient (m := n)) (fderiv ℝ volumeCoefficient A)
      (frameForm A (L 0)) := by
    rw [h0]
    exact ((coeffSmooth A).differentiableAt (by simp)).hasFDerivAt
  have h := curveCompD (fun s => frameForm A (L s)) volumeCoefficient hd hv
  simp only [volumeInFrame] at h
  exact h.unique ((frameDetD P).mul_const (volumeCoefficient A))

end ComplexFiberBundle.Geometry.Mabuchi.IntegralTransport
end
