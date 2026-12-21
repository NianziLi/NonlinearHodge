import NonlinearBKNMorphism.Analysis.HarmonicMaps.EquivariantDensityVariation
import NonlinearBKNMorphism.Analysis.HarmonicMaps.CutoffPotentials
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Positivity

/-!
Li–Sheng, arXiv 2602.13838v3, §5, proof of Proposition 5.27.
We compute the covariant chain rule in the graph coordinates of the
normalized potentials, keeping the ambient index lowered. The source
connection is included through the divergence form of its metric trace.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff Manifold BigOperators
open NzLean.NonlinearHarmonicMetrics.ImmersionSecondFormNormality
open ComplexFiberBundle.Analysis.HarmonicMaps.Dirichlet

set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2700000

namespace ComplexFiberBundle.Geometry.Mabuchi.Equivariant

section Chain

variable {E F X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup X] [NormedSpace ℝ X]

private lemma diffDerivative {f : E → F} {x : E} (h : ContDiffAt ℝ ∞ f x) :
    DifferentiableAt ℝ (fderiv ℝ f) x :=
  let h₁ : ContDiffAt ℝ 1 (fderiv ℝ f) x := h.fderiv_right (by simp)
  h₁.differentiableAt (by simp)

private lemma nearbyDifferentiable {f : E → F} {x : E}
    (h : ContDiffAt ℝ ∞ f x) : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y := by
  have h1 : ContDiffAt ℝ 1 f x := h.of_le (by simp)
  exact (h1.eventually (by simp)).mono fun _ hy => hy.differentiableAt (by simp)

private lemma secondChain (f : F → X) (u : E → F) (x : E)
    (hf : ContDiffAt ℝ ∞ f (u x)) (hu : ContDiffAt ℝ ∞ u x) (a b : E) :
    fderiv ℝ (fderiv ℝ (f ∘ u)) x a b =
      fderiv ℝ f (u x) (fderiv ℝ (fderiv ℝ u) x a b) +
      fderiv ℝ (fderiv ℝ f) (u x) (fderiv ℝ u x a) (fderiv ℝ u x b) := by
  have du := hu.differentiableAt (by simp)
  have germ : (fun y => fderiv ℝ (f ∘ u) y b) =ᶠ[𝓝 x]
      fun y => fderiv ℝ f (u y) (fderiv ℝ u y b) := by
    filter_upwards [nearbyDifferentiable hu,
      du.continuousAt.tendsto.eventually (nearbyDifferentiable hf)] with y hy hz
    exact congrArg (fun L : E →L[ℝ] X => L b)
      (hz.hasFDerivAt.comp y hy.hasFDerivAt).fderiv
  let B : (E →L[ℝ] X) →L[ℝ] X := ContinuousLinearMap.apply ℝ X b
  let D : (E →L[ℝ] F) →L[ℝ] F := ContinuousLinearMap.apply ℝ F b
  have hl := B.hasFDerivAt.comp x (diffDerivative (hf.comp x hu)).hasFDerivAt
  have hr := ((diffDerivative hf).hasFDerivAt.comp x du.hasFDerivAt).clm_apply
    (D.hasFDerivAt.comp x (diffDerivative hu).hasFDerivAt)
  have he := hl.fderiv.symm.trans (germ.fderiv_eq.trans hr.fderiv)
  have h := congrArg (fun L : E →L[ℝ] X => L a) he
  first | exact h | exact h.trans (add_comm _ _)

private lemma flatComposition (T : X →L[ℝ] RealBil X) (G : F → Musical F)
    (f : F → X) (u : E → F) (x : E)
    (hf : ContDiffAt ℝ ∞ f (u x)) (hu : ContDiffAt ℝ ∞ u x)
    (a b : E) (V : X) :
    covariantFlat T (f ∘ u) x a b V =
      T (f (u x)) (fderiv ℝ f (u x)
        (fderiv ℝ (fderiv ℝ u) x a b +
          intrinsic G (u x) (fderiv ℝ u x a) (fderiv ℝ u x b))) V +
      coordinateSecondFlat T f G (u x) (fderiv ℝ u x a) (fderiv ℝ u x b) V := by
  have h1 := ((hf.differentiableAt (by simp)).hasFDerivAt.comp x
    (hu.differentiableAt (by simp)).hasFDerivAt).fderiv
  have h2 := secondChain f u x hf hu a b
  simp only [coordinateSecondFlat, covariantFlat, h2, h1, Function.comp_apply,
    ContinuousLinearMap.comp_apply, map_add, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.sub_apply]
  ring

private lemma kindValue (T : X →L[ℝ] RealBil X) (a b c : X) :
    firstKind T a b c = (2 : ℝ)⁻¹ * (T a b c + T b a c - T c a b) := by
  first | rfl | simp [firstKind] <;> ring

private lemma kindAddLeft (T : X →L[ℝ] RealBil X) (a b c : X) :
    firstKind T (a + b) c = firstKind T a c + firstKind T b c := by
  apply ContinuousLinearMap.ext
  intro v
  simp only [kindValue, map_add, ContinuousLinearMap.add_apply]
  ring

private lemma kindAddRight (T : X →L[ℝ] RealBil X) (a b c : X) :
    firstKind T a (b + c) = firstKind T a b + firstKind T a c := by
  apply ContinuousLinearMap.ext
  intro v
  simp only [kindValue, map_add, ContinuousLinearMap.add_apply]
  ring

private lemma kindSmulLeft (T : X →L[ℝ] RealBil X) (r : ℝ) (a b : X) :
    firstKind T (r • a) b = r • firstKind T a b := by
  apply ContinuousLinearMap.ext
  intro v
  simp only [kindValue, map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

private lemma kindSmulRight (T : X →L[ℝ] RealBil X) (r : ℝ) (a b : X) :
    firstKind T a (r • b) = r • firstKind T a b := by
  apply ContinuousLinearMap.ext
  intro v
  simp only [kindValue, map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

private def pullbackSecond (T : X →L[ℝ] RealBil X) (f : F → X)
    (G : F → Musical F) (x : F) (L : E →L[ℝ] F) (V : X) :
    E →ₗ[ℝ] E →ₗ[ℝ] ℝ := by
  refine LinearMap.mk₂ ℝ
    (fun a b : E => coordinateSecondFlat T f G x (L a) (L b) V) ?_ ?_ ?_ ?_
  all_goals
    intros
    simp only [coordinateSecondFlat, covariantFlat, intrinsic, map_add, map_smul,
      kindAddLeft, kindAddRight, kindSmulLeft, kindSmulRight,
      ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.smul_apply, smul_eq_mul] <;> ring

end Chain

/-! The local potential calculation uses the same complex Hessian and
mixed determinants as the normalized graph in ImmersionSecondFormNormality.
In particular the normalization below does not require a choice of a
smooth inverse chart on the space of potentials. -/

namespace Potential

open scoped Classical

section Parameters

variable {E F X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup X] [NormedSpace ℝ X]

lemma rightDerivative {f : E → F → X} {x : E} {y : F}
    (h : ContDiffAt ℝ ∞ (Function.uncurry f) (x,y)) :
    ContDiffAt ℝ ∞ (Function.uncurry fun s => fderiv ℝ (f s)) (x,y) := by
  let g (r : E × F) := f r.1
  have hi : ContDiffAt ℝ ∞ (fun r : (E × F) × F => (r.1.1,r.2)) ((x,y),y) :=
    (contDiffAt_fst.comp _ contDiffAt_fst).prodMk contDiffAt_snd
  have hc : ContDiffAt ℝ ∞
      (Function.uncurry f ∘ (fun r : (E × F) × F => (r.1.1,r.2))) ((x,y),y) :=
    h.comp ((x,y),y) hi
  have hg : ContDiffAt ℝ ∞ (Function.uncurry g) ((x,y),y) := hc
  exact hg.fderiv contDiffAt_snd (by simp)

lemma leftDerivative {f : E → F → X} {x : E} {y : F}
    (h : ContDiffAt ℝ ∞ (Function.uncurry f) (x,y)) :
    ContDiffAt ℝ ∞ (fun p : E × F => fderiv ℝ (fun t => f t p.2) p.1) (x,y) := by
  let g := fun b a => f a b
  have hg : ContDiffAt ℝ ∞ (Function.uncurry g) (y,x) :=
    h.comp (y,x) (contDiffAt_snd.prodMk contDiffAt_fst)
  exact (rightDerivative hg).comp (x,y) (contDiffAt_snd.prodMk contDiffAt_fst)

lemma smoothSum {ι : Type*} (s : Finset ι) (f : ι → E → X) {x : E}
    (h : ∀ i ∈ s, ContDiffAt ℝ ∞ (f i) x) :
    ContDiffAt ℝ ∞ (fun y => ∑ i ∈ s, f i y) x := by
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using
      (contDiffAt_const : ContDiffAt ℝ ∞ (fun _ : E => (0 : X)) x)
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private lemma smoothProduct {ι : Type*} (s : Finset ι) (f : ι → E → ℂ) {x : E}
    (h : ∀ i ∈ s, ContDiffAt ℝ ∞ (f i) x) :
    ContDiffAt ℝ ∞ (fun y => ∏ i ∈ s, f i y) x := by
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty] using
      (contDiffAt_const : ContDiffAt ℝ ∞ (fun _ : E => (1 : ℂ)) x)
  | @insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).mul
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private lemma smoothComplex {u v : E → ℝ} {x : E}
    (hu : ContDiffAt ℝ ∞ u x) (hv : ContDiffAt ℝ ∞ v x) :
    ContDiffAt ℝ ∞ (fun s => (⟨u s,v s⟩ : ℂ)) x := by
  have h₁ : ContDiffAt ℝ ∞ (fun s => (u s : ℂ)) x :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp x hu
  have h₂ : ContDiffAt ℝ ∞ (fun s => (v s : ℂ)) x :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp x hv
  apply (h₁.add (h₂.mul (contDiffAt_const (c := Complex.I)))).congr_of_eventuallyEq
  exact Eventually.of_forall fun s => (Complex.re_add_im (⟨u s,v s⟩ : ℂ)).symm

end Parameters

variable {m : ℕ}

private def basisVector (i : Fin m) : Cn m := Pi.single i 1

private def levi (f : Cn m → ℝ) (z a b : Cn m) : ℂ :=
  let H := fderiv ℝ (fderiv ℝ f) z
  ⟨(H a b + H (Complex.I • a) (Complex.I • b)) / 4,
   (H a (Complex.I • b) - H (Complex.I • a) b) / 4⟩

private lemma smulComplex (c : ℂ) (a : Cn m) :
    c • a = c.re • a + c.im • (Complex.I • a) := by
  funext i
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] <;> ring

private lemma smulImaginary (c : ℂ) (a : Cn m) :
    Complex.I • (c • a) = c.re • (Complex.I • a) - c.im • a := by
  rw [smulComplex c a, smul_add, smul_comm Complex.I c.re,
    smul_comm Complex.I c.im, smul_smul, Complex.I_mul_I, neg_one_smul,
    smul_neg, sub_eq_add_neg]

private lemma leviLeft (f : Cn m → ℝ) (z a b : Cn m) (c : ℂ) :
    levi f z (c • a) b = c * levi f z a b := by
  simp only [levi, smulImaginary c a]
  apply Complex.ext <;>
    simp only [smulComplex c a, map_add, map_sub,
      map_smul, ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.smul_apply, smul_eq_mul, Complex.mul_re, Complex.mul_im] <;>
    ring

private lemma leviRight (f : Cn m → ℝ) (z a b : Cn m) (c : ℂ) :
    levi f z a (c • b) = star c * levi f z a b := by
  simp only [levi, smulImaginary c b]
  apply Complex.ext <;>
    simp only [smulComplex c b, map_add, map_sub,
      map_smul, smul_eq_mul, Complex.star_def, Complex.conj_re, Complex.conj_im,
      Complex.mul_re, Complex.mul_im] <;> ring

private lemma basisSum (v : Cn m) : (∑ i, v i • basisVector i) = v := by
  funext j
  simp [basisVector, Finset.sum_apply, Pi.single_apply]

private lemma leviMatrix (f : Cn m → ℝ) (z u v : Cn m) :
    levi f z u v = ∑ i, ∑ j, complexHessian f z i j * u i * star (v j) := by
  let L : Cn m →+ ℂ :=
    { toFun := fun a => levi f z a v
      map_zero' := by apply Complex.ext <;> simp [levi]
      map_add' := by
        intro a b
        apply Complex.ext <;>
          simp [levi, smul_add, map_add] <;> ring }
  have hL : levi f z u v = ∑ i, u i * levi f z (basisVector i) v := by
    calc
      _ = L (∑ i, u i • basisVector i) := by rw [basisSum]; rfl
      _ = _ := by
        rw [map_sum]
        exact Finset.sum_congr rfl fun i _ => leviLeft f z _ _ _
  rw [hL]
  apply Finset.sum_congr rfl
  intro i _
  let R : Cn m →+ ℂ :=
    { toFun := fun b => levi f z (basisVector i) b
      map_zero' := by apply Complex.ext <;> simp [levi]
      map_add' := by
        intro a b
        apply Complex.ext <;> simp [levi, smul_add, map_add] <;> ring }
  have hR : levi f z (basisVector i) v =
      ∑ j, star (v j) * levi f z (basisVector i) (basisVector j) := by
    calc
      _ = R (∑ j, v j • basisVector j) := by rw [basisSum]; rfl
      _ = _ := by
        rw [map_sum]
        exact Finset.sum_congr rfl fun j _ => leviRight f z _ _ _
  rw [hR, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  change u i * (star (v j) * levi f z (basisVector i) (basisVector j)) =
    levi f z (basisVector i) (basisVector j) * u i * star (v j)
  ring

private lemma hermitianHessian {f : Cn m → ℝ} {z : Cn m}
    (hf : ContDiffAt ℝ ∞ f z) :
    (complexHessian f z).conjTranspose = complexHessian f z := by
  have hs (a b : Cn m) : fderiv ℝ (fderiv ℝ f) z a b =
      fderiv ℝ (fderiv ℝ f) z b a :=
    hf.isSymmSndFDerivAt (by simp) a b
  apply Matrix.ext
  intro i j
  change star (levi f z (basisVector j) (basisVector i)) =
    levi f z (basisVector i) (basisVector j)
  apply Complex.ext <;> simp [levi, hs] <;> ring

private lemma hessianCongr {f g : Cn m → ℝ} {z : Cn m}
    (h : f =ᶠ[𝓝 z] g) : complexHessian f z = complexHessian g z := by
  simp only [complexHessian, h.fderiv.fderiv_eq]

private lemma hessianSub {f g : Cn m → ℝ} {z : Cn m}
    (hf : ContDiffAt ℝ ∞ f z) (hg : ContDiffAt ℝ ∞ g z)
    (h : complexHessian (fun w => f w - g w) z = 0) :
    complexHessian f z = complexHessian g z := by
  have he : fderiv ℝ (fun w => f w - g w) =ᶠ[𝓝 z]
      fun w => fderiv ℝ f w - fderiv ℝ g w := by
    filter_upwards [nearbyDifferentiable hf, nearbyDifferentiable hg] with w hw hw'
    exact (hw.hasFDerivAt.sub hw'.hasFDerivAt).fderiv
  have hd := he.fderiv_eq.trans
    ((diffDerivative hf).hasFDerivAt.sub (diffDerivative hg).hasFDerivAt).fderiv
  have hm : complexHessian (fun w => f w - g w) z =
      complexHessian f z - complexHessian g z := by
    apply Matrix.ext
    intro i j
    apply Complex.ext <;>
      simp only [complexHessian, hd, Matrix.of_apply, Matrix.sub_apply,
        ContinuousLinearMap.sub_apply, Complex.sub_re, Complex.sub_im] <;> ring
  exact sub_eq_zero.mp (hm.symm.trans h)

private lemma complexLinearDerivative {T : Cn m → Cn m} {z : Cn m}
    (h : DifferentiableAt ℂ T z) (v : Cn m) :
    fderiv ℝ T z (Complex.I • v) = Complex.I • fderiv ℝ T z v := by
  rw [(h.hasFDerivAt.restrictScalars ℝ).fderiv]
  exact (fderiv ℂ T z).map_smul Complex.I v

private lemma leviComposition {T : Cn m → Cn m} {f : Cn m → ℝ} {z : Cn m}
    (hT : ContDiffAt ℝ ∞ T z) (hhol : ∀ᶠ w in 𝓝 z, DifferentiableAt ℂ T w)
    (hf : ContDiffAt ℝ ∞ f (T z)) (a b : Cn m) :
    levi (f ∘ T) z a b = levi f (T z) (fderiv ℝ T z a) (fderiv ℝ T z b) := by
  let H := fderiv ℝ (fderiv ℝ T) z
  let J : Cn m →L[ℝ] Cn m := Complex.I • ContinuousLinearMap.id ℝ (Cn m)
  have hd (v : Cn m) : HasFDerivAt (fun w => fderiv ℝ T w v)
      ((ContinuousLinearMap.apply ℝ (Cn m) v).comp H) z :=
    (ContinuousLinearMap.apply ℝ (Cn m) v).hasFDerivAt.comp z
      (diffDerivative hT).hasFDerivAt
  have h₂ (u v : Cn m) : H u (Complex.I • v) = Complex.I • H u v := by
    have he : (fun w => fderiv ℝ T w (Complex.I • v)) =ᶠ[𝓝 z]
        J ∘ (fun w => fderiv ℝ T w v) :=
      hhol.mono fun _ hw => complexLinearDerivative hw v
    have h := (hd (Complex.I • v)).fderiv.symm.trans
      (he.fderiv_eq.trans (J.hasFDerivAt.comp z (hd v)).fderiv)
    exact congrArg (fun L : Cn m →L[ℝ] Cn m => L u) h
  have hs (u v : Cn m) : H u v = H v u := hT.isSymmSndFDerivAt (by simp) u v
  have h₁ (u v : Cn m) : H (Complex.I • u) v = Complex.I • H u v := by
    rw [hs, h₂, hs v u]
  have h₃ : H (Complex.I • a) (Complex.I • b) = -H a b := by
    rw [h₂, h₁, smul_smul, Complex.I_mul_I, neg_one_smul]
  have hi := complexLinearDerivative hhol.self_of_nhds
  have hchain (u v : Cn m) : fderiv ℝ (fderiv ℝ (f ∘ T)) z u v =
      fderiv ℝ f (T z) (H u v) +
      fderiv ℝ (fderiv ℝ f) (T z) (fderiv ℝ T z u) (fderiv ℝ T z v) :=
    secondChain f T z hf hT u v
  apply Complex.ext <;>
    simp only [levi, hchain, hi, h₃, h₁ a b, h₂ a b, map_neg] <;> ring

private def jac (T : Cn m → Cn m) (z : Cn m) : HermMatrix m :=
  Matrix.of fun i j => fderiv ℝ T z (basisVector i) j

private lemma hessianComposition {T : Cn m → Cn m} {f : Cn m → ℝ} {z : Cn m}
    (hT : ContDiffAt ℝ ∞ T z) (hhol : ∀ᶠ w in 𝓝 z, DifferentiableAt ℂ T w)
    (hf : ContDiffAt ℝ ∞ f (T z)) :
    complexHessian (f ∘ T) z =
      jac T z * complexHessian f (T z) * (jac T z).conjTranspose := by
  apply Matrix.ext
  intro i j
  change levi (f ∘ T) z (basisVector i) (basisVector j) = _
  rw [leviComposition hT hhol hf, leviMatrix]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, jac, Matrix.of_apply,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  ring

private lemma determinantExpansion (A : HermMatrix m) :
    A.det = ∑ σ : Equiv.Perm (Fin m), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
      ∏ i, A (σ i) i := by
  first
  | simpa only [Units.smul_def, zsmul_eq_mul] using Matrix.det_apply A
  | simpa only [Units.smul_def, zsmul_eq_mul] using Matrix.det_apply' A

private lemma detSmooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : E → HermMatrix m} {x : E}
    (h : ∀ i j, ContDiffAt ℝ ∞ (fun t => A t i j) x) :
    ContDiffAt ℝ ∞ (fun t => (A t).det.re) x := by
  apply Complex.reCLM.contDiff.contDiffAt.comp x
  simp only [determinantExpansion]
  apply smoothSum
  intro σ _
  exact contDiffAt_const.mul (smoothProduct _ _ fun i _ => h _ _)

private def combination (A B : HermMatrix m) (s t : ℝ) : HermMatrix m :=
  (s : ℂ) • A + (t : ℂ) • B

private def quadratic (A : HermMatrix m) (v : Cn m) : ℝ :=
  (∑ i, ∑ j, A i j * v i * star (v j)).re

private lemma quadraticCombination (A B : HermMatrix m) (s t : ℝ) (v : Cn m) :
    quadratic (combination A B s t) v = s * quadratic A v + t * quadratic B v := by
  have he : (∑ i, ∑ j, combination A B s t i j * v i * star (v j)) =
      (s : ℂ) * (∑ i, ∑ j, A i j * v i * star (v j)) +
      (t : ℂ) * (∑ i, ∑ j, B i j * v i * star (v j)) := by
    simp only [combination, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      add_mul, mul_assoc, Finset.sum_add_distrib, Finset.mul_sum]
  unfold quadratic
  rw [he]
  simp [Complex.mul_re]

private lemma convexPositive {A B : HermMatrix m}
    (ha : strictlyPositive A) (hb : strictlyPositive B) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : strictlyPositive (combination A B t (1-t)) := by
  intro v hv
  change 0 < quadratic (combination A B t (1-t)) v
  rw [quadraticCombination]
  have h₁ : 0 < quadratic A v := ha v hv
  have h₂ : 0 < quadratic B v := hb v hv
  rcases ht.1.eq_or_lt with he | hp
  · rw [← he, zero_mul, sub_zero, one_mul, zero_add]
    exact h₂
  · exact add_pos_of_pos_of_nonneg (mul_pos hp h₁)
      (mul_nonneg (sub_nonneg.mpr ht.2) h₂.le)

private lemma identityPositive : strictlyPositive (1 : HermMatrix m) := by
  intro v hv
  have hsum : (∑ i, ∑ j, (1 : HermMatrix m) i j * v i * star (v j)) =
      ∑ i, v i * star (v i) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [Matrix.one_apply, Ne.symm hji]
    · simp
  rw [hsum, Complex.re_sum]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
  refine Finset.sum_pos' (fun j _ => ?_) ⟨i, Finset.mem_univ _, ?_⟩
  · simpa [Complex.star_def, Complex.mul_conj] using Complex.normSq_nonneg (v j)
  · have hi' : v i ≠ 0 := hi
    simpa [Complex.star_def, Complex.mul_conj] using (Complex.normSq_pos.mpr hi')

private lemma detNonzero {A : HermMatrix m} (ha : strictlyPositive A) : A.det ≠ 0 := by
  let L : Cn m →ₗ[ℂ] Cn m :=
    { toFun := fun v i => ∑ j, A i j * v j
      map_add' := by
        intro u v
        funext i
        simp [mul_add, Finset.sum_add_distrib]
      map_smul' := by
        intro c u
        funext i
        simp [Finset.mul_sum, mul_left_comm] }
  have hk (v : Cn m) (hv : L v = 0) : v = 0 := by
    by_contra hn
    have hs : star v ≠ 0 := by
      intro h
      exact hn (by simpa using congrArg star h)
    have hp := ha (star v) hs
    have hz (i : Fin m) : (∑ j, A i j * (star v) i * star ((star v) j)) = 0 := by
      calc
        _ = star (v i) * L v i := by
          change _ = star (v i) * ∑ j, A i j * v j
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j _
          change A i j * star (v i) * star (star (v j)) = _
          rw [star_star]
          ring
        _ = 0 := by rw [hv]; simp
    simp only [hz, Finset.sum_const_zero, Complex.zero_re, lt_self_iff_false] at hp
  have hi : Function.Injective L := by
    intro v w h
    exact sub_eq_zero.mp (hk _ (by rw [map_sub, h, sub_self]))
  have ho : Function.Surjective L := LinearMap.injective_iff_surjective.mp hi
  choose b hb using fun j : Fin m => ho (basisVector j)
  let B : HermMatrix m := Matrix.of fun i j => b j i
  have e : A * B = 1 := by
    apply Matrix.ext
    intro i j
    have h := congrFun (hb j) i
    change (∑ k, A i k * b j k) = basisVector j i at h
    simpa [Matrix.mul_apply, B, basisVector, Pi.single_apply, Matrix.one_apply,
      eq_comm] using h
  have h := congrArg Matrix.det e
  rw [Matrix.det_mul, Matrix.det_one] at h
  intro hz
  rw [hz, zero_mul] at h
  exact zero_ne_one h

private lemma detRealNonzero {A : HermMatrix m}
    (hh : A.conjTranspose = A) (hp : strictlyPositive A) : A.det.re ≠ 0 := by
  have hc : star A.det = A.det := by
    rw [← Matrix.det_conjTranspose, hh]
  have hi : -A.det.im = A.det.im := by
    simpa only [Complex.star_def, Complex.conj_im] using congrArg Complex.im hc
  intro hz
  apply detNonzero hp
  exact Complex.ext hz (by change A.det.im = 0; linarith only [hi])

private lemma combinationHermitian {A B : HermMatrix m}
    (ha : A.conjTranspose = A) (hb : B.conjTranspose = B) (s t : ℝ) :
    (combination A B s t).conjTranspose = combination A B s t := by
  apply Matrix.ext
  intro i j
  have h₁ : star (A j i) = A i j := congrArg (fun M : HermMatrix m => M i j) ha
  have h₂ : star (B j i) = B i j := congrArg (fun M : HermMatrix m => M i j) hb
  simp only [combination, Matrix.conjTranspose_apply, Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul, star_add, star_mul, h₁, h₂]
  simp [mul_comm]

lemma detPositive {A : HermMatrix m} (hh : A.conjTranspose = A)
    (hp : strictlyPositive A) : 0 < A.det.re := by
  let F (t : ℝ) := combination A 1 t (1-t)
  have hc : Continuous (fun t => (F t).det.re) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    apply ContDiffAt.continuousAt (𝕜 := ℝ) (n := ∞)
    apply detSmooth
    intro i j
    simp only [F, combination, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    exact (Complex.ofRealCLM.contDiff.contDiffAt.mul contDiffAt_const).add
      ((Complex.ofRealCLM.contDiff.contDiffAt.comp t
        (contDiffAt_const.sub contDiffAt_id)).mul contDiffAt_const)
  have h₀ : F 0 = 1 := by simp [F, combination]
  have h₁ : F 1 = A := by simp [F, combination]
  by_contra! h
  have hm : (0 : ℝ) ∈ Icc (F 1).det.re (F 0).det.re := by
    rw [h₁, h₀, Matrix.det_one]
    exact ⟨h, by simp⟩
  obtain ⟨t, ht, he⟩ := intermediate_value_Icc' zero_le_one hc.continuousOn hm
  exact detRealNonzero (combinationHermitian hh (by simp) t (1-t))
    (convexPositive hp identityPositive ht) he

private def columnChoice (A B : HermMatrix m) (s : Finset (Fin m)) : HermMatrix m :=
  Matrix.of fun i j => if j ∈ s then A i j else B i j

private def coefficient (A B : HermMatrix m) (k : ℕ) : ℝ :=
  ∑ s ∈ (Finset.univ : Finset (Fin m)).powersetCard k, (columnChoice A B s).det.re

private lemma productColumns (A B : HermMatrix m) (s t : ℂ)
    (σ : Equiv.Perm (Fin m)) :
    (∏ i, (s * A (σ i) i + t * B (σ i) i)) =
      ∑ I ∈ (Finset.univ : Finset (Fin m)).powerset,
        (s ^ I.card * t ^ (m-I.card)) * ∏ i, columnChoice A B I (σ i) i := by
  rw [Finset.prod_add]
  apply Finset.sum_congr rfl
  intro I _
  have he : (∏ i, columnChoice A B I (σ i) i) =
      (∏ i ∈ I, A (σ i) i) * ∏ i ∈ Finset.univ \ I, B (σ i) i := by
    rw [← Finset.prod_sdiff (Finset.subset_univ I), mul_comm]
    refine congrArg₂ (· * ·) (Finset.prod_congr rfl ?_) (Finset.prod_congr rfl ?_)
    · intro i hi
      simp [columnChoice, hi]
    · intro i hi
      simp [columnChoice, (Finset.mem_sdiff.mp hi).2]
  rw [he, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.prod_const, Finset.card_sdiff_of_subset (Finset.subset_univ I),
    Finset.card_univ, Fintype.card_fin]
  ring

private lemma detCombination (A B : HermMatrix m) (s t : ℝ) :
    (combination A B s t).det.re =
      ∑ k ∈ Finset.range (m+1), (s^k * t^(m-k)) * coefficient A B k := by
  let U := (Finset.univ : Finset (Fin m))
  have hd : (combination A B s t).det =
      ∑ I ∈ U.powerset,
        ((s : ℂ)^I.card * (t : ℂ)^(m-I.card)) * (columnChoice A B I).det := by
    simp only [determinantExpansion, combination, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul, productColumns, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro I _
    apply Finset.sum_congr rfl
    intro σ _
    ring
  have hc (k : ℕ) : U.powersetCard k = U.powerset.filter (fun I => I.card = k) := by
    ext I
    simp [Finset.mem_powersetCard]
  rw [hd, Complex.re_sum]
  change _ = ∑ k ∈ Finset.range (m+1), (s^k * t^(m-k)) *
    ∑ I ∈ U.powersetCard k, (columnChoice A B I).det.re
  simp only [hc, Finset.sum_filter, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro I hI
  have hcard : I.card ≤ m := by
    simpa [U] using Finset.card_le_card (Finset.mem_powerset.mp hI)
  rw [Finset.sum_eq_single_of_mem I.card (Finset.mem_range.mpr (Nat.lt_succ_of_le hcard))]
  · rw [if_pos rfl, ← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_mul]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  · intro k _ hk
    simp [Ne.symm hk]

private lemma polynomialZero (n : ℕ) (a : ℕ → ℝ)
    (h : ∀ t : ℝ, t ≠ 0 → (∑ k ∈ Finset.range n, t^k * a k) = 0) :
    ∀ k < n, a k = 0 := by
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
    let p := fun t : ℝ => ∑ k ∈ Finset.range (n+1), t^k * a k
    have hc : Continuous p := by unfold p; fun_prop
    have ht : Tendsto p (𝓝[≠] 0) (𝓝 (0 : ℝ)) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact (h t ht).symm
    have hz : p 0 = 0 := tendsto_nhds_unique
      ((hc.tendsto 0).mono_left nhdsWithin_le_nhds) ht
    have ha : a 0 = 0 := by simpa [p, Finset.sum_range_succ'] using hz
    have hs (t : ℝ) (ht : t ≠ 0) :
        (∑ k ∈ Finset.range n, t^k * a (k+1)) = 0 := by
      have e := h t ht
      rw [Finset.sum_range_succ'] at e
      simp only [ha, mul_zero, add_zero, zero_add, pow_succ', mul_assoc,
        ← Finset.mul_sum] at e
      exact (mul_eq_zero.mp e).resolve_left ht
    intro k hk
    cases k with
    | zero => exact ha
    | succ k => exact ih (fun j => a (j+1)) hs k (Nat.lt_of_succ_lt_succ hk)

private lemma detChange (D A : HermMatrix m) :
    (D * A * D.conjTranspose).det.re = Complex.normSq D.det * A.det.re := by
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose]
  simp [Complex.star_def, Complex.mul_re, Complex.mul_im, Complex.normSq_apply]
  ring

private lemma mixedChange (D A B : HermMatrix m) (k : ℕ) (hk : k ≤ m)
    (ha : 0 < A.det.re) (ha' : 0 < (D * A * D.conjTranspose).det.re) :
    mixedRatio (D * A * D.conjTranspose) (D * B * D.conjTranspose) k =
      mixedRatio A B k := by
  let A' := D * A * D.conjTranspose
  let B' := D * B * D.conjTranspose
  let c := Complex.normSq D.det
  have hc : c ≠ 0 := by
    rw [detChange] at ha'
    intro he
    change 0 < c * A.det.re at ha'
    rw [he, zero_mul] at ha'
    exact (lt_irrefl _ ha')
  have hp (t : ℝ) (_ : t ≠ 0) :
      (∑ l ∈ Finset.range (m+1), t^l *
        (coefficient A' B' l - c * coefficient A B l)) = 0 := by
    have e : combination A' B' t 1 = D * combination A B t 1 * D.conjTranspose := by
      simp only [A', B', combination, mul_add, add_mul, mul_smul_comm,
        smul_mul_assoc]
    have h : (combination A' B' t 1).det.re = c * (combination A B t 1).det.re := by
      rw [e, detChange]
    rw [detCombination, detCombination] at h
    simp only [one_pow, mul_one] at h
    simp only [mul_sub, Finset.sum_sub_distrib, h, Finset.mul_sum]
    apply sub_eq_zero.mpr
    exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _
  have he := sub_eq_zero.mp (polynomialZero (m+1) _ hp k (Nat.lt_succ_of_le hk))
  change coefficient A' B' k / ((m.choose k : ℝ) * A'.det.re) =
    coefficient A B k / ((m.choose k : ℝ) * A.det.re)
  have hdet : A'.det.re = c * A.det.re := detChange _ _
  have hchoose : (m.choose k : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hk).ne'
  rw [he, hdet]
  field_simp

/-! The Bernstein polynomials have equal integrals. The following
antiderivatives prove the required positivity without a volume-class
identity or a normalization assumption on the total mass. -/

private def bernstein (m k : ℕ) (t : ℝ) : ℝ :=
  (m.choose k : ℝ) * t^k * (1-t)^(m-k)

private def primitive (m k : ℕ) (t : ℝ) : ℝ :=
  ((m.choose k : ℝ) / ((k : ℝ)+1)) * (t^(k+1) * (1-t)^(m-k))

private lemma chooseRelation (m k : ℕ) (h : k < m) :
    m.choose (k+1) * (k+1) = m.choose k * (m-k) := by
  apply mul_right_cancel₀ (show k.factorial * (m-(k+1)).factorial ≠ 0 from
    mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _))
  calc
    _ = m.choose (k+1) * (k+1).factorial * (m-(k+1)).factorial := by
      rw [Nat.factorial_succ]
      ring
    _ = m.factorial := Nat.choose_mul_factorial_mul_factorial h
    _ = m.choose k * k.factorial * (m-k).factorial :=
      (Nat.choose_mul_factorial_mul_factorial h.le).symm
    _ = _ := by
      rw [show m-k = m-(k+1)+1 by omega, Nat.factorial_succ]
      ring

private lemma primitiveDerivative (m k : ℕ) (h : k < m) (t : ℝ) :
    HasDerivAt (primitive m k) (bernstein m k t - bernstein m (k+1) t) t := by
  have e : m-k = m-(k+1)+1 := by omega
  have hc : (m.choose (k+1) : ℝ) * ((k : ℝ)+1) =
      (m.choose k : ℝ) * (((m-(k+1) : ℕ) : ℝ)+1) := by
    exact_mod_cast (show m.choose (k+1) * (k+1) =
      m.choose k * (m-(k+1)+1) by rw [chooseRelation m k h, ← e])
  have hn : (k : ℝ)+1 ≠ 0 := by positivity
  have he := (eq_div_iff hn).mpr hc
  have hd := (((hasDerivAt_id' t).pow (k+1)).mul
    (((hasDerivAt_id' t).const_sub (1 : ℝ)).pow (m-(k+1)+1))).const_mul
      ((m.choose k : ℝ) / ((k : ℝ)+1))
  unfold primitive bernstein
  rw [e]
  convert hd using 1
  simp only [Pi.pow_apply, Nat.cast_succ, Nat.add_sub_cancel, he]
  field_simp <;> ring

private lemma bernsteinDifference (m k : ℕ) (hk : k ≤ m) :
    ∃ G : ℝ → ℝ, G 0 = G 1 ∧
      ∀ t, HasDerivAt G (bernstein m k t - bernstein m 0 t) t := by
  induction k with
  | zero =>
    refine ⟨fun _ => 0, rfl, fun t => ?_⟩
    simpa only [sub_self] using hasDerivAt_const t (0 : ℝ)
  | succ k ih =>
    obtain ⟨G, he, hd⟩ := ih (Nat.le_of_succ_le hk)
    refine ⟨fun t => G t - primitive m k t, ?_, fun t => ?_⟩
    · have hn : m-k ≠ 0 := by omega
      simp [primitive, he, zero_pow hn]
    · convert (hd t).sub (primitiveDerivative m k hk t) using 1
      ring

private lemma derivativeSum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (v : ι → ℝ) (x : ℝ) (h : ∀ i ∈ s, HasDerivAt (f i) (v i) x) :
    HasDerivAt (fun t => ∑ i ∈ s, f i t) (∑ i ∈ s, v i) x := by
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (hasDerivAt_const x (0 : ℝ))
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

lemma mixedSumPositive {A B : HermMatrix m}
    (hA : A.conjTranspose = A) (hB : B.conjTranspose = B)
    (ha : strictlyPositive A) (hb : strictlyPositive B) :
    0 < ∑ k ∈ Finset.range (m+1), mixedRatio A B k := by
  let c := mixedRatio A B
  have hdet := detPositive hA ha
  have hsum (t : ℝ) : (∑ k ∈ Finset.range (m+1), c k * bernstein m k t) =
      (combination A B t (1-t)).det.re / A.det.re := by
    rw [detCombination, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro k hk
    have hck : (m.choose k : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos (Nat.le_of_lt_succ (Finset.mem_range.mp hk))).ne'
    change coefficient A B k / ((m.choose k : ℝ) * A.det.re) *
      ((m.choose k : ℝ) * t^k * (1-t)^(m-k)) = _
    field_simp [hck, hdet.ne'] <;> ring
  have hex (k : ℕ) : ∃ G : ℝ → ℝ, G 0 = G 1 ∧
      (k ≤ m → ∀ t, HasDerivAt G (bernstein m k t - bernstein m 0 t) t) := by
    by_cases hk : k ≤ m
    · obtain ⟨G,he,hd⟩ := bernsteinDifference m k hk
      exact ⟨G,he,fun _ => hd⟩
    · exact ⟨fun _ => 0,rfl,fun h => (hk h).elim⟩
  choose G hG hG' using hex
  let H (t : ℝ) := ∑ k ∈ Finset.range (m+1), c k * G k t
  have hd (t : ℝ) : HasDerivAt H
      (∑ k ∈ Finset.range (m+1), c k * (bernstein m k t - bernstein m 0 t)) t := by
    apply derivativeSum _ (fun k s => c k * G k s)
    intro k hk
    exact (hG' k (Nat.le_of_lt_succ (Finset.mem_range.mp hk)) t).const_mul _
  by_contra! hn
  have hi : StrictMonoOn H (Icc (0 : ℝ) 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    · exact fun t _ => (hd t).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have hp := detPositive (combinationHermitian hA hB t (1-t))
        (convexPositive ha hb ⟨ht.1.le,ht.2.le⟩)
      have h₀ : 0 ≤ bernstein m 0 t := by
        have htt := ht.1
        have ht' := sub_pos.mpr ht.2
        unfold bernstein
        positivity
      rw [(hd t).deriv]
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum]
      exact sub_pos.mpr (lt_of_le_of_lt (mul_nonpos_of_nonpos_of_nonneg hn h₀)
        (div_pos hp hdet))
  have hne := (hi (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
    zero_lt_one).ne
  apply hne
  exact Finset.sum_congr rfl fun i _ => congrArg (fun a => c i * a) (hG i)

section Families

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma hessianSmooth {f : E → Cn m → ℝ} {x : E} {z : Cn m}
    (h : ContDiffAt ℝ ∞ (Function.uncurry f) (x,z)) (i j : Fin m) :
    ContDiffAt ℝ ∞ (fun p : E × Cn m => complexHessian (f p.1) p.2 i j) (x,z) := by
  have hd := rightDerivative (rightDerivative h)
  have hh (a b : Cn m) : ContDiffAt ℝ ∞
      (fun p : E × Cn m => fderiv ℝ (fderiv ℝ (f p.1)) p.2 a b) (x,z) :=
    (hd.clm_apply contDiffAt_const).clm_apply contDiffAt_const
  let a := basisVector i
  let b := basisVector j
  exact smoothComplex
    (((hh a b).add (hh (Complex.I • a) (Complex.I • b))).div_const 4)
    (((hh a (Complex.I • b)).sub (hh (Complex.I • a) b)).div_const 4)

private lemma mixedSmooth {A B : E → HermMatrix m} {x : E}
    (hA : ∀ i j, ContDiffAt ℝ ∞ (fun t => A t i j) x)
    (hB : ∀ i j, ContDiffAt ℝ ∞ (fun t => B t i j) x)
    (ha : 0 < (A x).det.re) (k : ℕ) (hk : k ≤ m) :
    ContDiffAt ℝ ∞ (fun t => mixedRatio (A t) (B t) k) x := by
  have hn : (m.choose k : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hk).ne'
  have hs : ContDiffAt ℝ ∞ (fun t => coefficient (A t) (B t) k) x := by
    apply smoothSum
    intro I _
    apply detSmooth
    intro i j
    by_cases hj : j ∈ I
    · simpa only [columnChoice, Matrix.of_apply, if_pos hj] using hA i j
    · simpa only [columnChoice, Matrix.of_apply, if_neg hj] using hB i j
  exact hs.div (contDiffAt_const.mul (detSmooth hA)) (mul_ne_zero hn ha.ne')

private lemma quadraticSmul (A : HermMatrix m) (r : ℝ) (v : Cn m) :
    quadratic A (r • v) = (r*r) * quadratic A v := by
  have hs (i : Fin m) : (r • v) i = (r : ℂ) * v i := by
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
  have he : (∑ i, ∑ j, A i j * (r • v) i * star ((r • v) j)) =
      ((r*r : ℝ) : ℂ) * ∑ i, ∑ j, A i j * v i * star (v j) := by
    simp only [hs, star_mul, Complex.ofReal_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    simp only [Complex.star_def, Complex.conj_ofReal]
    ring
  unfold quadratic
  rw [he]
  simp [Complex.mul_re]

private lemma continuousSum {ι : Type*} {X : Type*} [TopologicalSpace X]
    (s : Finset ι) (f : ι → X → ℂ) {x : X}
    (h : ∀ i ∈ s, ContinuousAt (f i) x) :
    ContinuousAt (fun y => ∑ i ∈ s, f i y) x := by
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using
      (continuousAt_const : ContinuousAt (fun _ : X => (0 : ℂ)) x)
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

private lemma quadraticContinuous {P : Type*} [TopologicalSpace P]
    (M : P → HermMatrix m) (v : P → Cn m) (a : P)
    (hM : ∀ i j, ContinuousAt (fun p => M p i j) a)
    (hv : ∀ i, ContinuousAt (fun p => v p i) a) :
    ContinuousAt (fun p => quadratic (M p) (v p)) a := by
  let entry (i j : Fin m) (p : P) : ℂ := M p i j * v p i * star (v p j)
  have ht (i j : Fin m) : ContinuousAt (entry i j) a := by
    have h₁ := (hM i j).mul (hv i)
    have h₂ := (hv j).star
    exact h₁.mul h₂
  let row (i : Fin m) (p : P) : ℂ := ∑ j, entry i j p
  have hr (i : Fin m) : ContinuousAt (row i) a :=
    continuousSum Finset.univ (entry i) (x := a) (fun j _ => ht i j)
  have hs := continuousSum Finset.univ row (x := a) (fun i _ => hr i)
  exact (Complex.reCLM.continuous.tendsto (∑ i, row i a)).comp hs.tendsto

private lemma positiveNear {A : E → HermMatrix m} {x : E}
    (hA : ∀ i j, ContDiffAt ℝ ∞ (fun t => A t i j) x)
    (hp : strictlyPositive (A x)) : ∀ᶠ t in 𝓝 x, strictlyPositive (A t) := by
  have hu : ∀ᶠ t in 𝓝 x, ∀ v ∈ Metric.sphere (0 : Cn m) 1, 0 < quadratic (A t) v := by
    apply Cutoff.tube (isCompact_sphere _ _)
    intro v hv
    have hn : v ≠ 0 := by
      intro he
      simp [he] at hv
    have hm (i j : Fin m) : ContinuousAt (fun p : E × Cn m => A p.1 i j) (x,v) :=
      (hA i j).continuousAt.tendsto.comp (continuous_fst.tendsto (x,v))
    have he (i : Fin m) : ContinuousAt (fun p : E × Cn m => p.2 i) (x,v) :=
      (continuous_apply i).continuousAt.comp continuousAt_snd
    have hc := quadraticContinuous (fun p : E × Cn m => A p.1) Prod.snd (x,v) hm he
    have hq : 0 < quadratic (A x) v := hp v hn
    exact hc.tendsto (Ioi_mem_nhds hq)
  filter_upwards [hu] with t ht
  intro v hv
  let w := ‖v‖⁻¹ • v
  have hn := norm_pos_iff.mpr hv
  have hw : w ∈ Metric.sphere (0 : Cn m) 1 := by
    rw [Metric.mem_sphere, dist_zero_right]
    simp [w, norm_smul, Real.norm_eq_abs, abs_of_pos hn, hn.ne']
  have he : ‖v‖ • w = v := by
    unfold w
    rw [smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
  change 0 < quadratic (A t) v
  rw [← he, quadraticSmul]
  exact mul_pos (mul_pos hn hn) (ht w hw)

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Cn m) Y]
  [CompactSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
  {μ : Measure Y} [IsFiniteMeasure μ] {K : KahlerData m Y μ}

def SmoothFunction (K : KahlerData m Y μ) (u : C(Y,ℝ)) : Prop :=
  ∀ p z, z ∈ K.patch p →
    ContDiffAt ℝ ∞ (fun w => u ((chartAt (Cn m) p).symm w)) z

def Good (K : KahlerData m Y μ) (u : C(Y,ℝ)) : Prop :=
  SmoothFunction K u ∧ ∀ p z, z ∈ K.patch p →
    strictlyPositive (complexHessian (localPotential K u p) z)

lemma goodPoint (q : H0 K) : Good K q.coord.1 := ⟨q.smooth,q.positive⟩

private lemma localSmooth {u : C(Y,ℝ)} (hu : SmoothFunction K u)
    (p : Y) (z : Cn m) (hz : z ∈ K.patch p) :
    ContDiffAt ℝ ∞ (localPotential K u p) z :=
  (K.smooth p z hz).add (hu p z hz)

private lemma transition (hY : Cutoff.ComplexCharts m Y) (p q : Y) (z : Cn m)
    (hz : z ∈ K.patch p) (hs : (chartAt (Cn m) p).symm z ∈ (chartAt (Cn m) q).source) :
    let T := (chartAt (Cn m) q) ∘ (chartAt (Cn m) p).symm
    ContDiffAt ℝ ∞ T z ∧ ∀ᶠ w in 𝓝 z, DifferentiableAt ℂ T w := by
  refine ⟨(hY p q z (K.inside p hz) hs).1, ?_⟩
  let e := chartAt (Cn m) p
  let c := chartAt (Cn m) q
  have hn : ∀ᶠ w in 𝓝 z, e.symm w ∈ c.source :=
    (e.symm.continuousAt (K.inside p hz)).tendsto (c.open_source.mem_nhds hs)
  filter_upwards [hn, e.open_target.mem_nhds (K.inside p hz)] with w hw hw'
  exact (hY p q w hw' hw).2

private lemma overlapHessians (hY : Cutoff.ComplexCharts m Y) {u : C(Y,ℝ)}
    (hu : SmoothFunction K u) (p q : Y) (z : Cn m) (hz : z ∈ K.patch p)
    (hs : (chartAt (Cn m) p).symm z ∈ (chartAt (Cn m) q).source)
    (hq : chartAt (Cn m) q ((chartAt (Cn m) p).symm z) ∈ K.patch q) :
    let T := (chartAt (Cn m) q) ∘ (chartAt (Cn m) p).symm
    complexHessian (K.potential p) z = complexHessian (K.potential q ∘ T) z ∧
    complexHessian (localPotential K u p) z =
      complexHessian (localPotential K u q ∘ T) z := by
  let e := chartAt (Cn m) p
  let c := chartAt (Cn m) q
  let T := c ∘ e.symm
  have hT : ContDiffAt ℝ ∞ T z := (transition (K := K) hY p q z hz hs).1
  have hbase := K.overlap p q z hz hs hq
  refine ⟨hessianSub (K.smooth p z hz) ((K.smooth q _ hq).comp z hT) hbase, ?_⟩
  apply hessianSub (localSmooth hu p z hz) ((localSmooth hu q _ hq).comp z hT)
  have he : (fun w => localPotential K u p w - localPotential K u q (T w)) =ᶠ[𝓝 z]
      fun w => K.potential p w - K.potential q (T w) := by
    have hn : ∀ᶠ w in 𝓝 z, e.symm w ∈ c.source :=
      (e.symm.continuousAt (K.inside p hz)).tendsto (c.open_source.mem_nhds hs)
    filter_upwards [hn] with w hw
    change K.potential p w + u (e.symm w) -
      (K.potential q (T w) + u (c.symm (c (e.symm w)))) = _
    rw [c.left_inv hw]
    ring
  exact (hessianCongr he).trans hbase

private lemma transferPositive (hY : Cutoff.ComplexCharts m Y) {u : C(Y,ℝ)}
    (hu : SmoothFunction K u) (p q : Y) (z : Cn m) (hz : z ∈ K.patch p)
    (hs : (chartAt (Cn m) p).symm z ∈ (chartAt (Cn m) q).source)
    (hq : chartAt (Cn m) q ((chartAt (Cn m) p).symm z) ∈ K.patch q)
    (hp : strictlyPositive (complexHessian (localPotential K u q)
      (chartAt (Cn m) q ((chartAt (Cn m) p).symm z)))) :
    strictlyPositive (complexHessian (localPotential K u p) z) := by
  let T := (chartAt (Cn m) q) ∘ (chartAt (Cn m) p).symm
  obtain ⟨hT,hh⟩ := transition (K := K) hY p q z hz hs
  obtain ⟨hb,hu'⟩ := overlapHessians hY hu p q z hz hs hq
  intro v hv
  have h₁ := K.positive p z hz v hv
  rw [hb, ← leviMatrix, leviComposition hT hh (K.smooth q _ hq)] at h₁
  have hn : fderiv ℝ T z v ≠ 0 := by
    intro he
    change 0 < (levi (K.potential q) (T z) (fderiv ℝ T z v) (fderiv ℝ T z v)).re at h₁
    simp [he, levi] at h₁
  rw [hu', ← leviMatrix, leviComposition hT hh (localSmooth hu q _ hq), leviMatrix]
  exact hp _ hn

lemma goodNear (hY : Cutoff.ComplexCharts m Y) {u : E → C(Y,ℝ)} {x : E}
    (hf : ∀ᶠ s in 𝓝 x, Cutoff.FiberSmooth K (fun t => ⇑(u t)) s)
    (hp : Good K (u x)) : ∀ᶠ s in 𝓝 x, Good K (u s) := by
  have he : ∀ᶠ s in 𝓝 x, ∀ y ∈ (univ : Set Y),
      strictlyPositive (potentialMatrix K (u s) y) := by
    apply Cutoff.tube isCompact_univ
    intro y _
    let c := chartAt (Cn m) y
    let z := c y
    have hy : y ∈ c.source := mem_chart_source _ _
    have hz : z ∈ K.patch y := K.center y
    let f := fun s => localPotential K (u s) y
    have hs : ContDiffAt ℝ ∞ (Function.uncurry f) (x,z) :=
      ((K.smooth y z hz).comp (x,z) contDiffAt_snd).add (hf.self_of_nhds y z hz)
    have hpos : ∀ᶠ r in 𝓝 (x,z), strictlyPositive (complexHessian (f r.1) r.2) :=
      positiveNear (hessianSmooth hs) (hp.2 y z hz)
    have hc : ContinuousAt (fun r : E × Y => c r.2) (x,y) :=
      (c.continuousAt hy).comp continuousAt_snd
    have h₁ : ∀ᶠ r in 𝓝 (x,y), r.2 ∈ c.source :=
      (continuous_snd.tendsto (x,y)) (c.open_source.mem_nhds hy)
    have h₂ : ∀ᶠ r in 𝓝 (x,y), c r.2 ∈ K.patch y :=
      hc.tendsto ((K.open_patch y).mem_nhds hz)
    filter_upwards [h₁, h₂, (continuous_fst.tendsto (x,y)).eventually hf,
      (continuousAt_fst.prodMk hc).tendsto.eventually hpos] with r hr hr' hrs hrp
    let b := chartAt (Cn m) r.2
    have hbi : b.symm (b r.2) = r.2 := b.left_inv (mem_chart_source _ _)
    have hu : SmoothFunction K (u r.1) := fun p w hw => hrs.slice p w hw
    apply transferPositive hY hu r.2 y (b r.2) (K.center r.2)
    · rw [hbi]; exact hr
    · rw [hbi]; exact hr'
    · rw [hbi]; exact hrp
  filter_upwards [he,hf] with s hs hf'
  have hu : SmoothFunction K (u s) := fun p w hw => hf'.slice p w hw
  refine ⟨hu, ?_⟩
  intro p z hz
  let y := (chartAt (Cn m) p).symm z
  exact transferPositive hY hu p y z hz (mem_chart_source _ y) (K.center y)
    (hs y (mem_univ y))

def localRatio (K : KahlerData m Y μ) (p : Y) (k : ℕ) (u : C(Y,ℝ)) (z : Cn m) : ℝ :=
  mixedRatio (complexHessian (K.potential p) z)
    (complexHessian (localPotential K u p) z) k

def ratio (K : KahlerData m Y μ) (k : ℕ) (u : C(Y,ℝ)) (y : Y) : ℝ :=
  mixedRatio (referenceMatrix K y) (potentialMatrix K u y) k

lemma ratioChart (hY : Cutoff.ComplexCharts m Y) {u : C(Y,ℝ)} (hu : Good K u)
    (p : Y) (z : Cn m) (hz : z ∈ K.patch p) (k : ℕ) (hk : k ≤ m) :
    ratio K k u ((chartAt (Cn m) p).symm z) = localRatio K p k u z := by
  let q := (chartAt (Cn m) p).symm z
  let T := (chartAt (Cn m) q) ∘ (chartAt (Cn m) p).symm
  have hs : (chartAt (Cn m) p).symm z ∈ (chartAt (Cn m) q).source := mem_chart_source _ q
  have hq : T z ∈ K.patch q := K.center q
  obtain ⟨hT,hh⟩ := transition (K := K) hY p q z hz hs
  obtain ⟨hb,hu'⟩ := overlapHessians hY hu.1 p q z hz hs hq
  have h₁ := hb.trans (hessianComposition hT hh (K.smooth q _ hq))
  have h₂ := hu'.trans (hessianComposition hT hh (localSmooth hu.1 q _ hq))
  have hd := detPositive (hermitianHessian (K.smooth p z hz)) (K.positive p z hz)
  rw [h₁] at hd
  unfold localRatio
  rw [h₁,h₂]
  exact (mixedChange _ _ _ k hk
    (detPositive (hermitianHessian (K.smooth q _ hq)) (K.positive q _ hq)) hd).symm

lemma localRatioSmooth {u : E → C(Y,ℝ)} {x : E}
    (hf : Cutoff.FiberSmooth K (fun t => ⇑(u t)) x)
    (p : Y) (z : Cn m) (hz : z ∈ K.patch p) (k : ℕ) (hk : k ≤ m) :
    ContDiffAt ℝ ∞ (fun r : E × Cn m => localRatio K p k (u r.1) r.2) (x,z) := by
  have hb : ContDiffAt ℝ ∞ (Function.uncurry (fun _ : E => K.potential p)) (x,z) :=
    (K.smooth p z hz).comp _ contDiffAt_snd
  have hu : ContDiffAt ℝ ∞ (Function.uncurry (fun s => localPotential K (u s) p))
      (x,z) := hb.add (hf p z hz)
  exact mixedSmooth (hessianSmooth hb) (hessianSmooth hu)
    (detPositive (hermitianHessian (K.smooth p z hz)) (K.positive p z hz)) k hk

/-- Restrict the smooth local families to the zero parameter and use
chart compatibility to obtain continuity on the whole fiber. -/
private lemma continuousOfChartSlices (K : KahlerData m Y μ)
    (f : Y → ℝ) (g : Y → Cn m → ℝ)
    (he : ∀ (p : Y) (z : Cn m), z ∈ K.patch p →
      f ((chartAt (Cn m) p).symm z) = g p z)
    (hs : ∀ p : Y, ContDiffAt ℝ ∞ (fun r : ℝ × Cn m => g p r.2)
      ((0 : ℝ),chartAt (Cn m) p p)) : Continuous f := by
  apply continuous_iff_continuousAt.mpr
  intro p
  let c := chartAt (Cn m) p
  have hp : p ∈ c.source := mem_chart_source _ _
  have hpair : ContinuousAt (fun y : Y => ((0 : ℝ),c y)) p :=
    continuousAt_const.prodMk (c.continuousAt hp)
  have hc : ContinuousAt (fun y : Y => g p (c y)) p := by
    have ht := (hs p).continuousAt.tendsto.comp hpair.tendsto
    exact ht
  apply hc.congr
  have hn : ∀ᶠ y in 𝓝 p, c y ∈ K.patch p :=
    (c.continuousAt hp).tendsto ((K.open_patch p).mem_nhds (K.center p))
  filter_upwards [hn, c.open_source.mem_nhds hp] with y hy hy'
  exact (he p (c y) hy).symm.trans (congrArg f (c.left_inv hy'))

lemma ratioContinuous (hY : Cutoff.ComplexCharts m Y) {u : C(Y,ℝ)}
    (hu : Good K u) (k : ℕ) (hk : k ≤ m) : Continuous (ratio K k u) := by
  have hf : Cutoff.FiberSmooth K (fun _ : ℝ => ⇑u) 0 := by
    intro q z hz
    have hπ : ContDiffAt ℝ ∞ (fun r : ℝ × Cn m => r.2) ((0 : ℝ),z) :=
      contDiffAt_snd
    exact (hu.1 q z hz).comp ((0 : ℝ),z) hπ
  exact continuousOfChartSlices K (ratio K k u) (fun p => localRatio K p k u)
    (fun p z hz => ratioChart hY hu p z hz k hk)
    (fun p => localRatioSmooth (K := K) (u := fun _ : ℝ => u)
      (x := (0 : ℝ)) hf p (chartAt (Cn m) p p) (K.center p) k hk)

lemma positiveWeight {u : C(Y,ℝ)} (hu : Good K u) (p : Y) :
    0 < ∑ k ∈ Finset.range (m+1), ratio K k u p :=
  mixedSumPositive (hermitianHessian (K.smooth p _ (K.center p)))
    (hermitianHessian (localSmooth hu.1 p _ (K.center p)))
    (K.positive p _ (K.center p)) (hu.2 p _ (K.center p))

def shift (u : C(Y,ℝ)) (a : ℝ) : C(Y,ℝ) := u - a • (1 : C(Y,ℝ))

lemma shiftHessian {u : C(Y,ℝ)} (hu : Good K u) (a : ℝ)
    (p : Y) (z : Cn m) (hz : z ∈ K.patch p) :
    complexHessian (localPotential K (shift u a) p) z =
      complexHessian (localPotential K u p) z := by
  let f := localPotential K u p
  have he : localPotential K (shift u a) p = fun w => f w - a := by
    funext w
    change K.potential p w + (u ((chartAt (Cn m) p).symm w) - a * 1) =
      K.potential p w + u ((chartAt (Cn m) p).symm w) - a
    ring
  have hd : fderiv ℝ (fun w => f w - a) =ᶠ[𝓝 z] fderiv ℝ f := by
    filter_upwards [nearbyDifferentiable (localSmooth hu.1 p z hz)] with w hw
    exact (hw.hasFDerivAt.sub_const a).fderiv
  rw [he]
  simp only [complexHessian, hd.fderiv_eq, f]

lemma goodShift {u : C(Y,ℝ)} (hu : Good K u) (a : ℝ) : Good K (shift u a) := by
  constructor
  · intro p z hz
    exact (hu.1 p z hz).sub (contDiffAt_const (c := a * (1 : ℝ)))
  · intro p z hz
    rw [shiftHessian hu a p z hz]
    exact hu.2 p z hz

lemma ratioShift {u : C(Y,ℝ)} (hu : Good K u) (a : ℝ) (k : ℕ) :
    ratio K k (shift u a) = ratio K k u := by
  funext p
  unfold ratio potentialMatrix
  rw [shiftHessian hu a p _ (K.center p)]

lemma ratioZero (u : C(Y,ℝ)) (p : Y) : ratio K 0 u p =
    (potentialMatrix K u p).det.re / (referenceMatrix K p).det.re := by
  have he : (Finset.univ : Finset (Fin m)).powersetCard 0 = {∅} := by
    ext s
    simp [Finset.mem_powersetCard]
  simp [ratio, mixedRatio, he] <;> rfl

end Families
end Potential

variable {d n m : ℕ}
  {S : Type*} [TopologicalSpace S] [T2Space S] [MeasurableSpace S] [BorelSpace S]
  {σ : Measure S} [IsFiniteMeasureOnCompacts σ] [σ.IsOpenPosMeasure]
  {Γ : Type*} [Group Γ] {U : Type*} [TopologicalSpace U] [MulAction Γ U]
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Cn m) Y]
  [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  {μ : Measure Y} [IsFiniteMeasure μ] {K : KahlerData m Y μ}

/-- The inverse metric tensor is the sum of the tensor squares of an
orthonormal frame. Testing this tensor identity on bilinear forms avoids
choosing an auxiliary Euclidean inner product in a coordinate chart. -/
def IsFrame (A : MetricAtlas d σ) (i : S) (e : Fin d → Rn d) : Prop :=
  ∀ B : Rn d →ₗ[ℝ] Rn d →ₗ[ℝ] ℝ,
    (∑ k, B (e k) (e k)) =
      ∑ a, ∑ b, A.g i (A.c i i) a b * B (axis a) (axis b)

/-- The intrinsic tension of a coordinate expression. The last summand
is the first-order term of the scalar Laplace–Beltrami operator. -/
def coordinateTrace (A : MetricAtlas d σ) (i : S) (z : Rn d)
    (G : Rn n → Musical (Rn n)) (u : Rn d → Rn n) : Rn n :=
  ∑ a, ∑ b, (A.g i z a b •
    (fderiv ℝ (fderiv ℝ u) z (axis a) (axis b) +
      intrinsic G (u z) (fderiv ℝ u z (axis a)) (fderiv ℝ u z (axis b))) +
    ((A.rho i z)⁻¹ * fderiv ℝ (A.coefficient i a b) z (axis a)) •
      fderiv ℝ u z (axis b))

private lemma chartTrace (A : MetricAtlas d σ) (i : S) (z : Rn d)
    (G : Rn n → Musical (Rn n)) (F : Rn n → H0 K) (u : Rn d → Rn n)
    (hF : ContDiffAt ℝ ∞ (liftPlot F) (u z)) (hu : ContDiffAt ℝ ∞ u z)
    (V : GraphCoord Y) :
    A.chartTension i (F ∘ u) z V =
      mabuchi μ (liftPlot F (u z))
        (fderiv ℝ (liftPlot F) (u z) (coordinateTrace A i z G u)) V +
      ∑ a, ∑ b, A.g i z a b * coordinateSecondFlat (mabuchi μ)
        (liftPlot F) G (u z) (fderiv ℝ u z (axis a)) (fderiv ℝ u z (axis b)) V := by
  have hc : liftPlot (F ∘ u) = liftPlot F ∘ u := rfl
  have hd := ((hF.differentiableAt (by simp)).hasFDerivAt.comp z
    (hu.differentiableAt (by simp)).hasFDerivAt).fderiv
  simp only [MetricAtlas.chartTension, hc, coordinateTrace, map_sum, map_add,
    map_smul, ContinuousLinearMap.sum_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro b _
  rw [flatComposition (mabuchi μ) G (liftPlot F) u z hF hu (axis a) (axis b) V, hd]
  simp only [Function.comp_apply, ContinuousLinearMap.comp_apply, map_add,
    ContinuousLinearMap.add_apply]
  ring

variable {A : MetricAtlas d σ} (C : SheetCover A Γ U)

/-- Smoothness of the map on every lifted chart, in each target chart
containing its value. -/
def SmoothLiftN (n : ℕ) {N : Type*} [TopologicalSpace N]
    [ChartedSpace (Rn n) N] (h : U → N) : Prop :=
  ∀ (i : S) (a : Γ) (z : Rn d), z ∈ (A.c i).target →
    let r := fun w => h (a • C.lift i w)
    ContinuousAt r z ∧ ∀ p : N, r z ∈ (chartAt (Rn n) p).source →
      ContDiffAt ℝ ∞ ((chartAt (Rn n) p) ∘ r) z

def sheetCoordinates (n : ℕ) {N : Type*} [TopologicalSpace N]
    [ChartedSpace (Rn n) N] (h : U → N) (x : U) : Rn d → Rn n :=
  (chartAt (Rn n) (h x)) ∘ (fun z => h (C.turn x • C.lift (C.proj x) z))

def differential (n : ℕ) {N : Type*} [TopologicalSpace N]
    [ChartedSpace (Rn n) N] (h : U → N) (x : U) : Rn d →L[ℝ] Rn n :=
  fderiv ℝ (sheetCoordinates C n h x) (A.c (C.proj x) (C.proj x))

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Rn n) N]

def tensionN (g : SourceMetric n N) (h : U → N) (x : U) : Rn n :=
  coordinateTrace A (C.proj x) (A.c (C.proj x) (C.proj x))
    (g.flat (h x)) (sheetCoordinates C n h x)

lemma smoothAtLift {h : U → N} (hh : SmoothLiftN C n h)
    (i : S) (a : Γ) (z : Rn d) (hz : z ∈ (A.c i).target) :
    SmoothNAt n (fun w => h (a • C.lift i w)) z :=
  ⟨(hh i a z hz).1, (hh i a z hz).2 _ (mem_chart_source (Rn n) _)⟩

variable {g : SourceMetric n N} {j : N → H0 K} {h : U → N}

lemma coordinateSplitting (hj : IsometricImmersion g j) (hh : SmoothLiftN C n h)
    (x : U) (V : Velocity (j (h x))) :
    C.tension (j ∘ h) x V.val =
      mabuchiMetric (j (h x)) (dj hj.smooth (h x) (tensionN C g h x)) V +
      ∑ a, ∑ b, A.g (C.proj x) (A.c (C.proj x) (C.proj x)) a b *
        secondFundamentalFormFlat g j (h x) (differential C n h x (axis a))
          (differential C n h x (axis b)) V := by
  let i := C.proj x
  let z := A.c i i
  let r := fun w => h (C.turn x • C.lift i w)
  let e := chartAt (Rn n) (h x)
  let u := sheetCoordinates C n h x
  let F := localMap n j (h x)
  have hr : SmoothNAt n r z := smoothAtLift C hh i (C.turn x) z
    ((A.c i).map_source (A.center i))
  have hr0 : r z = h x := congrArg h (C.turn_spec x)
  have hm : r z ∈ e.source := by
    rw [hr0]
    exact mem_chart_source (Rn n) _
  have hu : ContDiffAt ℝ ∞ u z := by
    have H := hr.2
    rw [hr0] at H
    exact H
  have hu0 : u z = e (h x) := congrArg (fun p => e p) hr0
  have hF : ContDiffAt ℝ ∞ (liftPlot F) (u z) :=
    (hj.smooth (h x) (u z) (e.map_source hm)).1
  have he : C.representative (j ∘ h) i (C.turn x) =ᶠ[𝓝 z] F ∘ u := by
    have hn : ∀ᶠ w in 𝓝 z, r w ∈ e.source :=
      hr.1.tendsto (e.open_source.mem_nhds hm)
    filter_upwards [hn] with w hw
    exact (congrArg j (e.left_inv hw)).symm
  have hF0 : liftPlot F (e (h x)) = (j (h x)).coord :=
    congrArg (fun p => (j p).coord) (e.left_inv (mem_chart_source (Rn n) _))
  have H := chartTrace A i z (g.flat (h x)) F u hF hu V.val
  rw [hu0, hF0] at H
  change A.chartTension i (C.representative (j ∘ h) i (C.turn x)) z V.val = _
  rw [A.chartTension_congr i he]
  exact H

/-- The formula in an arbitrary orthonormal frame, paired with any
ambient tangent vector. -/
theorem frameSplitting (hj : IsometricImmersion g j) (hh : SmoothLiftN C n h)
    (x : U) (e : Fin d → Rn d) (he : IsFrame A (C.proj x) e)
    (V : Velocity (j (h x))) :
    C.tension (j ∘ h) x V.val =
      mabuchiMetric (j (h x)) (dj hj.smooth (h x) (tensionN C g h x)) V +
      ∑ a, secondFundamentalFormFlat g j (h x) (differential C n h x (e a))
        (differential C n h x (e a)) V := by
  rw [coordinateSplitting C hj hh x V]
  let B := pullbackSecond (mabuchi μ) (liftPlot (localMap n j (h x)))
    (g.flat (h x)) (chartAt (Rn n) (h x) (h x)) (differential C n h x) V.val
  exact congrArg (fun r : ℝ =>
    mabuchiMetric (j (h x)) (dj hj.smooth (h x) (tensionN C g h x)) V + r)
      (he B).symm

private lemma inducedPair (hj : IsometricImmersion g j) (p : N) (v w : Rn n) :
    mabuchiMetric (j p) (dj hj.smooth p v) (dj hj.smooth p w) =
      g.flat p (chartAt (Rn n) p p) v w := by
  let e := chartAt (Rn n) p
  let F := localMap n j p
  have hp : p ∈ e.source := mem_chart_source _ _
  have H := hj.metric p (e p) (e.map_source hp) v w
  change mabuchi μ (liftPlot F (e p)) (fderiv ℝ (liftPlot F) (e p) v)
    (fderiv ℝ (liftPlot F) (e p) w) = _ at H
  have he : liftPlot F (e p) = (j p).coord :=
    congrArg (fun y => (j y).coord) (e.left_inv hp)
  rw [he] at H
  exact H

lemma tangentPair (hj : IsometricImmersion g j) (hh : SmoothLiftN C n h)
    (hn : ∀ (p : N) (a b w : Rn n),
      secondFundamentalFormFlat g j p a b (dj hj.smooth p w) = 0)
    (x : U) (w : Rn n) :
    C.tension (j ∘ h) x (dj hj.smooth (h x) w).val =
      g.flat (h x) (chartAt (Rn n) (h x) (h x)) (tensionN C g h x) w := by
  rw [coordinateSplitting C hj hh x (dj hj.smooth (h x) w)]
  simp only [hn, mul_zero, Finset.sum_const_zero, add_zero]
  exact inducedPair hj _ _ _

end ComplexFiberBundle.Geometry.Mabuchi.Equivariant
end
