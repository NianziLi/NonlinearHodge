import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import NonlinearBKNMorphism.Examples.Morphisms.Noncompact
import NonlinearBKNMorphism.Examples.Linearization.RankOne
import NonlinearBKNMorphism.Examples.EllipticSections.FlatNonHiggs

/-!
# Example 6.13 — the harmonic metric in the flat fiber coordinate

In a flat chart write z for the nonzero fiber variable. The change to a
unitary frame is y = exp(-φ) z. All the formulas below extend smoothly
across z = 0, so their restriction to the punctured plane needs no choice
of a logarithm. The comoment is defined on the bracket-closed real algebra
of rotations, as allowed by Assumption 4.2.
-/

noncomputable section
namespace NonlinearBKNMorphism.GraphDegree.Noncompact.Metric

open Complex Filter VectorField HarmonicMetric
open scoped ContDiff Topology ComplexConjugate InnerProduct

variable (q : ℝ)

/-- The derivative of the logarithmic harmonic reduction in direction v. -/
def rate (v : ℂ) : ℝ := Real.log q * v.re

theorem potential_deriv (s v : ℂ) : fderiv ℝ (potential q) s v = rate q v := by
  have h : fderiv ℝ (potential q) s = Real.log q • reCLM :=
    ((reCLM.hasFDerivAt (x := s)).const_mul (Real.log q)).fderiv
  rw [h]
  rfl

/-- The real Kähler lift and the two Higgs coefficients in a flat chart. -/
def H (v : ℂ) : FieldCoeff ℂ ℂ := RankOne.coeff (rate q v)

def T (v : ℂ) : FieldCoeff ℂ ℂ := RankOne.coeff (-(Real.log q : ℂ) / 2 * v)

def U (v : ℂ) : FieldCoeff ℂ ℂ := RankOne.coeff (-(Real.log q : ℂ) / 2 * conj v)

def horizontal (p : ℂ × ℂ) (v : ℂ) : ℂ × ℂ := (v, H q v p)

def flatLift (p : ℂ × ℂ) (v : ℂ) : ℂ × ℂ := (v, (H q + T q + U q) v p)

theorem T_apply (v s z : ℂ) : T q v (s,z) = -(Real.log q : ℂ) / 2 * v * z := rfl

theorem T_one (s z : ℂ) : T q 1 (s,z) = -(partialPotential q s) * z := by
  rw [T_apply, mul_one, higgs_coefficient]

theorem sum_zero : H q + T q + U q = 0 := by
  funext v p
  change (rate q v : ℂ) * p.2 + (-(Real.log q : ℂ) / 2 * v) * p.2 +
    (-(Real.log q : ℂ) / 2 * conj v) * p.2 = 0
  rw [add_assoc, ← add_mul, ← mul_add, Complex.add_conj]
  simp only [rate, Complex.ofReal_mul, Complex.ofReal_ofNat]
  ring

theorem flatLift_apply (p : ℂ × ℂ) (v : ℂ) : flatLift q p v = (v,0) := by
  rw [flatLift, sum_zero]
  rfl

theorem horizontal_smooth : ContDiff ℝ ∞ (fun p : (ℂ × ℂ) × ℂ => horizontal q p.1 p.2) := by
  have h : ContDiff ℝ ∞ (fun p : (ℂ × ℂ) × ℂ => Real.log q * p.2.re) :=
    contDiff_const.mul (reCLM.contDiff.comp contDiff_snd)
  exact contDiff_snd.prodMk ((ofRealCLM.contDiff.comp h).mul contDiff_fst.snd)

theorem horizontal_linear (p : ℂ × ℂ) : IsLinearMap ℝ (horizontal q p) := by
  constructor
  · intro a b
    apply Prod.ext
    · rfl
    · simp [horizontal,H,rate,RankOne.coeff,add_mul,mul_add]
  · intro a b
    apply Prod.ext
    · rfl
    · simp [horizontal,H,rate,RankOne.coeff,Complex.real_smul]
      ring

theorem T_linear (p : ℂ × ℂ) : IsLinearMap ℂ (fun v => T q v p) := by
  constructor
  · intro a b
    simp [T,RankOne.coeff,add_mul,mul_add]
  · intro a b
    simp [T,RankOne.coeff]
    ring

theorem fiber_holomorphic (s v : ℂ) :
    Differentiable ℂ (fiber (H q v) s) ∧ Differentiable ℂ (fiber (T q v) s) ∧
      Differentiable ℂ (fiber (U q v) s) := by
  unfold H T U fiber RankOne.coeff
  exact ⟨by fun_prop, by fun_prop, by fun_prop⟩

theorem part01_H (v : ℂ) :
    part01 (H q) v = RankOne.coeff ((2:ℂ)⁻¹ * (rate q v + I * rate q (I * v))) := by
  funext p
  simp only [part01, H, RankOne.coeff, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  ring

/-- Both curvature and pseudocurvature identities hold as functions of (s,z).
In particular they hold on the punctured fibers, independently of any section. -/
theorem equations (v w : ℂ) :
    curvature (H q) v w = 0 ∧ curvature (H q + T q + U q) v w = 0 ∧
    (dbar (part01 (H q) w) v - dbar (part01 (H q) v) w +
      vbracket (part01 (H q) v) (part01 (H q) w)) = 0 ∧
    (dbar (T q w) v + vbracket (part01 (H q) v) (T q w)) = 0 ∧
    vbracket (T q v) (T q w) = 0 := by
  have h (a : ℂ) : (H q + T q + U q) a = RankOne.coeff 0 := by
    rw [sum_zero]
    funext p
    simp [RankOne.coeff]
  simp only [curvature, h, part01_H, H, T, dbar, RankOne.coeff_base, RankOne.coeff_bracket]
  simp

/-- The real infinitesimal circle action, parameterized by its speed. -/
def rotation (a : ℝ) (z : ℂ) : ℂ := (a : ℂ) * I * z

theorem real_form (v s : ℂ) :
    let X := rotation (-(Real.log q) / 2 * v.im)
    let Y := rotation (Real.log q / 2 * v.re)
    fiber (T q v) s = theta X Y ∧ fiber (U q v) s = thetaBar X Y := by
  constructor <;> funext z <;> apply Complex.ext <;>
    simp [rotation,theta,thetaBar,T,U,fiber,RankOne.coeff,Complex.mul_re,Complex.mul_im] <;> ring

/-- The real dilation from the flat chart to a unitary frame. -/
def factor (s : ℂ) := Real.exp (-potential q s)

def weight (s : ℂ) := factor q s ^ 2

def unitary (p : ℂ × ℂ) := factor q p.1 • p.2

def g (s : ℂ) (_z u v : ℂ) := weight q s * (inner ℂ u v).re

def omega (s u v : ℂ) := weight q s * area u v

theorem factor_pos (s : ℂ) : 0 < factor q s := Real.exp_pos _

theorem weight_pos (s : ℂ) : 0 < weight q s := pow_pos (factor_pos q s) 2

theorem factor_smooth : ContDiff ℝ ∞ (factor q) := by
  have hp : ContDiff ℝ ∞ (potential q) := contDiff_const.mul reCLM.contDiff
  exact hp.neg.exp

theorem weight_smooth : ContDiff ℝ ∞ (weight q) := (factor_smooth q).pow 2

theorem unitary_smooth : ContDiff ℝ ∞ (unitary q) :=
  ((factor_smooth q).comp contDiff_fst).smul contDiff_snd

theorem unitary_nonzero (s z : ℂ) (hz : z ≠ 0) : unitary q (s,z) ≠ 0 :=
  smul_ne_zero (factor_pos _ _).ne' hz

theorem factor_deriv (s v : ℂ) : fderiv ℝ (factor q) s v = -factor q s * rate q v := by
  have hg : DifferentiableAt ℝ (potential q) s := by unfold potential; fun_prop
  rw [show fderiv ℝ (factor q) s = _ from hg.hasFDerivAt.neg.exp.fderiv]
  change factor q s * -(fderiv ℝ (potential q) s v) = _
  rw [potential_deriv]
  ring

theorem weight_deriv (s v : ℂ) : fderiv ℝ (weight q) s v = -2 * weight q s * rate q v := by
  have hd := ((factor_smooth q).differentiable (by simp) s).hasFDerivAt
  rw [show fderiv ℝ (weight q) s = _ from (hd.pow 2).fderiv]
  simp [weight, factor_deriv]
  ring

/-- The Euclidean form transported by the reduction is positive. -/
theorem positive (s z : ℂ) (hz : z ≠ 0) : 0 < omega q s z (I * z) := by
  have hp := Examples.Square.positive_area z hz
  rw [Examples.Square.areaForm_apply] at hp
  exact mul_pos (weight_pos q s) hp

theorem omega_metric (s z u v : ℂ) : omega q s u v = g q s z (I * u) v := by
  unfold omega g
  congr 1
  simp [area,RCLike.inner_apply,Complex.mul_re]
  ring

theorem metric_lie (s c z u v : ℂ) :
    metricLie (g q s) (fun w => c * w) z u v = 2 * c.re * g q s z u v := by
  simp only [metricLie, lieBracket, g, RankOne.fiber_deriv,
    fderiv_const_apply, zero_apply, zero_sub]
  simp [RCLike.inner_apply,Complex.mul_re,Complex.mul_im]
  ring

/-- Infinitesimal metric compatibility of the real horizontal lift. -/
theorem kahler (s z a u v : ℂ) :
    fderiv ℝ (fun t => g q t z u v) s a +
      metricLie (g q s) (fiber (H q a) s) z u v = 0 := by
  have hd := (((weight_smooth q).differentiable (by simp) s).hasFDerivAt.mul_const
    (inner ℂ u v).re)
  rw [show fderiv ℝ (fun t => g q t z u v) s = _ from hd.fderiv]
  change (inner ℂ u v).re * fderiv ℝ (weight q) s a +
    metricLie (g q s) (fun w => (rate q a : ℂ) * w) z u v = 0
  rw [weight_deriv,metric_lie,ofReal_re]
  unfold g
  ring

theorem killing (s z u v : ℂ) (a : ℝ) :
    metricLie (g q s) (rotation a) z u v = 0 := by
  unfold rotation
  rw [metric_lie]
  simp

def vertical (p v : ℂ × ℂ) := v.2 - H q v.1 p

theorem unitary_deriv (p v : ℂ × ℂ) :
    fderiv ℝ (unitary q) p v = factor q p.1 • vertical q p v := by
  have hd := ((factor_smooth q).differentiable (by simp) p.1).hasFDerivAt
  rw [show fderiv ℝ (unitary q) p = _ from
    ((hd.comp p hasFDerivAt_fst).smul hasFDerivAt_snd).fderiv]
  change factor q p.1 • v.2 + (fderiv ℝ (factor q) p.1 v.1) • p.2 = _
  rw [factor_deriv]
  simp only [vertical,H,RankOne.coeff,real_smul,ofReal_mul,ofReal_neg]
  ring

/-- The total real two-form is the pullback of Euclidean area under the
unitary fiber coordinate. Its kernel is the Kähler horizontal space. -/
def omegaX (p : ℂ × ℂ) : (ℂ × ℂ) [⋀^Fin 2]→L[ℝ] ℝ :=
  Examples.Square.areaForm.compContinuousLinearMap (fderiv ℝ (unitary q) p)

theorem area_smul (r : ℝ) (u v : ℂ) : area (r • u) (r • v) = r ^ 2 * area u v := by
  simp [area,real_smul]
  ring

theorem omegaX_apply (p v w : ℂ × ℂ) :
    omegaX q p ![v,w] = omega q p.1 (vertical q p v) (vertical q p w) := by
  rw [omegaX,ContinuousAlternatingMap.compContinuousLinearMap_apply]
  have he : fderiv ℝ (unitary q) p ∘ ![v,w] =
      ![fderiv ℝ (unitary q) p v, fderiv ℝ (unitary q) p w] := by
    funext i
    fin_cases i <;> rfl
  rw [he,Examples.Square.areaForm_apply,unitary_deriv,unitary_deriv]
  exact area_smul _ _ _

theorem omegaX_smooth : ContDiff ℝ ∞ (omegaX q) := by
  rw [contDiff_iff_contDiffAt]
  intro p
  have h := (contMDiffAt_iff_contDiffAt.mpr
    ((unitary_smooth q).contDiffAt.fderiv_right (x₀ := p) (m := ∞) (by simp)))
    |>.compContinuousLinearMapCLM (ι := Fin 2) (F₃ := ℝ)
  exact contMDiffAt_iff_contDiffAt.mp
    (h.clm_apply (contMDiffAt_const (c := Examples.Square.areaForm)))

theorem omegaX_closed (p : ℂ × ℂ) : extDeriv (omegaX q) p = 0 := by
  have ha : DifferentiableAt ℝ (fun _ : ℂ => Examples.Square.areaForm) (unitary q p) :=
    differentiableAt_const _
  have he := extDeriv_pullback ha ((unitary_smooth q).contDiffAt (x := p))
    (by simp [minSmoothness]; infer_instance)
  refine he.trans ?_
  rw [extDeriv, (hasFDerivAt_const Examples.Square.areaForm _).fderiv]
  apply ContinuousAlternatingMap.ext
  intro v
  simp [ContinuousAlternatingMap.alternatizeUncurryFin_apply]

theorem vertical_zero (p : ℂ × ℂ) (v : ℂ) : vertical q p (0,v) = v := by
  simp [vertical,H,rate,RankOne.coeff]

theorem omegaX_vertical (p : ℂ × ℂ) (v w : ℂ) :
    omegaX q p ![(0,v),(0,w)] = omega q p.1 v w := by
  rw [omegaX_apply,vertical_zero,vertical_zero]

theorem horizontal_iff (p v : ℂ × ℂ) :
    (∀ w : ℂ, omegaX q p ![v,(0,w)] = 0) ↔ v = horizontal q p v.1 := by
  simp_rw [omegaX_apply,vertical_zero]
  constructor
  · intro h
    have he : vertical q p v = 0 := by
      by_contra hv
      exact (positive q _ _ hv).ne' (h _)
    exact Prod.ext rfl (sub_eq_zero.mp he)
  · intro h w
    have he : v.2 = H q v.1 p := congrArg Prod.snd h
    simp [vertical,he,omega,area]

/-- The almost complex structure defined by the splitting. -/
def J (p v : ℂ × ℂ) : ℂ × ℂ :=
  (I * v.1, H q (I * v.1) p + I * vertical q p v)

theorem vertical_J (p v : ℂ × ℂ) :
    vertical q p (J q p v) = I * vertical q p v := by
  simp [vertical,J]

theorem J_squared (p v : ℂ × ℂ) : J q p (J q p v) = -v := by
  rw [J, vertical_J]
  change (I * (I * v.1), H q (I * (I * v.1)) p + I * (I * vertical q p v)) = -v
  simp only [← mul_assoc, I_mul_I,neg_one_mul]
  apply Prod.ext
  · rfl
  · simp [vertical,H,rate,RankOne.coeff]
    abel

theorem omegaX_type (p v w : ℂ × ℂ) :
    omegaX q p ![J q p v,J q p w] = omegaX q p ![v,w] := by
  rw [omegaX_apply,omegaX_apply,vertical_J,vertical_J]
  unfold omega
  congr 1
  simp [area]
  ring

/-- The infinitesimal rotations form a faithful abelian real algebra on ℂ*. -/
theorem rotation_injective (z : ℂ) (hz : z ≠ 0) :
    Function.Injective (fun a => rotation a z) := by
  intro a b h
  exact ofReal_injective (mul_right_cancel₀ I_ne_zero (mul_right_cancel₀ hz h))

theorem rotation_linear (z : ℂ) : IsLinearMap ℝ (fun a => rotation a z) := by
  constructor
  · intro a b
    simp [rotation, add_mul]
  · intro a b
    simp [rotation,real_smul]
    ring

theorem rotation_holomorphic (a : ℝ) : Differentiable ℂ (rotation a) := by
  unfold rotation
  fun_prop

theorem rotation_bracket (a b : ℝ) :
    lieBracket ℝ (rotation a) (rotation b) = rotation 0 := by
  funext z
  unfold rotation
  simp only [lieBracket,RankOne.fiber_deriv,ofReal_zero]
  ring

theorem omega_mul (s c u v : ℂ) :
    omega q s (c * u) (c * v) = ‖c‖ ^ 2 * omega q s u v := by
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  simp only [omega,area,mul_re,mul_im]
  ring

theorem stabilizer (s c : ℂ) :
    (∀ u v, omega q s (c * u) (c * v) = omega q s u v) ↔ ‖c‖ = 1 := by
  simp_rw [omega_mul]
  constructor
  · intro h
    have hp := positive q s 1 one_ne_zero
    have e : ‖c‖ ^ 2 = 1 := mul_right_cancel₀ hp.ne'
      ((h 1 (I * 1)).trans (one_mul _).symm)
    nlinarith [norm_nonneg c]
  · intro h u v
    simp [h]

/-- The comoment, evaluated on the speed in the real Lie algebra. -/
def mu (s z : ℂ) (a : ℝ) := a * (weight q s * moment z)

theorem mu_linear (s z : ℂ) : IsLinearMap ℝ (mu q s z) := by
  constructor
  · exact fun a b => add_mul _ _ _
  · exact fun a b => mul_assoc _ _ _

theorem mu_smooth : ContDiff ℝ ∞ (fun p : (ℂ × ℂ) × ℝ => mu q p.1.1 p.1.2 p.2) := by
  have h : ContDiff ℝ ∞ moment :=
    contDiff_const.mul ((reCLM.contDiff.pow 2).add (imCLM.contDiff.pow 2))
  exact contDiff_snd.mul (((weight_smooth q).comp contDiff_fst.fst).mul
    (h.comp contDiff_fst.snd))

theorem hamiltonian (s z v : ℂ) (a : ℝ) :
    fderiv ℝ (fun w => mu q s w a) z v = -omega q s (rotation a z) v := by
  have h : ContDiff ℝ ∞ moment :=
    contDiff_const.mul ((reCLM.contDiff.pow 2).add (imCLM.contDiff.pow 2))
  have hm := (((h.differentiable (by simp) z).hasFDerivAt.const_mul (weight q s)).const_mul a)
  rw [show fderiv ℝ (fun w => mu q s w a) z = _ from hm.fderiv]
  change a * (weight q s * fderiv ℝ moment z v) = _
  have h' : fderiv ℝ moment z v = -area (I * z) v :=
    neg_eq_iff_eq_neg.mp (circle_hamiltonian _ _).symm
  rw [h']
  simp [omega,area,rotation]
  ring

theorem equivariant (s z : ℂ) (a b : ℝ) :
    lieBracket ℝ (rotation a) (rotation b) = rotation 0 ∧
      mu q s z 0 = omega q s (rotation a z) (rotation b z) := by
  refine ⟨rotation_bracket _ _, ?_⟩
  simp only [mu,omega,area,rotation,mul_re,mul_im,ofReal_im,ofReal_re,I_re,I_im]
  ring

theorem mu_unitary (p : ℂ × ℂ) (a : ℝ) : mu q p.1 p.2 a = a * moment (unitary q p) := by
  simp only [mu, weight, unitary, moment, real_smul, mul_re, mul_im, ofReal_im, ofReal_re]
  ring

/-- The vertical vector field of a varying section of the rotation algebra. -/
def generator (a : ℂ → ℝ) (p : ℂ × ℂ) : ℂ × ℂ := (0,rotation (a p.1) p.2)

def lift (V : ℂ → ℂ) (p : ℂ × ℂ) := horizontal q p (V p.1)

private theorem lift_deriv (V : ℂ → ℂ) (p : ℂ × ℂ) (hV : DifferentiableAt ℝ V p.1)
    (w : ℂ) :
    fderiv ℝ (lift q V) p (0,w) = (0,(rate q (V p.1) : ℂ) * w) := by
  let c := fun t : ℂ => ofRealCLM (Real.log q * reCLM (V t))
  have hc : DifferentiableAt ℝ c p.1 :=
    ofRealCLM.differentiableAt.comp _ ((reCLM.differentiableAt.comp _ hV).const_mul _)
  have dh := (hV.hasFDerivAt.comp p hasFDerivAt_fst).prodMk
    ((hc.hasFDerivAt.comp p hasFDerivAt_fst).mul hasFDerivAt_snd)
  rw [show fderiv ℝ (lift q V) p = _ from dh.fderiv]
  simp [c, rate]

private theorem generator_deriv (a : ℂ → ℝ) (p : ℂ × ℂ) (ha : DifferentiableAt ℝ a p.1)
    (v w : ℂ) :
    fderiv ℝ (generator a) p (v,w) =
      (0, rotation (a p.1) w + rotation (fderiv ℝ a p.1 v) p.2) := by
  have hc := (ofRealCLM.hasFDerivAt.comp p (ha.hasFDerivAt.comp p hasFDerivAt_fst)).mul_const I
  have dh := (hasFDerivAt_const (0:ℂ) p).prodMk (hc.mul hasFDerivAt_snd)
  rw [show fderiv ℝ (generator a) p = _ from dh.fderiv]
  simp [rotation]
  ring

/-- Preservation of the rotation algebra for arbitrary local base fields. -/
theorem preserves (V : ℂ → ℂ) (a : ℂ → ℝ) (p : ℂ × ℂ)
    (hV : DifferentiableAt ℝ V p.1) (ha : DifferentiableAt ℝ a p.1) :
    lieBracket ℝ (lift q V) (generator a) p =
      generator (fun s => fderiv ℝ a s (V s)) p := by
  rw [lieBracket]
  change fderiv ℝ (generator a) p (V p.1,H q (V p.1) p) -
    fderiv ℝ (lift q V) p (0,rotation (a p.1) p.2) = _
  rw [generator_deriv a p ha,lift_deriv q V p hV]
  apply Prod.ext
  · exact sub_zero _
  · simp only [generator,rotation,H,RankOne.coeff,Prod.snd_sub]
    ring

/-- The derivative of the comoment in a horizontal direction equals the
comoment of the bracket computed in `preserves`. -/
theorem parallel (V : ℂ → ℂ) (a : ℂ → ℝ) (p : ℂ × ℂ) (ha : DifferentiableAt ℝ a p.1) :
    fderiv ℝ (fun t : ℂ × ℂ => mu q t.1 t.2 (a t.1)) p (lift q V p) =
      mu q p.1 p.2 (fderiv ℝ a p.1 (V p.1)) := by
  have h : ContDiff ℝ ∞ moment :=
    contDiff_const.mul ((reCLM.contDiff.pow 2).add (imCLM.contDiff.pow 2))
  have hm := ((h.differentiable (by simp) (unitary q p)).hasFDerivAt.comp p
    (((unitary_smooth q).differentiable (by simp) p).hasFDerivAt))
  have dh := (ha.hasFDerivAt.comp p hasFDerivAt_fst).mul hm
  simp_rw [mu_unitary]
  rw [show fderiv ℝ (fun t : ℂ × ℂ => a t.1 * moment (unitary q t)) p = _ from dh.fderiv]
  change a p.1 * fderiv ℝ moment (unitary q p) (fderiv ℝ (unitary q) p (lift q V p)) +
    moment (unitary q p) * fderiv ℝ a p.1 (V p.1) = _
  have hv : vertical q p (lift q V p) = 0 := sub_self _
  rw [unitary_deriv,hv,smul_zero,map_zero,mul_zero,zero_add,mul_comm]

section Transition

variable {q} (h₀ : 0 < q)

/-- The change of flat chart under a base period. -/
def shift (q : ℝ) (m n : ℤ) (p : ℂ × ℂ) : ℂ × ℂ :=
  (p.1 + (m + n * I), (q ^ m) • p.2)

def tangentShift (q : ℝ) (m : ℤ) (v : ℂ × ℂ) : ℂ × ℂ := (v.1, (q ^ m) • v.2)

theorem shift_deriv (q : ℝ) (m n : ℤ) (p v : ℂ × ℂ) :
    fderiv ℝ (shift q m n) p v = tangentShift q m v := by
  have h := ((hasFDerivAt_fst (𝕜 := ℝ) (p := p)).add_const ((m:ℂ) + n * I)).prodMk
    (hasFDerivAt_snd.const_smul (q ^ m))
  exact DFunLike.congr_fun h.fderiv v

theorem shift_coeff (q : ℝ) (m n : ℤ) (p : ℂ × ℂ) (c : ℂ) :
    RankOne.coeff c (shift q m n p) = (q ^ m) • RankOne.coeff c p := by
  simp only [RankOne.coeff,shift,real_smul]
  ring

theorem shift_lifts (q : ℝ) (m n : ℤ) (p : ℂ × ℂ) (v : ℂ) :
    fderiv ℝ (shift q m n) p (horizontal q p v) = horizontal q (shift q m n p) v ∧
    T q v (shift q m n p) = (q ^ m) • T q v p ∧
    U q v (shift q m n p) = (q ^ m) • U q v p ∧
    fderiv ℝ (shift q m n) p (flatLift q p v) = flatLift q (shift q m n p) v := by
  rw [shift_deriv,shift_deriv,flatLift_apply,flatLift_apply]
  exact ⟨Prod.ext rfl (shift_coeff _ _ _ _ _).symm,shift_coeff _ _ _ _ _,
    shift_coeff _ _ _ _ _,Prod.ext rfl (smul_zero _)⟩

include h₀

theorem factor_shift (m n : ℤ) (s : ℂ) :
    factor q (s + (m + n * I)) * q ^ m = factor q s := by
  rw [factor,potential_equivariant,neg_add,Real.exp_add,mul_assoc,
    Real.exp_neg (Real.log _),Real.exp_log (zpow_pos h₀ m),
    inv_mul_cancel₀ (zpow_pos h₀ m).ne',mul_one]
  rfl

theorem unitary_shift (m n : ℤ) (p : ℂ × ℂ) :
    unitary q (shift q m n p) = unitary q p := by
  simp only [unitary,shift,smul_smul,factor_shift h₀]

theorem metric_shift (m n : ℤ) (s z u v : ℂ) :
    g q (s + (m + n * I)) ((q ^ m) • z) ((q ^ m) • u) ((q ^ m) • v) =
      g q s z u v := by
  unfold g weight
  rw [← factor_shift h₀ m n s]
  simp [RCLike.inner_apply,real_smul,Complex.mul_re,Complex.mul_im,-ofReal_zpow]
  ring

theorem mu_shift (m n : ℤ) (p : ℂ × ℂ) (a : ℝ) :
    mu q (shift q m n p).1 (shift q m n p).2 a = mu q p.1 p.2 a := by
  rw [mu_unitary,mu_unitary,unitary_shift h₀]

/-- Agreement of the closed real (1,1)-form under every transition. -/
theorem omegaX_shift (m n : ℤ) (p : ℂ × ℂ) :
    (omegaX q (shift q m n p)).compContinuousLinearMap (fderiv ℝ (shift q m n) p) =
      omegaX q p := by
  have hs : DifferentiableAt ℝ (shift q m n) p := by unfold shift; fun_prop
  have hu := (unitary_smooth q).differentiable (by simp) (shift q m n p)
  have hd := fderiv_comp p (g := unitary q) hu hs
  rw [show unitary q ∘ shift q m n = unitary q from funext (unitary_shift h₀ m n)] at hd
  unfold omegaX
  rw [hd]
  rfl

variable (h₁ : q < 1)

/-- The descended comoment is a function of the height on the actual quotient. -/
def globalMu (q : ℝ) (h₀ : 0 < q) (h₁ : q < 1) (x : Source q h₀ h₁) (a : ℝ) :=
  a * (Real.exp (height q h₀ h₁ x) ^ 2 / 2)

theorem globalMu_apply (s w : ℂ) (a : ℝ) :
    globalMu q h₀ h₁ (point q h₀ h₁ (s,w)) a = mu q s (Complex.exp w) a := by
  change a * (Real.exp (w.re - potential q s) ^ 2 / 2) = _
  rw [sub_eq_add_neg,Real.exp_add,mu,moment_norm,Complex.norm_exp,weight,factor]
  ring

end Transition

theorem rotation_bracket_closed (a b : ℝ) :
    ∃ c : ℝ, lieBracket ℝ (rotation a) (rotation b) = rotation c :=
  ⟨0,rotation_bracket _ _⟩

theorem H_smooth (v : ℂ) : ContDiff ℝ ∞ (H q v) := by
  unfold H RankOne.coeff
  fun_prop

theorem T_smooth (v : ℂ) : ContDiff ℝ ∞ (T q v) := by
  unfold T RankOne.coeff
  fun_prop

theorem U_smooth (v : ℂ) : ContDiff ℝ ∞ (U q v) := by
  unfold U RankOne.coeff
  fun_prop

theorem gauge_identifies_J (p v : ℂ × ℂ) :
    fderiv ℝ (unitary q) p (J q p v) = I * fderiv ℝ (unitary q) p v := by
  rw [unitary_deriv,unitary_deriv,vertical_J,real_smul,real_smul]
  ring

theorem gauge_horizontal (p : ℂ × ℂ) (v : ℂ) :
    fderiv ℝ (unitary q) p (horizontal q p v) = 0 := by
  rw [unitary_deriv, show vertical q p (horizontal q p v) = 0 from sub_self _,smul_zero]

/-- The actual (1,0) component and its metric conjugate are generated by
holomorphic Hamiltonian Killing fields. -/
theorem adapted (s v : ℂ) :
    ∃ a b : ℝ,
      fiber (T q v) s = theta (rotation a) (rotation b) ∧
      fiber (U q v) s = thetaBar (rotation a) (rotation b) ∧
      ∀ t ∈ ({a,b} : Set ℝ), Differentiable ℂ (rotation t) ∧
        (∀ z u w, metricLie (g q s) (rotation t) z u w = 0) ∧
        (∀ z u, fderiv ℝ (fun w => mu q s w t) z u = -omega q s (rotation t z) u) := by
  exact ⟨_,_,(real_form q v s).1,(real_form q v s).2, fun t _ =>
    ⟨rotation_holomorphic t,fun z u w => killing q s z u w t,
      fun z u => hamiltonian q s z u t⟩⟩

/-- Assumption 4.2(3) on the whole real rotation algebra. The hypotheses
only concern local differentiability of the two input fields. -/
theorem parallel_comoment (V : ℂ → ℂ) (a : ℂ → ℝ) (p : ℂ × ℂ)
    (hV : DifferentiableAt ℝ V p.1) (ha : DifferentiableAt ℝ a p.1) :
    ∃ b : ℝ, lieBracket ℝ (lift q V) (generator a) p = (0,rotation b p.2) ∧
      fderiv ℝ (fun t : ℂ × ℂ => mu q t.1 t.2 (a t.1)) p (lift q V p) =
        mu q p.1 p.2 b :=
  ⟨fderiv ℝ a p.1 (V p.1),preserves q V a p hV ha,parallel q V a p ha⟩

/-- The harmonic equations in flat coordinates, evaluated at an arbitrary
point of the punctured fiber. The Kähler curvature also vanishes here. -/
theorem harmonic (s z : ℂ) (hz : z ≠ 0) :
    0 < omega q s z (I * z) ∧
    (∀ v, flatLift q (s,z) v = (v,0)) ∧
    (∀ v w,
      curvature (H q) v w (s,z) = 0 ∧ curvature (H q + T q + U q) v w (s,z) = 0 ∧
      (dbar (part01 (H q) w) v - dbar (part01 (H q) v) w +
        vbracket (part01 (H q) v) (part01 (H q) w)) (s,z) = 0 ∧
      (dbar (T q w) v + vbracket (part01 (H q) v) (T q w)) (s,z) = 0 ∧
      vbracket (T q v) (T q w) (s,z) = 0) := by
  refine ⟨positive q s z hz,flatLift_apply q (s,z),fun v w => ?_⟩
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := equations q v w
  exact ⟨congrFun h₁ _,congrFun h₂ _,congrFun h₃ _,congrFun h₄ _,congrFun h₅ _⟩

end NonlinearBKNMorphism.GraphDegree.Noncompact.Metric
