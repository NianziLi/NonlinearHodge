import ComplexFiberBundle.Geometry.ComplexBundles.ProductLeviForm
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.FDeriv.Bilinear

/-! # The fiberwise Kähler potential from the Hitchin circle action -/

noncomputable section

open Complex Filter
open scoped Topology

namespace NonlinearHodge.PaperGeometry.SemisimpleEnergy.HitchinPotential

variable {S V : Type*}
  [NormedAddCommGroup S] [NormedSpace ℝ S]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The actual differential of a one-form, evaluated in constant
coordinate directions. -/
def exteriorOne (α : V → V →L[ℝ] ℝ) (x a b : V) : ℝ :=
  fderiv ℝ (fun y => α y b) x a - fderiv ℝ (fun y => α y a) x b

/-- The derivative of the pullback of a two-form along an infinitesimal
flow, in constant coordinate directions. -/
def lieTwo (ω : V → V →L[ℝ] V →L[ℝ] ℝ) (R : V → V) (x a b : V) : ℝ :=
  fderiv ℝ ω x (R x) a b + ω x (fderiv ℝ R x a) b + ω x a (fderiv ℝ R x b)

/-- Closedness for the two-form in constant coordinate directions. -/
def ClosedAt (ω : V → V →L[ℝ] V →L[ℝ] ℝ) (x : V) : Prop :=
  ∀ a b c, fderiv ℝ ω x a b c + fderiv ℝ ω x b c a + fderiv ℝ ω x c a b = 0

section ClosedPullback

set_option maxSynthPendingDepth 8

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Precomposition of a bilinear form in each argument, as a continuous
bilinear operation on the two precomposing linear maps. -/
def pullbackBilinear (ω : W →L[ℝ] W →L[ℝ] ℝ) :
    (V →L[ℝ] W) →L[ℝ] (V →L[ℝ] W) →L[ℝ] V →L[ℝ] V →L[ℝ] ℝ :=
  (((ContinuousLinearMap.compL ℝ V (W →L[ℝ] ℝ) (V →L[ℝ] ℝ)).comp
    (ContinuousLinearMap.compL ℝ V W ℝ).flip).flip).comp
      (ContinuousLinearMap.compL ℝ V W (W →L[ℝ] ℝ) ω)

@[simp] theorem pullbackBilinear_apply (ω : W →L[ℝ] W →L[ℝ] ℝ) (D D' : V →L[ℝ] W)
    (v w : V) : pullbackBilinear ω D D' v w = ω (D v) (D' w) := rfl

attribute [local irreducible] pullbackBilinear

set_option maxHeartbeats 500000 in
/-- A twice continuously differentiable parametrization pulls a constant closed
two-form back to a differentiable and closed two-form. -/
theorem differentiable_closed_pullback (ω : W →L[ℝ] W →L[ℝ] ℝ)
    (skew : ∀ u v, ω u v = -ω v u) (f : V → W) (x : V)
    (hf : ContDiffAt ℝ 2 f x) :
    DifferentiableAt ℝ (fun y => pullbackBilinear ω (fderiv ℝ f y) (fderiv ℝ f y)) x ∧
    ClosedAt (fun y => pullbackBilinear ω (fderiv ℝ f y) (fderiv ℝ f y)) x := by
  let D := fderiv ℝ f
  let Q := fderiv ℝ D x
  have hd : HasFDerivAt D Q x :=
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  have hp : HasFDerivAt (fun y : V => pullbackBilinear ω (D y) (D y)) _ x :=
    ContinuousLinearMap.hasFDerivAt_of_bilinear (𝕜 := ℝ) (E := V →L[ℝ] W)
      (F := V →L[ℝ] W) (G := V →L[ℝ] V →L[ℝ] ℝ) (G' := V)
      (pullbackBilinear ω) hd hd
  refine ⟨hp.differentiableAt, ?_⟩
  intro a b c
  have derivative (u v w : V) :
      fderiv ℝ (fun y => pullbackBilinear ω (D y) (D y)) x u v w =
        ω (Q u v) (D x w) + ω (D x v) (Q u w) := by
    rw [hp.fderiv]
    change pullbackBilinear ω (D x) (Q u) v w + pullbackBilinear ω (Q u) (D x) v w = _
    rw [pullbackBilinear_apply, pullbackBilinear_apply, add_comm]
  have hessian (u v : V) : Q u v = Q v u :=
    (hf.isSymmSndFDerivAt (by norm_num)).eq u v
  change fderiv ℝ (fun y => pullbackBilinear ω (D y) (D y)) x a b c +
    fderiv ℝ (fun y => pullbackBilinear ω (D y) (D y)) x b c a +
    fderiv ℝ (fun y => pullbackBilinear ω (D y) (D y)) x c a b = 0
  rw [derivative a b c, derivative b c a, derivative c a b]
  rw [hessian b a, hessian c a, hessian c b, skew (D x b) (Q a c),
    skew (D x c) (Q a b), skew (D x a) (Q b c)]
  abel

end ClosedPullback

/-- The contraction form of Cartan's formula at a point where the
two-form is closed. -/
theorem exterior_contract (ω : V → V →L[ℝ] V →L[ℝ] ℝ) (R : V → V)
    (x : V) (smooth : DifferentiableAt ℝ ω x) (field : DifferentiableAt ℝ R x)
    (skew : ∀ᶠ y in 𝓝 x, ∀ a b, ω y a b = -ω y b a)
    (closed : ClosedAt ω x) (a b : V) :
    exteriorOne (fun y => ω y (R y)) x a b = lieTwo ω R x a b := by
  have hω := smooth.hasFDerivAt
  have hR : HasFDerivAt R (fderiv ℝ R x) x := field.hasFDerivAt
  have d (v w : V) : fderiv ℝ (fun y => ω y (R y) w) x v =
      fderiv ℝ ω x v (R x) w + ω x (fderiv ℝ R x v) w := by
    have h := (hω.clm_apply hR).clm_apply (hasFDerivAt_const w x)
    rw [h.fderiv]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.zero_apply, map_zero, zero_add]
    abel
  have skewD (u v w : V) : fderiv ℝ ω x u v w = -fderiv ℝ ω x u w v := by
    have h : (fun y => ω y v w) =ᶠ[𝓝 x] fun y => -ω y w v := skew.mono fun y hy => hy v w
    have h₁ (v' w' : V) : HasFDerivAt (fun y => ω y v' w') _ x :=
      (hω.clm_apply (hasFDerivAt_const v' x)).clm_apply (hasFDerivAt_const w' x)
    simpa only [(h₁ v w).fderiv, ((h₁ w v).fun_neg).fderiv, ContinuousLinearMap.neg_apply,
      ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.zero_apply, map_zero, zero_add] using
      congrArg (fun (D : V →L[ℝ] ℝ) => D u) h.fderiv_eq
  have cyclic := closed (R x) a b
  rw [skewD a b (R x)] at cyclic
  unfold exteriorOne lieTwo
  rw [d a b, d b a, skew.self_of_nhds (fderiv ℝ R x b) a]
  linarith only [cyclic]

/-- Restriction of the actual product Levi form to a fixed fiber. -/
theorem productLevi_vertical (E : S × V → ℝ) (I₀ : S →ₗ[ℝ] S) (A : V → V →L[ℝ] V)
    (s : S) (x : V) (a b : V)
    (smooth : ContDiffAt ℝ 2 E (s,x)) (A_diff : DifferentiableAt ℝ A x) :
    productLeviForm E I₀ A (s,x) (0,a) (0,b) =
      exteriorOne (fun y => -(fderiv ℝ (fun z => E (s,z)) y).comp (A y)) x a b / 2 := by
  let ι : V → S × V := fun y => (s,y)
  let J := ContinuousLinearMap.inr ℝ S V
  have hι : HasFDerivAt ι J x := (hasFDerivAt_const s x).prodMk (hasFDerivAt_id x)
  have near : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ E (s,y) :=
    hι.continuousAt.tendsto.eventually ((smooth.eventually (by norm_num)).mono fun _ h =>
      h.differentiableAt (by norm_num))
  have eq (v : V) :
      (fun y => dCE E I₀ A (s,y) (0,v)) =ᶠ[𝓝 x]
        fun y => -((fderiv ℝ (fun z => E (s,z)) y).comp (A y)) v := by
    filter_upwards [near] with y hy
    have hin : HasFDerivAt ι J y := (hasFDerivAt_const s y).prodMk (hasFDerivAt_id y)
    change -fderiv ℝ E (s,y) (I₀ 0,A y v) = -fderiv ℝ (E ∘ ι) y (A y v)
    rw [(hy.hasFDerivAt.comp y hin).fderiv, map_zero]
    rfl
  have d (v w : V) :
      fderiv ℝ (fun y => dCE E I₀ A y (0,w)) (s,x) (0,v) =
        fderiv ℝ (fun y => -((fderiv ℝ (fun z => E (s,z)) y).comp (A y)) w) x v := by
    have grad : DifferentiableAt ℝ (fderiv ℝ E) (s,x) :=
      (smooth.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
    have AA : DifferentiableAt ℝ (fun z : S × V => A z.2) (s,x) :=
      A_diff.comp (s,x) differentiableAt_snd
    have vv : DifferentiableAt ℝ (fun z : S × V => A z.2 w) (s,x) :=
      AA.clm_apply (differentiableAt_const w)
    have h : DifferentiableAt ℝ (fun y => dCE E I₀ A y (0,w)) (s,x) :=
      (grad.clm_apply ((differentiableAt_const (I₀ (0 : S))).prodMk vv)).neg
    have h' := (h.hasFDerivAt.comp x hι).fderiv
    have g := (eq w).fderiv_eq (𝕜 := ℝ)
    change fderiv ℝ ((fun y => dCE E I₀ A y (0,w)) ∘ ι) x = _ at g
    rw [h'] at g
    exact congrArg (fun (D : V →L[ℝ] ℝ) => D v) g
  simp only [productLeviForm, exteriorOne, ContinuousLinearMap.neg_apply, d]

section FamilyDerivatives

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The infinitesimal generator of a rotation written in a product
chart, computed from the time coordinate. -/
def rotationVector (rotate : ℝ × W → W) (x : W) : W :=
  fderiv ℝ rotate (0,x) (1,0)

theorem rotation_hasDerivAt (rotate : ℝ × W → W) (x : W)
    (smooth : DifferentiableAt ℝ rotate (0,x)) :
    HasDerivAt (fun t => rotate (t,x)) (rotationVector rotate x) 0 :=
  smooth.hasFDerivAt.comp_hasDerivAt 0
    ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) x))

private theorem spatial_derivative (rotate : ℝ × W → W) (t : ℝ) (x : W)
    (h : DifferentiableAt ℝ rotate (t,x)) :
    fderiv ℝ (fun y => rotate (t,y)) x =
      (fderiv ℝ rotate (t,x)).comp (ContinuousLinearMap.inr ℝ ℝ W) :=
  (h.hasFDerivAt.comp x ((hasFDerivAt_const t x).prodMk (hasFDerivAt_id x))).fderiv

private theorem rotationVector_hasFDerivAt (rotate : ℝ × W → W) (x : W)
    (h : ContDiffAt ℝ 2 rotate (0,x)) :
    HasFDerivAt (rotationVector rotate)
      (((fderiv ℝ (fderiv ℝ rotate) (0,x)).flip (1,0)).comp (ContinuousLinearMap.inr ℝ ℝ W)) x := by
  have d : DifferentiableAt ℝ (fderiv ℝ rotate) (0,x) :=
    (h.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hd := d.hasFDerivAt
  have hin : HasFDerivAt (fun y : W => ((0 : ℝ),y)) (ContinuousLinearMap.inr ℝ ℝ W) x :=
    (hasFDerivAt_const (0 : ℝ) x).prodMk (hasFDerivAt_id x)
  have result := (hd.comp x hin).clm_apply (hasFDerivAt_const ((1,0) : ℝ × W) x)
  refine result.congr_fderiv ?_
  ext v
  simp

theorem rotationVector_differentiableAt (rotate : ℝ × W → W) (x : W)
    (smooth : ContDiffAt ℝ 2 rotate (0,x)) : DifferentiableAt ℝ (rotationVector rotate) x :=
  (rotationVector_hasFDerivAt rotate x smooth).differentiableAt

set_option maxHeartbeats 500000 in
/-- The linearization of the spatial derivative of the rotation
follows by equality of the two mixed derivatives. -/
theorem hasDerivAt_spatial_derivative (rotate : ℝ × W → W) (x : W)
    (h : ContDiffAt ℝ 2 rotate (0,x)) :
    HasDerivAt (fun t : ℝ => fderiv ℝ (fun y => rotate (t,y)) x)
      (fderiv ℝ (rotationVector rotate) x) 0 := by
  have d : DifferentiableAt ℝ (fderiv ℝ rotate) (0,x) :=
    (h.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hd := d.hasFDerivAt
  have time : HasDerivAt (fun t : ℝ => (t,x)) (1,0) 0 :=
    (hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) x)
  let j := ContinuousLinearMap.inr ℝ ℝ W
  have dcomp := (hd.comp_hasDerivAt 0 time).clm_comp (hasDerivAt_const (0 : ℝ) j)
  have near : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ rotate (t,x) :=
    time.continuousAt.tendsto.eventually ((h.eventually (by norm_num)).mono fun _ ht =>
      ht.differentiableAt (by norm_num))
  have germ : (fun t : ℝ => fderiv ℝ (fun y => rotate (t,y)) x) =ᶠ[𝓝 0]
      (fun t => (fderiv ℝ rotate (t,x)).comp j) :=
    near.mono fun t ht => spatial_derivative rotate t x ht
  refine (dcomp.congr_of_eventuallyEq germ).congr_deriv ?_
  rw [(rotationVector_hasFDerivAt rotate x h).fderiv]
  ext v
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.zero_apply, map_zero, add_zero, ContinuousLinearMap.inr_apply]
  exact (h.isSymmSndFDerivAt (by norm_num)).eq (1,0) (0,v)

end FamilyDerivatives

set_option maxHeartbeats 500000 in
/-- The actual pullback derivative along the rotation is the coordinate
Lie derivative. -/
theorem hasDerivAt_pullbackTwo (ω : V → V →L[ℝ] V →L[ℝ] ℝ)
    (rotate : ℝ × V → V) (x : V) (a b : V)
    (smooth : DifferentiableAt ℝ ω x) (rotation_smooth : ContDiffAt ℝ 2 rotate (0,x))
    (atZero : (fun y => rotate (0,y)) =ᶠ[𝓝 x] id) :
    HasDerivAt (fun t => ω (rotate (t,x))
      (fderiv ℝ (fun y => rotate (t,y)) x a) (fderiv ℝ (fun y => rotate (t,y)) x b))
      (lieTwo ω (rotationVector rotate) x a b) 0 := by
  have dr := rotation_hasDerivAt rotate x (rotation_smooth.differentiableAt (by norm_num))
  have point : rotate (0,x) = x := atZero.eq_of_nhds
  have hω : HasFDerivAt ω (fderiv ℝ ω x) (rotate (0,x)) := by
    rw [point]
    exact smooth.hasFDerivAt
  let J : ℝ → V →L[ℝ] V := fun t => fderiv ℝ (fun y => rotate (t,y)) x
  let R := rotationVector rotate
  have idD : J 0 = ContinuousLinearMap.id ℝ V := by
    have h := atZero.fderiv_eq (𝕜 := ℝ)
    rw [fderiv_id] at h
    exact h
  have dJ : HasDerivAt J (fderiv ℝ R x) 0 :=
    hasDerivAt_spatial_derivative rotate x rotation_smooth
  have d (v : V) : HasDerivAt (fun t => J t v) (fderiv ℝ R x v) 0 :=
    (dJ.clm_apply (hasDerivAt_const (0 : ℝ) v)).congr_deriv (by
      simp only [ContinuousLinearMap.zero_apply, map_zero, add_zero])
  have dω : HasDerivAt (fun t => ω (rotate (t,x))) (fderiv ℝ ω x (R x)) 0 :=
    HasFDerivAt.comp_hasDerivAt (l := ω) (l' := fderiv ℝ ω x) 0 hω dr
  have da : HasDerivAt (fun t => ω (rotate (t,x)) (J t a))
      (fderiv ℝ ω x (R x) a + ω x (fderiv ℝ R x a)) 0 :=
    (dω.clm_apply (d a)).congr_deriv (by rw [point, idD, ContinuousLinearMap.id_apply])
  refine (da.clm_apply (d b)).congr_deriv ?_
  rw [point, idD]
  simp only [ContinuousLinearMap.id_apply, ContinuousLinearMap.add_apply, lieTwo, R]

/-- The complex phase of the circle action on Higgs fields. -/
def higgsPhase (t : ℝ) : ℂ := Complex.exp ((t : ℂ) * I)

theorem higgsPhase_hasDerivAt : HasDerivAt higgsPhase I 0 := by
  have cast : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 0 :=
    ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_id (0 : ℝ))
  have arg : HasDerivAt (fun t : ℝ => (t : ℂ) * I) I 0 := by
    simpa only [one_mul] using cast.mul_const I
  have hexp := (Complex.hasDerivAt_exp 0).hasFDerivAt.restrictScalars ℝ
  simp only [Complex.exp_zero] at hexp
  have h := hexp.comp_hasDerivAt_of_eq (0 : ℝ) arg (by simp)
  change HasDerivAt higgsPhase (I * 1) 0 at h
  simpa only [mul_one] using h

/-- In the A,B convention the holomorphic symplectic form on the B
fiber is minus the C form minus i times the A form. -/
def holomorphicPair (ωA ωC : V → V →L[ℝ] V →L[ℝ] ℝ) (x a b : V) : ℂ :=
  Complex.mk (-(ωC x a b)) (-(ωA x a b))

/-- The circle weight on the holomorphic two-form determines the sign
of the Lie derivative of the C form. -/
theorem lieTwo_of_circle_weight (ωA ωC : V → V →L[ℝ] V →L[ℝ] ℝ)
    (rotate : ℝ × V → V) (x : V) (a b : V)
    (smooth : DifferentiableAt ℝ ωC x) (rotation_smooth : ContDiffAt ℝ 2 rotate (0,x))
    (atZero : (fun y => rotate (0,y)) =ᶠ[𝓝 x] id)
    (phase : ∀ᶠ t in 𝓝 (0 : ℝ),
      holomorphicPair ωA ωC (rotate (t,x)) (fderiv ℝ (fun y => rotate (t,y)) x a)
        (fderiv ℝ (fun y => rotate (t,y)) x b) = higgsPhase t * holomorphicPair ωA ωC x a b) :
    lieTwo ωC (rotationVector rotate) x a b = -(ωA x a b) := by
  have dphase := higgsPhase_hasDerivAt.mul_const (holomorphicPair ωA ωC x a b)
  have d := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) dphase).neg
  have d' : HasDerivAt (fun t => -(higgsPhase t * holomorphicPair ωA ωC x a b).re) (-(ωA x a b)) 0 :=
    d.congr_deriv (by simp [holomorphicPair, Complex.mul_re])
  have h := phase.mono fun _ ht => by
    simpa only [holomorphicPair, neg_neg] using congrArg (fun z : ℂ => -z.re) ht
  exact (hasDerivAt_pullbackTwo ωC rotate x a b smooth rotation_smooth atZero).unique
    (d'.congr_of_eventuallyEq h)

/-- The metric pairing with a complex structure on a fiber. -/
def metricForm (g : V → V →L[ℝ] V →L[ℝ] ℝ) (J : V → V →L[ℝ] V)
    (x : V) : V →L[ℝ] V →L[ℝ] ℝ :=
  (g x).comp (J x)

/-- The product complex structure C = AB on the hyperkähler fiber. -/
def composeStructures (A B : V → V →L[ℝ] V) (x : V) : V →L[ℝ] V := (A x).comp (B x)

theorem complexStructure_skew (g : V →L[ℝ] V →L[ℝ] ℝ) (A : V →L[ℝ] V)
    (square : ∀ v, A (A v) = -v) (isometry : ∀ a b, g (A a) (A b) = g a b) (a b : V) :
    g a (A b) = -g (A a) b := by
  rw [← isometry a (A b), square, map_neg]

/-- Hitchin's potential calculation in the real convention
(dᶜE)(v) = -dE(Av). The circle has Hamiltonian -E/2 for the B form;
the change of complex structure turns that identity into the A
Kähler potential identity. -/
theorem fiberPotential_of_moment (E : S × V → ℝ) (I₀ : S →ₗ[ℝ] S)
    (A B : V → V →L[ℝ] V) (g : V → V →L[ℝ] V →L[ℝ] ℝ) (R : V → V)
    (s : S) (x : V) (a b : V)
    (smooth : ContDiffAt ℝ 2 E (s,x)) (A_diff : DifferentiableAt ℝ A x)
    (R_diff : DifferentiableAt ℝ R x)
    (c_diff : DifferentiableAt ℝ (metricForm g (composeStructures A B)) x)
    (c_skew : ∀ᶠ y in 𝓝 x, ∀ u v,
      metricForm g (composeStructures A B) y u v = -metricForm g (composeStructures A B) y v u)
    (c_closed : ClosedAt (metricForm g (composeStructures A B)) x)
    (a_skew : ∀ᶠ y in 𝓝 x, ∀ u v, g y u (A y v) = -g y (A y u) v)
    (moment : ∀ᶠ y in 𝓝 x, ∀ v, fderiv ℝ (fun z => E (s,z)) y v = -2 * g y (B y (R y)) v)
    (rotation : lieTwo (metricForm g (composeStructures A B)) R x a b = -metricForm g A x a b) :
    productLeviForm E I₀ A (s,x) (0,a) (0,b) = metricForm g A x a b := by
  let ω := metricForm g (composeStructures A B)
  have eq : (fun y => -(fderiv ℝ (fun z => E (s,z)) y).comp (A y)) =ᶠ[𝓝 x]
      fun y => (-2 : ℝ) • ω y (R y) := by
    filter_upwards [moment, a_skew] with y hy ha
    ext v
    simp only [ContinuousLinearMap.neg_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply,
      smul_eq_mul, ω, metricForm, composeStructures]
    rw [hy, ha]
    ring
  have d (u v : V) :
      fderiv ℝ (fun y => -fderiv ℝ (fun z => E (s,z)) y (A y v)) x u =
        (-2 : ℝ) * fderiv ℝ (fun y => ω y (R y) v) x u := by
    have ev := eq.fun_comp (fun (w : V →L[ℝ] ℝ) => w v)
    have hω : HasFDerivAt ω (fderiv ℝ ω x) x := c_diff.hasFDerivAt
    have h := ((hω.clm_apply R_diff.hasFDerivAt).clm_apply (hasFDerivAt_const v x)).differentiableAt
    have scale := h.hasFDerivAt.fun_const_smul (-2 : ℝ)
    have same := ev.fderiv_eq (𝕜 := ℝ)
    change fderiv ℝ (fun y => -fderiv ℝ (fun z => E (s,z)) y (A y v)) x =
      fderiv ℝ (fun y => (-2 : ℝ) • ω y (R y) v) x at same
    rw [scale.fderiv] at same
    simpa only [ContinuousLinearMap.smul_apply, smul_eq_mul] using
      congrArg (fun f : V →L[ℝ] ℝ => f u) same
  have cartan := exterior_contract ω R x c_diff R_diff c_skew c_closed a b
  rw [rotation] at cartan
  rw [productLevi_vertical E I₀ A s x a b smooth A_diff]
  simp only [exteriorOne, ContinuousLinearMap.neg_apply, ContinuousLinearMap.comp_apply, d]
  unfold exteriorOne at cartan
  linarith

end NonlinearHodge.PaperGeometry.SemisimpleEnergy.HitchinPotential
