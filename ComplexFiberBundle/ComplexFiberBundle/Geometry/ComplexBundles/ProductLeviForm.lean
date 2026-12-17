import ComplexFiberBundle.Geometry.Energy.EnergyBaseChange
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Analysis.Normed.Operator.NormedSpace

/-! # The Levi form in flat product coordinates with varying fiber complex structure -/

noncomputable section
open scoped Topology

namespace NonlinearHodge.PaperGeometry.SemisimpleEnergy

variable {S V : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The coefficient of the actual one-form `dᶜE = -dE ∘ J` on a constant
coordinate vector. In a flat product chart J is the product of the fixed
base complex structure and the (possibly nonconstant) fiber structure. -/
def dCE (E : S × V → ℝ) (I : S →ₗ[ℝ] S) (A : V → V →L[ℝ] V)
    (z b : S × V) : ℝ :=
  -fderiv ℝ E z (I b.1,A z.2 b.2)

/-- One half of the exterior differential of `dᶜE`, evaluated on
constant coordinate fields. -/
def productLeviForm (E : S × V → ℝ) (I : S →ₗ[ℝ] S) (A : V → V →L[ℝ] V)
    (z a b : S × V) : ℝ :=
  (fderiv ℝ (fun y => dCE E I A y b) z a -
    fderiv ℝ (fun y => dCE E I A y a) z b) / 2

theorem fderiv_dCE (E : S × V → ℝ) (I : S →ₗ[ℝ] S) (A : V → V →L[ℝ] V)
    (s : S) (x : V) (a b : S × V)
    (hE : ContDiffAt ℝ 2 E (s,x)) (hA : DifferentiableAt ℝ A x) :
    fderiv ℝ (fun y => dCE E I A y b) (s,x) a =
      -(fderiv ℝ (fderiv ℝ E) (s,x) a (I b.1,A x b.2) +
        fderiv ℝ E (s,x) (0,fderiv ℝ A x a.2 b.2)) := by
  have dE := ((hE.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  let snd : (S × V) →L[ℝ] V := ContinuousLinearMap.snd ℝ S V
  have dsnd : HasFDerivAt (Prod.snd : S × V → V) snd (s,x) := snd.hasFDerivAt
  have dA : HasFDerivAt (fun y : S × V => A y.2) ((fderiv ℝ A x).comp snd) (s,x) :=
    HasFDerivAt.comp (f := Prod.snd) (g := A) (s,x) hA.hasFDerivAt dsnd
  have dj := (hasFDerivAt_const (𝕜 := ℝ) (I b.1) (s,x)).prodMk
    (dA.clm_apply (hasFDerivAt_const b.2 (s,x)))
  have h : HasFDerivAt (fun y => dCE E I A y b) _ (s,x) := (dE.clm_apply dj).neg
  have hsnd : snd a = a.2 := rfl
  rw [h.fderiv]
  simp only [ContinuousLinearMap.neg_apply,ContinuousLinearMap.add_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply,ContinuousLinearMap.flip_apply,ContinuousLinearMap.zero_apply,
    map_zero,zero_add,hsnd]
  abel

/-- The difference from the frozen-Hessian formula is exactly the
alternating first derivative of the fiber complex structure. -/
theorem productLeviForm_eq (E : S × V → ℝ) (I : S →ₗ[ℝ] S) (A : V → V →L[ℝ] V)
    (s : S) (x : V) (a b : S × V)
    (hE : ContDiffAt ℝ 2 E (s,x)) (hA : DifferentiableAt ℝ A x) :
    productLeviForm E I A (s,x) a b =
      leviForm E I (A x).toLinearMap (s,x) a b +
        (fderiv ℝ E (s,x) (0,fderiv ℝ A x b.2 a.2) -
          fderiv ℝ E (s,x) (0,fderiv ℝ A x a.2 b.2)) / 2 := by
  unfold productLeviForm
  rw [fderiv_dCE E I A s x a b hE hA, fderiv_dCE E I A s x b a hE hA]
  unfold leviForm productJ
  simp only [ContinuousLinearMap.coe_coe]
  ring

/-- The two derivatives of the fiber complex structure make no
contribution to the mixed component in a flat product chart. -/
theorem productLeviForm_mixed (E : S × V → ℝ) (I : S →ₗ[ℝ] S) (A : V → V →L[ℝ] V)
    (s μ : S) (x v : V) (hE : ContDiffAt ℝ 2 E (s,x)) (hA : DifferentiableAt ℝ A x) :
    productLeviForm E I A (s,x) (μ,0) (0,v) = leviForm E I (A x).toLinearMap (s,x) (μ,0) (0,v) := by
  rw [productLeviForm_eq E I A s x _ _ hE hA]
  simp

/-- The horizontal equation splits into the mixed Levi term of the
energy and its actual vertical value. The latter uses the full exterior
derivative, with the fiber complex structure still varying. -/
theorem productLeviForm_lift (E : S × V → ℝ) (I : S →ₗ[ℝ] S) (A : V → V →L[ℝ] V)
    (s μ : S) (x u v : V) (hE : ContDiffAt ℝ 2 E (s,x)) (hA : DifferentiableAt ℝ A x) :
    productLeviForm E I A (s,x) (μ,-u) (0,v) =
      leviForm E I (A x).toLinearMap (s,x) (μ,0) (0,v) -
        productLeviForm E I A (s,x) (0,u) (0,v) := by
  rw [productLeviForm_eq E I A s x _ _ hE hA, productLeviForm_eq E I A s x (0,u) (0,v) hE hA]
  have e : (μ,-u) = (μ,0) - ((0 : S),u) := by simp
  rw [show leviForm E I (A x).toLinearMap (s,x) (μ,-u) (0,v) = _ from
    e ▸ leviForm_sub_left E I (A x).toLinearMap (s,x) (μ,0) (0,u) (0,v)]
  have pn (w : V) : ((0 : S),-w) = -((0 : S),w) := by simp
  simp only [Prod.snd, map_neg,ContinuousLinearMap.neg_apply,pn]
  ring

/-- The orthogonality equation for the full energy Levi form has a
unique solution. This is the `2(id - J_A J_B) Θ` correction of
Proposition 6.29, including when the fiber complex structure varies. -/
theorem productLeviForm_reconstruction (E : S × V → ℝ) (φ : V → ℂ)
    (I : S →ₗ[ℝ] S) (A : V → V →L[ℝ] V) (B : V →ₗ[ℝ] V) (s μ : S) (x u θ : V)
    (hE : ContDiffAt ℝ 2 E (s,x)) (hJ : DifferentiableAt ℝ A x) (hφ : DifferentiableAt ℝ φ x)
    (square : ∀ v, A x (A x v) = -v)
    (orthogonal : ∀ a b, @inner ℝ V _ (A x a) (A x b) = @inner ℝ V _ a b)
    (fiber : ∀ a b, productLeviForm E I A (s,x) (0,a) (0,b) = @inner ℝ V _ (A x a) b)
    (hamiltonian : ∀ v, fderiv ℝ φ x v = hamiltonianForm (A x).toLinearMap B θ v)
    (energy₁ : energyRate E s μ =ᶠ[nhds x] fun z => 4 * (φ z).re)
    (energy₂ : energyRate E s (I μ) =ᶠ[nhds x] fun z => -4 * (φ z).im) :
    (∀ v, productLeviForm E I A (s,x) (μ,-u) (0,v) = 0) ↔
      u = (2 : ℝ) • (θ - A x (B θ)) := by
  let w := (2 : ℝ) • (θ - A x (B θ))
  have htwist : (2 * Real.sqrt 2) • HitchinTwist.inverse (A x).toLinearMap B θ = w :=
    HitchinTwist.two_sqrt_mul_inverse (A x).toLinearMap B θ
  have pairing (v : V) :
      productLeviForm E I A (s,x) (μ,-u) (0,A x v) =
        @inner ℝ V _ w v - @inner ℝ V _ u v := by
    have mixed : leviForm E I (A x).toLinearMap (s,x) (μ,0) (0,A x v) =
        (fderiv ℝ (energyRate E s μ) x v + fderiv ℝ (energyRate E s (I μ)) x (A x v)) / 2 :=
      mixedLeviForm_eq_energyRates E I (A x).toLinearMap s μ x v hE square
    have rate :
        (fderiv ℝ (energyRate E s μ) x v + fderiv ℝ (energyRate E s (I μ)) x (A x v)) / 2 =
          @inner ℝ V _ ((2 * Real.sqrt 2) • HitchinTwist.inverse (A x).toLinearMap B θ) v :=
      energyRates_eq_inverseTwist_inner E φ I (A x).toLinearMap B s μ x θ v
        hφ orthogonal hamiltonian energy₁ energy₂
    rw [productLeviForm_lift E I A s μ x u (A x v) hE hJ, mixed, rate, htwist, fiber, orthogonal]
  constructor
  · intro horizontal
    apply ext_inner_right ℝ
    intro v
    exact (sub_eq_zero.mp ((pairing v).symm.trans (horizontal (A x v)))).symm
  · intro eq v
    have p := pairing (-(A x v))
    have h : A x (-(A x v)) = v := by rw [map_neg,square,neg_neg]
    rw [h, eq, sub_self] at p
    rw [eq]
    exact p

private theorem dCE_contDiffAt (E : S × V → ℝ) (I : S →ₗ[ℝ] S) (A : V → V →L[ℝ] V)
    (s : S) (x : V) (b : S × V) (hE : ContDiffAt ℝ 3 E (s,x)) (hA : ContDiffAt ℝ 2 A x) :
    ContDiffAt ℝ 2 (fun z => dCE E I A z b) (s,x) := by
  have hs : ContDiffAt ℝ 2 (fun y : S × V => A y.2) (s,x) :=
    ContDiffAt.comp (f := Prod.snd) (g := A) (s,x) hA contDiffAt_snd
  have hv : ContDiffAt ℝ 2 (fun y : S × V => A y.2 b.2) (s,x) :=
    hs.clm_apply contDiffAt_const
  have hgrad : ContDiffAt ℝ 2 (fderiv ℝ E) (s,x) := hE.fderiv_right (m := 2) (by norm_num)
  exact (hgrad.clm_apply (contDiffAt_const.prodMk hv)).neg

/-- The actual Levi form is closed, including the terms coming from the
variation of the fiber complex structure. This is `d(d(dᶜE)) = 0` in
the flat product coordinates. -/
theorem productLeviForm_closed (E : S × V → ℝ) (I : S →ₗ[ℝ] S)
    (A : V → V →L[ℝ] V) (s : S) (x : V) (a b c : S × V)
    (hE : ContDiffAt ℝ 3 E (s,x)) (hA : ContDiffAt ℝ 2 A x) :
    fderiv ℝ (fun y => productLeviForm E I A y b c) (s,x) a +
    fderiv ℝ (fun y => productLeviForm E I A y c a) (s,x) b +
    fderiv ℝ (fun y => productLeviForm E I A y a b) (s,x) c = 0 := by
  let F (v : S × V) := fun z => dCE E I A z v
  have smooth (v : S × V) : ContDiffAt ℝ 2 (F v) (s,x) := dCE_contDiffAt E I A s x v hE hA
  have d (v w : S × V) : HasFDerivAt (fun y => fderiv ℝ (F w) y v)
      ((fderiv ℝ (fderiv ℝ (F w)) (s,x)).flip v) (s,x) := by
    have h := ((smooth w).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
    simpa only [ContinuousLinearMap.comp_zero,zero_add] using
      h.hasFDerivAt.clm_apply (hasFDerivAt_const v (s,x))
  have df (u v w : S × V) :
      fderiv ℝ (fun y => productLeviForm E I A y v w) (s,x) u =
        (fderiv ℝ (fderiv ℝ (F w)) (s,x) u v - fderiv ℝ (fderiv ℝ (F v)) (s,x) u w) / 2 := by
    have h := ((d v w).fun_sub (d w v)).const_mul (2 : ℝ)⁻¹
    have eq : (fun y => productLeviForm E I A y v w) =
        (fun y => (2 : ℝ)⁻¹ * (fderiv ℝ (F w) y v - fderiv ℝ (F v) y w)) := by
      funext y
      unfold productLeviForm
      rw [div_eq_inv_mul]
    rw [eq,h.fderiv]
    simp only [ContinuousLinearMap.smul_apply,ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.flip_apply,smul_eq_mul,div_eq_inv_mul]
  have symm (u v w : S × V) :
      fderiv ℝ (fderiv ℝ (F w)) (s,x) u v = fderiv ℝ (fderiv ℝ (F w)) (s,x) v u :=
    ((smooth w).isSymmSndFDerivAt (by simp)).eq u v
  rw [df a b c,df b c a,df c a b,symm a b c,symm a c b,symm b c a]
  ring

private theorem fderiv_complexStructure_square (A : V → V →L[ℝ] V)
    (x : V) (hA : DifferentiableAt ℝ A x) (square : ∀ᶠ y in 𝓝 x, ∀ v, A y (A y v) = -v)
    (u v : V) :
    fderiv ℝ A x u (A x v) = -(A x (fderiv ℝ A x u v)) := by
  have dA : HasFDerivAt A (fderiv ℝ A x) x := hA.hasFDerivAt
  have dAv : HasFDerivAt (fun y => A y v) ((fderiv ℝ A x).flip v) x := by
    simpa only [ContinuousLinearMap.comp_zero,zero_add] using dA.clm_apply (hasFDerivAt_const v x)
  have dAA := (dA.clm_apply dAv).fderiv
  have germ : (fun y => A y (A y v)) =ᶠ[𝓝 x] (fun _ => -v) := square.mono fun _ h => h v
  have zero := congrArg (fun M : V →L[ℝ] V => M u) (dAA.symm.trans germ.fderiv_eq)
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply,
    fderiv_const_apply,zero_apply] at zero
  rw [add_comm] at zero
  exact eq_neg_of_add_eq_zero_left zero

/-- The energy Levi form is of type `(1,1)` for the product complex
structure. The `integrable` equation is the vanishing of the fiber
Nijenhuis tensor in the real chart. -/
theorem productLeviForm_type11 (E : S × V → ℝ) (I : S →ₗ[ℝ] S)
    (A : V → V →L[ℝ] V) (s : S) (x : V) (a b : S × V)
    (hE : ContDiffAt ℝ 2 E (s,x)) (hA : DifferentiableAt ℝ A x)
    (baseSquare : ∀ u, I (I u) = -u) (square : ∀ᶠ y in 𝓝 x, ∀ v, A y (A y v) = -v)
    (integrable : ∀ u v,
      fderiv ℝ A x (A x u) v - fderiv ℝ A x (A x v) u =
        A x (fderiv ℝ A x u v - fderiv ℝ A x v u)) :
    let J := productJ I (A x).toLinearMap
    productLeviForm E I A (s,x) (J a) (J b) = productLeviForm E I A (s,x) a b := by
  intro J
  have fiberSquare := Filter.Eventually.self_of_nhds square
  have hJJ (v : S × V) : J (J v) = -v := Prod.ext (baseSquare v.1) (fiberSquare v.2)
  have symm (u v : S × V) :
      fderiv ℝ (fderiv ℝ E) (s,x) u v = fderiv ℝ (fderiv ℝ E) (s,x) v u :=
    (hE.isSymmSndFDerivAt (by simp)).eq u v
  have frozen :
      leviForm E I (A x).toLinearMap (s,x) (J a) (J b) =
      leviForm E I (A x).toLinearMap (s,x) a b := by
    change (-(fderiv ℝ (fderiv ℝ E) (s,x) (J a)) (J (J b)) +
        (fderiv ℝ (fderiv ℝ E) (s,x) (J b)) (J (J a))) / 2 =
      (-(fderiv ℝ (fderiv ℝ E) (s,x) a) (J b) + (fderiv ℝ (fderiv ℝ E) (s,x) b) (J a)) / 2
    rw [hJJ a,hJJ b,map_neg,map_neg,neg_neg,symm (J a) b,symm (J b) a]
    ring
  have correction (u v : V) :
      fderiv ℝ A x (A x v) (A x u) - fderiv ℝ A x (A x u) (A x v) =
        fderiv ℝ A x v u - fderiv ℝ A x u v := by
    rw [fderiv_complexStructure_square A x hA square (A x v) u,
      fderiv_complexStructure_square A x hA square (A x u) v]
    calc
      _ = A x (fderiv ℝ A x (A x u) v - fderiv ℝ A x (A x v) u) := by rw [map_sub]; abel
      _ = _ := by rw [integrable, fiberSquare, neg_sub]
  rw [productLeviForm_eq E I A s x _ _ hE hA, productLeviForm_eq E I A s x a b hE hA, frozen]
  congr 1
  have h (v : S × V) : (J v).2 = A x v.2 := rfl
  rw [h a,h b]
  have hc := congrArg (fun w : V => fderiv ℝ E (s,x) (0,w)) (correction a.2 b.2)
  have sub (u v : V) : fderiv ℝ E (s,x) (0,u-v) =
      fderiv ℝ E (s,x) (0,u) - fderiv ℝ E (s,x) (0,v) := by
    rw [← map_sub]
    exact congrArg (fderiv ℝ E (s,x)) (Prod.ext (by simp) rfl)
  simpa only [sub] using congrArg (fun r : ℝ => r / 2) hc

section ComplexChart

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- A complex chart, viewed as a real map, annihilates the Nijenhuis
tensor of the fiber complex structure. The chart differentiates to an
injective map that intertwines the complex structures near the point. -/
theorem nijenhuis_eq_zero_of_chart (A : V → V →L[ℝ] V) (x : V)
    (g : V → W) (I₀ : W →L[ℝ] W)
    (hg : ContDiffAt ℝ 2 g x) (hA : DifferentiableAt ℝ A x)
    (injective : Function.Injective (fderiv ℝ g x))
    (chart : ∀ᶠ y in 𝓝 x, ∀ v, fderiv ℝ g y (A y v) = I₀ (fderiv ℝ g y v)) (u v : V) :
    fderiv ℝ A x (A x u) v - fderiv ℝ A x (A x v) u =
      A x (fderiv ℝ A x u v - fderiv ℝ A x v u) := by
  let K := fderiv ℝ g x
  let D := fderiv ℝ A x
  let H := fderiv ℝ (fderiv ℝ g) x
  have dg : HasFDerivAt (fderiv ℝ g) H x :=
    ((hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  have dA : HasFDerivAt A D x := hA.hasFDerivAt
  have rate (a b : V) : K (D a b) + H a (A x b) = I₀ (H a b) := by
    have left := dg.clm_apply (dA.clm_apply (hasFDerivAt_const b x))
    have right := I₀.hasFDerivAt.comp x (dg.clm_apply (hasFDerivAt_const b x))
    have germ : (fun y => fderiv ℝ g y (A y b)) =ᶠ[𝓝 x] fun y => I₀ (fderiv ℝ g y b) :=
      chart.mono fun _ h => h b
    have eq := left.fderiv.symm.trans (germ.fderiv_eq.trans right.fderiv)
    simpa only [ContinuousLinearMap.add_apply,ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply,ContinuousLinearMap.zero_apply,map_zero,zero_add]
      using congrArg (fun L : V →L[ℝ] W => L a) eq
  have pull (a b : V) : K (D a b) = I₀ (H a b) - H a (A x b) :=
    (eq_sub_iff_add_eq.mpr (rate a b))
  have symm (a b : V) : H a b = H b a := (hg.isSymmSndFDerivAt (by simp)).eq a b
  have comm (a : V) : K (A x a) = I₀ (K a) := Filter.Eventually.self_of_nhds chart a
  apply injective
  change K (D (A x u) v - D (A x v) u) = K (A x (D u v - D v u))
  simp only [comm,map_sub,pull]
  rw [symm (A x u) (A x v),symm u v,symm u (A x v),symm v (A x u)]
  abel

/-- A real presentation of a complex fiber chart suffices to identify the
actual energy form as a `(1,1)` form. -/
theorem productLeviForm_type11_of_chart (E : S × V → ℝ) (I : S →ₗ[ℝ] S)
    (A : V → V →L[ℝ] V) (s : S) (x : V) (a b : S × V)
    (hE : ContDiffAt ℝ 2 E (s,x)) (hA : DifferentiableAt ℝ A x)
    (baseSquare : ∀ u, I (I u) = -u) (square : ∀ᶠ y in 𝓝 x, ∀ v, A y (A y v) = -v)
    (g : V → W) (I₀ : W →L[ℝ] W) (hg : ContDiffAt ℝ 2 g x)
    (injective : Function.Injective (fderiv ℝ g x))
    (chart : ∀ᶠ y in 𝓝 x, ∀ v, fderiv ℝ g y (A y v) = I₀ (fderiv ℝ g y v)) :
    let J := productJ I (A x).toLinearMap
    productLeviForm E I A (s,x) (J a) (J b) = productLeviForm E I A (s,x) a b :=
  productLeviForm_type11 E I A s x a b hE hA baseSquare square
    (nijenhuis_eq_zero_of_chart A x g I₀ hg hA injective chart)

end ComplexChart

section Pullback

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- The full Levi form on mixed and vertical arguments is natural under
holomorphic base change. The additional fiber-derivative terms in the
variable-structure formula pull back by the first-derivative chain rule. -/
theorem productLeviForm_pullback_vertical (g : P → S) (E : S × V → ℝ)
    (I : P →ₗ[ℝ] P) (J : S →ₗ[ℝ] S) (A : V → V →L[ℝ] V)
    (p : P) (x a : V) (w : P × V)
    (hg : ContDiffAt ℝ 2 g p) (hE : ContDiffAt ℝ 2 E (g p,x)) (hA : DifferentiableAt ℝ A x)
    (hol : ∀ u, fderiv ℝ g p (I u) = J (fderiv ℝ g p u)) :
    productLeviForm (pullEnergy g E) I A (p,x) w (0,a) =
      productLeviForm E J A (g p,x) (fderiv ℝ g p w.1,w.2) (0,a) := by
  have hp : ContDiffAt ℝ 2 (pullEnergy g E) (p,x) :=
    hE.comp (p,x) ((hg.comp (p,x) contDiffAt_fst).prodMk contDiffAt_snd)
  have d (v : V) : fderiv ℝ (pullEnergy g E) (p,x) (0,v) = fderiv ℝ E (g p,x) (0,v) :=
    fderiv_pullEnergy_vertical g E p x v (hg.differentiableAt (by norm_num))
      (hE.differentiableAt (by norm_num))
  rw [productLeviForm_eq _ _ _ _ _ _ _ hp hA, productLeviForm_eq _ _ _ _ _ _ _ hE hA,
    leviForm_pullback_vertical g E I J (A x).toLinearMap p x a w hg hE hol]
  simp only [d]

end Pullback

/-- The energy `dᶜ` one-form as a continuous linear covector. -/
def dCEOneForm (E : S × V → ℝ) (I : S →L[ℝ] S)
    (A : V → V →L[ℝ] V) (z : S × V) : (S × V) →L[ℝ] ℝ :=
  -((fderiv ℝ E z).comp (I.prodMap (A z.2)))

/-- The alternating continuous bilinear form obtained by exterior
differentiation of the energy one-form and division by two. -/
def energyLeviTwoForm (E : S × V → ℝ) (I : S →L[ℝ] S)
    (A : V → V →L[ℝ] V) (z : S × V) : (S × V) →L[ℝ] (S × V) →L[ℝ] ℝ :=
  let D := fderiv ℝ (dCEOneForm E I A) z
  (2 : ℝ)⁻¹ • (D - D.flip)

@[simp] theorem energyLeviTwoForm_self (E : S × V → ℝ) (I : S →L[ℝ] S)
    (A : V → V →L[ℝ] V) (z a : S × V) :
    energyLeviTwoForm E I A z a a = 0 := by
  simp [energyLeviTwoForm]

/-- The energy covector is differentiable under the hypotheses of the
Levi form calculation. -/
theorem dCEOneForm_differentiableAt (E : S × V → ℝ) (I : S →L[ℝ] S)
    (A : V → V →L[ℝ] V) (s : S) (x : V)
    (hE : ContDiffAt ℝ 2 E (s,x)) (hA : DifferentiableAt ℝ A x) :
    DifferentiableAt ℝ (dCEOneForm E I A) (s,x) := by
  have dA : DifferentiableAt ℝ (fun z : S × V => A z.2) (s,x) :=
    DifferentiableAt.comp (f := Prod.snd) (g := A) (s,x) hA differentiableAt_snd
  let prodMap := ContinuousLinearMap.prodMapL ℝ S S V V
  have prodMap_diff : DifferentiableAt ℝ
      (fun z : (S →L[ℝ] S) × (V →L[ℝ] V) => prodMap z) (I,A x) :=
    ContinuousLinearMap.differentiableAt (𝕜 := ℝ) (E := (S →L[ℝ] S) × (V →L[ℝ] V))
      (F := (S × V) →L[ℝ] S × V) (x := (I,A x)) prodMap
  have hJ : DifferentiableAt ℝ (fun z : S × V => I.prodMap (A z.2)) (s,x) :=
    DifferentiableAt.comp (f := fun z : S × V => (I,A z.2))
      (g := fun z : (S →L[ℝ] S) × (V →L[ℝ] V) => prodMap z) (s,x)
      prodMap_diff ((differentiableAt_const I).prodMk dA)
  have dE := (hE.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  exact (dE.clm_comp hJ).neg

/-- Evaluation of the bundled exterior differential agrees with the
formula on constant coordinate fields. -/
theorem energyLeviTwoForm_apply (E : S × V → ℝ) (I : S →L[ℝ] S)
    (A : V → V →L[ℝ] V) (s : S) (x : V) (a b : S × V)
    (hE : ContDiffAt ℝ 2 E (s,x)) (hA : DifferentiableAt ℝ A x) :
    energyLeviTwoForm E I A (s,x) a b = productLeviForm E I.toLinearMap A (s,x) a b := by
  have h := dCEOneForm_differentiableAt E I A s x hE hA
  have eq (u v : S × V) :
      fderiv ℝ (fun y => dCE E I.toLinearMap A y v) (s,x) u =
        fderiv ℝ (dCEOneForm E I A) (s,x) u v := by
    have dh : HasFDerivAt (dCEOneForm E I A) (fderiv ℝ (dCEOneForm E I A) (s,x)) (s,x) :=
      DifferentiableAt.hasFDerivAt (𝕜 := ℝ) (f := dCEOneForm E I A) (x := (s,x)) h
    have dv : HasFDerivAt (fun _ : S × V => v) (0 : (S × V) →L[ℝ] (S × V)) (s,x) :=
      hasFDerivAt_const v (s,x)
    have hv : HasFDerivAt (fun y => dCE E I.toLinearMap A y v)
        ((fderiv ℝ (dCEOneForm E I A) (s,x)).flip v) (s,x) := by
      simpa only [ContinuousLinearMap.comp_zero,zero_add] using! dh.clm_apply dv
    exact congrArg (fun L : (S × V) →L[ℝ] ℝ => L u) hv.fderiv
  unfold energyLeviTwoForm productLeviForm
  rw [eq a b,eq b a]
  simp only [ContinuousLinearMap.smul_apply,ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.flip_apply,smul_eq_mul,div_eq_inv_mul]

theorem energyLeviTwoForm_skew (E : S × V → ℝ) (I : S →L[ℝ] S)
    (A : V → V →L[ℝ] V) (p a b : S × V) :
    energyLeviTwoForm E I A p a b = -energyLeviTwoForm E I A p b a := by
  simp only [energyLeviTwoForm,ContinuousLinearMap.smul_apply,ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.flip_apply,smul_eq_mul]
  ring

end NonlinearHodge.PaperGeometry.SemisimpleEnergy
