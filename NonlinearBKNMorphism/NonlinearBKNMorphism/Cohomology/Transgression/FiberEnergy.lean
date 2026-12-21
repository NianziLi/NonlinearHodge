import NonlinearBKNMorphism.Geometry.Correspondence.Integral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

noncomputable section

open MeasureTheory Filter Topology

namespace NonlinearBKNMorphism.Transgression

/-! ## Normal variation in Darboux coordinates

In a fixed real symplectic frame the form is the imaginary part of the
Hermitian inner product, conjugate-linear on the left. A normal variation
is taken in a parametrization whose initial velocity is symplectically
orthogonal to all the fiber tangent directions. This avoids boundary terms
from varying the parametrization.
-/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def symp (v w : E) : ℝ := (inner ℂ v w).im

theorem symp_skew (v w : E) : symp v w = -symp w v :=
  inner_im_symm (𝕜 := ℂ) _ _

theorem symp_deriv {a b : ℝ → E} {v w : E} (ha : HasDerivAt a v 0)
    (hb : HasDerivAt b w 0) :
    HasDerivAt (fun t => symp (a t) (b t)) (symp (a 0) w + symp v (b 0)) 0 := by
  simpa [symp, Function.comp_def] using
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 (ha.inner ℂ hb)

/-- The initial jet of a normally parametrized variation. In a fixed
Darboux chart, moving i is the image of the i-th coordinate vector along
the time path. Along the i-th *spatial* line, velocity i is the velocity
field, while tangent i j is the image of the j-th coordinate vector.
The two appearances of dVelocity express equality of the mixed derivatives.
-/
structure NormalJet (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (k : ℕ) where
  moving : Fin (2*k) → ℝ → E
  velocity : Fin (2*k) → ℝ → E
  tangent : Fin (2*k) → Fin (2*k) → ℝ → E
  dVelocity : Fin (2*k) → E
  second : Fin (2*k) → Fin (2*k) → E
  initial : ∀ i j, tangent i j 0 = moving j 0
  same : ∀ i j, velocity i 0 = velocity j 0
  time : ∀ i, HasDerivAt (moving i) (dVelocity i) 0
  space : ∀ i, HasDerivAt (velocity i) (dVelocity i) 0
  spatial : ∀ i j, HasDerivAt (tangent i j) (second i j) 0
  symmetric : ∀ i j, second i j = second j i
  normal : ∀ i j, ∀ᶠ r in 𝓝 (0 : ℝ), symp (velocity i r) (tangent i j r) = 0

variable {k : ℕ}

theorem NormalJet.stationary_pair (P : NormalJet E k) (i j : Fin (2*k)) :
    HasDerivAt (fun t => symp (P.moving i t) (P.moving j t)) 0 0 := by
  have aux (p q : Fin (2*k)) :
      symp (P.velocity p 0) (P.second p q) + symp (P.dVelocity p) (P.moving q 0) = 0 := by
    rw [← P.initial p q]
    exact (symp_deriv (P.space p) (P.spatial p q)).unique
      ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq (P.normal p q))
  have h := aux j i
  rw [P.same j i, P.symmetric j i] at h
  have hv : symp (P.moving i 0) (P.dVelocity j) + symp (P.dVelocity i) (P.moving j 0) = 0 := by
    rw [symp_skew]
    linear_combination aux i j - h
  have result := symp_deriv (P.time i) (P.time j)
  rw [hv] at result
  exact result

private theorem stationary_product {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (h : ∀ i, HasDerivAt (f i) 0 0) :
    HasDerivAt (fun t => ∏ i ∈ s, f i t) 0 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasDerivAt_const (0 : ℝ) (1 : ℝ)
  | @insert i s hi ih =>
    simpa [Finset.prod_insert hi] using (h i).fun_mul ih

/-- Alternating expansion of the top symplectic power. A constant factor
independent of time is immaterial in the volume ratio. -/
def NormalJet.volume (P : NormalJet E k) (t : ℝ) : ℝ :=
  ∑ π : Equiv.Perm (Fin (2*k)), ((Equiv.Perm.sign π : ℤ) : ℝ) *
    ∏ i : Fin k, symp (P.moving (π ⟨2*i.val, by omega⟩) t)
                       (P.moving (π ⟨2*i.val+1, by omega⟩) t)

theorem NormalJet.stationary_volume (P : NormalJet E k) : HasDerivAt P.volume 0 0 := by
  let g (π : Equiv.Perm (Fin (2*k))) (i : Fin k) (t : ℝ) :=
    symp (P.moving (π ⟨2*i.val, by omega⟩) t) (P.moving (π ⟨2*i.val+1, by omega⟩) t)
  let f (π : Equiv.Perm (Fin (2*k))) (t : ℝ) :=
    ((Equiv.Perm.sign π : ℤ) : ℝ) * ∏ i : Fin k, g π i t
  have h (π) : HasDerivAt (f π) 0 0 := by
    have e := stationary_product Finset.univ (g π) (fun i => P.stationary_pair _ _)
    simpa only [f, mul_zero] using e.const_mul ((Equiv.Perm.sign π : ℤ) : ℝ)
  simpa only [Finset.sum_const_zero] using!
    (HasDerivAt.fun_sum (u := Finset.univ) (A := f) (A' := fun _ => 0) (fun π _ => h π))

/-- Density relative to the original fiber volume. -/
def NormalJet.density (P : NormalJet E k) (t : ℝ) : ℝ := P.volume t / P.volume 0

theorem NormalJet.stationary_density (P : NormalJet E k) : HasDerivAt P.density 0 0 := by
  simpa only [zero_div] using! P.stationary_volume.div_const (P.volume 0)


/-! ## Differentiating the comoment integral -/

variable {X : Type*} [MeasurableSpace X] {ν : Measure X}

/-- Uniform local domination, for differentiation of densities on a
fixed fiber with reference volume ν. -/
structure Controlled (ν : Measure X) (f : ℝ → X → ℝ) : Prop where
  measurable : ∀ᶠ t in 𝓝 (0 : ℝ), AEStronglyMeasurable (f t) ν
  integrable : Integrable (f 0) ν
  bound : ∃ s ∈ 𝓝 (0 : ℝ), ∃ b : X → ℝ, Integrable b ν ∧
    ∀ᵐ x ∂ν, LipschitzOnWith (Real.nnabs (b x)) (fun t => f t x) s

theorem Controlled.derivative {f : ℝ → X → ℝ} (hf : Controlled ν f)
    {d : X → ℝ} (hd : AEStronglyMeasurable d ν)
    (h : ∀ x, HasDerivAt (fun t => f t x) (d x) 0) :
    HasDerivAt (fun t => ∫ x, f t x ∂ν) (∫ x, d x ∂ν) 0 := by
  obtain ⟨s, hs, b, hb, hl⟩ := hf.bound
  exact (hasDerivAt_integral_of_dominated_loc_of_lip hs hf.measurable hf.integrable
    hd hl hb (Eventually.of_forall h)).2

/-- The local data of a variation in normal gauge. The input m is the
horizontal derivative of the transported Hamiltonian and K is the normal
part of its vertical Hamiltonian vector field. The ground Hilbert space
is the ambient space of the moving symplectic frame, not a quotient.
The existence of such coordinates, transport, and normal gauge is separate.
-/
structure NormalVariation (k : ℕ) (A K : X → E) (m : X → ℝ) where
  jet : X → NormalJet E k
  regular : ∀ x, (jet x).volume 0 ≠ 0
  path : X → ℝ → E
  speed : ∀ x, HasDerivAt (path x) (A x) 0
  agree : ∀ x i, (jet x).velocity i 0 = A x
  tangent : X → E
  orthogonal : ∀ x, symp (A x) (tangent x) = 0
  potential : X → ℝ × E → ℝ
  differential : X → (ℝ × E) →L[ℝ] ℝ
  differentiable : ∀ x, HasFDerivAt (potential x) (differential x) (0, path x 0)
  horizontal : ∀ x, differential x (1,0) = m x
  hamiltonian : ∀ x v, differential x (0,v) = -symp (K x + tangent x) v

variable {A K : X → E} {m : X → ℝ}

def NormalVariation.integrand (P : NormalVariation k A K m) (t : ℝ) (x : X) : ℝ :=
  P.potential x (t, P.path x t) * (P.jet x).density t

omit [MeasurableSpace X] in
theorem NormalVariation.pointwise (P : NormalVariation k A K m) (x : X) :
    HasDerivAt (fun t => P.integrand t x) (symp (A x) (K x) + m x) 0 := by
  have h := (P.differentiable x).comp_hasDerivAt 0
      ((hasDerivAt_id' (0 : ℝ)).prodMk (P.speed x))
  have d : P.differential x (1, A x) = symp (A x) (K x) + m x := by
    rw [show ((1, A x) : ℝ × E) = (1,0) + (0,A x) by simp,
      map_add, P.horizontal, P.hamiltonian, symp_skew, neg_neg]
    have he : symp (A x) (K x + P.tangent x) = symp (A x) (K x) + symp (A x) (P.tangent x) := by
      simp [symp, inner_add_right]
    rw [he, P.orthogonal, add_zero, add_comm]
  rw [d] at h
  have e : (P.jet x).density 0 = 1 := div_self (P.regular x)
  simpa only [integrand, Function.comp_def, e, mul_one, mul_zero, add_zero] using!
    h.fun_mul (P.jet x).stationary_density

def NormalVariation.beta (P : NormalVariation k A K m) (ν : Measure X) (t : ℝ) : ℝ :=
  ∫ x, P.integrand t x ∂ν

theorem NormalVariation.first_variation (P : NormalVariation k A K m)
    (hP : Controlled ν P.integrand) (hω : Integrable (fun x => symp (A x) (K x)) ν)
    (hm : Integrable m ν) :
    HasDerivAt (P.beta ν) ((∫ x, symp (A x) (K x) ∂ν) + ∫ x, m x ∂ν) 0 := by
  rw [← integral_add hω hm]
  exact hP.derivative (hω.add hm).aestronglyMeasurable P.pointwise

/-- Poisson brackets on the fiber have zero integral, given a volume
preserving flow whose derivative on the Hamiltonian is that bracket. -/
theorem integral_of_flow_derivative (φ : ℝ → X ≃ᵐ X) (g d : X → ℝ)
    (hp : ∀ᶠ t in 𝓝 (0 : ℝ), MeasurePreserving (φ t) ν ν)
    (hc : Controlled ν (fun t x => g (φ t x)))
    (hd : AEStronglyMeasurable d ν)
    (hv : ∀ x, HasDerivAt (fun t => g (φ t x)) (d x) 0) :
    (∫ x, d x ∂ν) = 0 := by
  refine (hc.derivative hd hv).unique ((hasDerivAt_const (0 : ℝ) (∫ x, g x ∂ν)).congr_of_eventuallyEq ?_)
  exact hp.mono fun t ht => ht.integral_comp' g


/-! ## Two real directions of a unitary frame -/

def realA (c : Components E) : E := c.p + c.q
def imagA (c : Components E) : E := Complex.I • (c.p - c.q)
def realK (c : Components E) : E := c.b - c.t
def imagK (c : Components E) : E := -(Complex.I • (c.t + c.b))

theorem symp_I (v w : E) : symp v (Complex.I • w) = (inner ℂ v w).re := by
  rw [symp, inner_smul_right, Complex.I_mul_im]

theorem normal_wirtinger (c : Components E) :
    symp (realA c) (imagA c) = ‖c.p‖^2 - ‖c.q‖^2 := by
  rw [realA, imagA, symp_I]
  simp only [inner_add_left, inner_sub_right, Complex.add_re, Complex.sub_re]
  have ep : (inner ℂ c.p c.p).re = ‖c.p‖^2 := inner_self_eq_norm_sq (𝕜 := ℂ) _
  have eq : (inner ℂ c.q c.q).re = ‖c.q‖^2 := inner_self_eq_norm_sq (𝕜 := ℂ) _
  have es : (inner ℂ c.p c.q).re = (inner ℂ c.q c.p).re := inner_re_symm (𝕜 := ℂ) _ _
  rw [ep, eq, es]
  ring

theorem normal_cross (c : Components E) :
    c.conjugateEnergy - c.energy =
      -2 * (symp (realA c) (imagK c) - symp (imagA c) (realK c)) := by
  rw [c.polarization, Components.pairing, symp_skew (imagA c), realA, imagA, realK, imagK,
      symp_I]
  have he : ∀ u v : E, symp u (-(Complex.I • v)) = -(inner ℂ u v).re := by
    intro u v
    simp only [symp, inner_neg_right, inner_smul_right, Complex.neg_im, Complex.I_mul_im]
  rw [he]
  simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
    Complex.add_re, Complex.sub_re]
  have h (u v : E) : (inner ℂ u v).re = (inner ℂ v u).re := inner_re_symm (𝕜 := ℂ) _ _
  rw [h c.b c.p, h c.b c.q, h c.t c.p, h c.t c.q]
  ring

theorem higgs_pair (v w : E) :
    ‖-v + Complex.I • w‖^2 - ‖v + Complex.I • w‖^2 = 4 * symp v w := by
  simp only [@norm_add_sq ℂ, norm_neg, inner_neg_left, inner_smul_right, RCLike.re_to_complex,
    Complex.neg_im, Complex.I_mul_re, symp]
  ring

theorem normal_higgs_pair (F : Submodule ℂ E) [F.HasOrthogonalProjection] (v w : E) :
    ‖Fᗮ.starProjection (-v + Complex.I • w)‖^2 -
      ‖Fᗮ.starProjection (v + Complex.I • w)‖^2 =
      4 * symp v w - 4 * symp (F.starProjection v) (F.starProjection w) := by
  have ht : ‖F.starProjection (-v + Complex.I • w)‖^2 -
      ‖F.starProjection (v + Complex.I • w)‖^2 =
      4 * symp (F.starProjection v) (F.starProjection w) := by
    rw [map_add, map_neg, map_smul, map_add, map_smul, higgs_pair]
  linarith only [ht, higgs_pair v w,
    F.norm_sq_eq_add_norm_sq_starProjection (-v + Complex.I • w),
    F.norm_sq_eq_add_norm_sq_starProjection (v + Complex.I • w)]

/-- The beta derivative is computed using two independent variations,
in the two real directions V and JV of the frame. The bracket term from
the base vector fields need not vanish. -/
theorem transgression_dc_direction (c : X → Components E) {m₁ m₂ z : X → ℝ}
    (P : NormalVariation k (fun x => realA (c x)) (fun x => imagK (c x)) m₁)
    (Q : NormalVariation k (fun x => imagA (c x)) (fun x => realK (c x)) m₂)
    (hp : Controlled ν P.integrand) (hq : Controlled ν Q.integrand)
    (hu : Integrable (fun x => symp (realA (c x)) (imagK (c x))) ν)
    (hv : Integrable (fun x => symp (imagA (c x)) (realK (c x))) ν)
    (hm₁ : Integrable m₁ ν) (hm₂ : Integrable m₂ ν) (hz : Integrable z ν)
    (hc : Integrable (fun x => (c x).conjugateEnergy) ν)
    (hd : Integrable (fun x => (c x).energy) ν) :
    (∫ x, (c x).conjugateEnergy ∂ν) - (∫ x, (c x).energy ∂ν) =
      -2 * (deriv (P.beta ν) 0 - deriv (Q.beta ν) 0 - (∫ x, z x ∂ν)) +
       2 * ∫ x, m₁ x - m₂ x - z x ∂ν := by
  have e : Integrable (fun x => m₁ x - m₂ x) ν := hm₁.sub hm₂
  rw [← integral_sub hc hd, (P.first_variation hp hu hm₁).deriv,
    (Q.first_variation hq hv hm₂).deriv, integral_sub e hz, integral_sub hm₁ hm₂]
  simp_rw [normal_cross]
  rw [integral_const_mul, integral_sub hu hv]
  ring


/-- Frame coefficient of the transgressed form in orthogonal lifts.
The conversion from the exterior-power pushforward to this density is
a separate geometric step. -/
def transgressedCoefficient (ν : Measure X) (c : X → Components E)
    (H : X → ℝ) (ζ : ℝ) : ℝ :=
  (∫ x, symp (realA (c x)) (imagA (c x)) + H x ∂ν) - (∫ _ : X, ζ ∂ν)

/-- One diagonal coefficient of the D′–D″ formula. The vertical
Hamiltonian flow is used to cancel the tangential Poisson bracket.
Here R denotes the comoment of the real curvature, and B denotes the
comoment of the realified Higgs bracket. -/
theorem transgression_prime_direction (c : X → Components E)
    (F : X → Submodule ℂ E) [∀ x, (F x).HasOrthogonalProjection]
    (v w : X → E) (H R B : X → ℝ) (ζ : ℝ)
    (ht : ∀ x, (c x).t = (F x)ᗮ.starProjection (v x + Complex.I • w x))
    (hb : ∀ x, (c x).b = (F x)ᗮ.starProjection (-v x + Complex.I • w x))
    (coupling : ∀ x, H x = -R x + ζ)
    (equivariance : ∀ x, B x = 4 * symp (v x) (w x))
    (φ : ℝ → X ≃ᵐ X) (g : X → ℝ)
    (pres : ∀ᶠ t in 𝓝 (0 : ℝ), MeasurePreserving (φ t) ν ν)
    (ctrl : Controlled ν (fun t x => g (φ t x)))
    (flow : ∀ x, HasDerivAt (fun t => g (φ t x))
      (-symp ((F x).starProjection (v x)) ((F x).starProjection (w x))) 0)
    (hT : Integrable (fun x => -symp ((F x).starProjection (v x)) ((F x).starProjection (w x))) ν)
    (hP : Integrable (fun x => (c x).prime) ν)
    (hQ : Integrable (fun x => (c x).doublePrime) ν)
    (hH : Integrable (fun x => symp (realA (c x)) (imagA (c x)) + H x) ν)
    (hζ : Integrable (fun _ : X => ζ) ν)
    (hRB : Integrable (fun x => R x + B x) ν) :
    (∫ x, (c x).prime ∂ν) - (∫ x, (c x).doublePrime ∂ν) =
      transgressedCoefficient ν c H ζ + ∫ x, R x + B x ∂ν := by
  let t (x : X) := -symp ((F x).starProjection (v x)) ((F x).starProjection (w x))
  have hzero : (∫ x, t x ∂ν) = 0 :=
    integral_of_flow_derivative φ g t pres ctrl hT.aestronglyMeasurable flow
  have identity (x : X) : (c x).prime - (c x).doublePrime =
      (symp (realA (c x)) (imagA (c x)) + H x - ζ) + (R x + B x) + 4 * t x := by
    rw [Components.prime, Components.doublePrime, ht, hb, normal_wirtinger, coupling, equivariance]
    unfold t
    linear_combination normal_higgs_pair (F x) (v x) (w x)
  have e₁ : Integrable (fun x => symp (realA (c x)) (imagA (c x)) + H x - ζ) ν := hH.sub hζ
  have e₂ : Integrable (fun x => (symp (realA (c x)) (imagA (c x)) + H x - ζ) +
      (R x + B x)) ν := e₁.add hRB
  have e₃ : Integrable (fun x => 4 * t x) ν := hT.const_mul _
  rw [← integral_sub hP hQ]
  simp_rw [identity]
  rw [integral_add e₂ e₃, integral_add e₁ hRB, integral_sub hH hζ,
    integral_const_mul, hzero, mul_zero, add_zero]
  rfl

end NonlinearBKNMorphism.Transgression
