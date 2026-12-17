import ComplexFiberBundle.Geometry.Energy.BeltramiKillingWedgePairing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Joint moduli spaces of stable Higgs bundles, Lemma 6.28, line 2815,
citing CTW25, Lemma 5.19. This is the pointwise density calculation
for the pairing appearing in the energy variation formula.

The tangent of the Riemann surface is a complex line. Its underlying
real vectors are used to evaluate the forms. The argument works for
arbitrary families of complex fibers W, hence in particular for the
fibers of any complex vector bundle. We use the project's Beltrami
differentials and its alternation of a contracted covariant tensor.
-/

noncomputable section

open Complex (I)
open scoped Manifold ContDiff
open NzLean.VariationNonabelianHodgeStructure.BeltramiKillingWedgePairing

namespace ComplexFiberBundle.Geometry.Energy.HiggsPairingDensity

/-- A real-linear one-form on the underlying real space of a complex
vector space. The real scalar action is written using the inclusion
of the reals in the complex numbers. -/
structure RealOneForm (T : Type*) (V : Type*) [AddCommGroup T] [Module ℂ T]
    [AddCommGroup V] [Module ℂ V] where
  val : T → V
  add : ∀ u v : T, val (u + v) = val u + val v
  real_smul : ∀ (r : ℝ) (u : T), val ((r : ℂ) • u) = (r : ℂ) • val u

/-- A positive definite symmetric real bilinear metric invariant under
multiplication by I. Symmetry supplies linearity in the second slot. -/
structure CompatibleMetric (T : Type*) [AddCommGroup T] [Module ℂ T] where
  val : T → T → ℝ
  add_left : ∀ u v w : T, val (u + v) w = val u w + val v w
  real_left : ∀ (r : ℝ) (u v : T), val ((r : ℂ) • u) v = r * val u v
  symm : ∀ u v : T, val u v = val v u
  positive : ∀ u : T, u ≠ 0 → 0 < val u u
  compatible : ∀ u v : T, val (I • u) (I • v) = val u v

section Plane

variable {T : Type*} [AddCommGroup T] [Module ℂ T]
variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- Conjugation fixes real tangent vectors, so the star of B on these
vectors is obtained by applying the conjugate-linear map to its value. -/
def starForm (σ : V →ₛₗ[starRingEnd ℂ] V) (B : RealOneForm T V) :
    RealOneForm T V where
  val u := σ (B.val u)
  add u v := by simp only [B.add, map_add]
  real_smul r u := by
    change σ (B.val ((r : ℂ) • u)) = (r : ℂ) • σ (B.val u)
    rw [B.real_smul, map_smulₛₗ, Complex.conj_ofReal]

/-- On the complexification, evaluated at u + i v, this gives exactly
B*(u + i v) = σ(B(u - i v)). -/
theorem starForm_complexification (σ : V →ₛₗ[starRingEnd ℂ] V)
    (B : RealOneForm T V) (u v : T) :
    (starForm σ B).val u + I • (starForm σ B).val v =
      σ (B.val u - I • B.val v) := by
  change σ (B.val u) + I • σ (B.val v) = σ (B.val u - I • B.val v)
  rw [map_sub, map_smulₛₗ, Complex.conj_I, neg_smul, sub_neg_eq_add]

theorem starForm_twice_apply (σ : V →ₛₗ[starRingEnd ℂ] V)
    (hσ : Function.Involutive σ) (B : RealOneForm T V) (u : T) :
    (starForm σ (starForm σ B)).val u = B.val u :=
  hσ (B.val u)

/-- The alternating product uses both terms with coefficients 1 and -1. -/
def wedge (κ : LinearMap.BilinForm ℂ V) (A : T →ₗ[ℂ] V)
    (D : RealOneForm T V) (u v : T) : ℂ :=
  κ (A u) (D.val v) - κ (A v) (D.val u)

/-- The two summands of the contraction in a real orthonormal frame.
Here D represents the already starred second form. -/
def frameSum (κ : LinearMap.BilinForm ℂ V) (A : T →ₗ[ℂ] V)
    (D : RealOneForm T V) (e f : T) : ℂ :=
  κ (A e) (D.val e) + κ (A f) (D.val f)

private theorem planeCoordinates (l : T ≃ₗ[ℂ] ℂ) {e : T} (he : e ≠ 0)
    (u : T) : ∃ a b : ℝ, u = (a : ℂ) • e + (b : ℂ) • (I • e) := by
  have hle : l e ≠ 0 := by
    intro h
    exact he (l.injective (h.trans (map_zero l).symm))
  refine ⟨(l u / l e).re, (l u / l e).im, ?_⟩
  apply l.injective
  simp only [map_add, map_smul, smul_eq_mul]
  rw [← mul_assoc, ← add_mul, Complex.re_add_im, div_mul_cancel₀ _ hle]

namespace CompatibleMetric

variable (g : CompatibleMetric T)

theorem add_right (u v w : T) :
    g.val u (v + w) = g.val u v + g.val u w := by
  rw [g.symm u (v + w), g.add_left, g.symm v u, g.symm w u]

theorem real_right (r : ℝ) (u v : T) :
    g.val u ((r : ℂ) • v) = r * g.val u v := by
  rw [g.symm u ((r : ℂ) • v), g.real_left, g.symm v u]

theorem orthogonal (e : T) : g.val (I • e) e = 0 := by
  have h := g.compatible e (I • e)
  have hI : I • (I • e) = ((-1 : ℝ) : ℂ) • e := by
    rw [← mul_smul, Complex.I_mul_I, Complex.ofReal_neg, Complex.ofReal_one]
  rw [hI, g.real_right, g.symm e (I • e)] at h
  linarith only [h]

/-- The oriented Riemannian area form g(Ju,v). -/
def volume (u v : T) : ℝ := g.val (I • u) v

theorem volume_diagonal (u : T) : g.volume u u = 0 :=
  g.orthogonal u

theorem volume_unit {e : T} (he : g.val e e = 1) :
    g.volume e (I • e) = 1 :=
  (g.compatible e e).trans he

theorem ne_zero_of_unit {e : T} (he : g.val e e = 1) : e ≠ 0 := by
  intro h
  have hz := g.real_left 0 e e
  rw [Complex.ofReal_zero, zero_smul, zero_mul] at hz
  rw [h] at he hz
  exact zero_ne_one (hz.symm.trans he)

theorem exists_unit (l : T ≃ₗ[ℂ] ℂ) : ∃ e : T, g.val e e = 1 := by
  let w := l.symm 1
  have hw : w ≠ 0 := by
    intro h
    have h1 : l w = (1 : ℂ) := l.apply_symm_apply 1
    rw [h, map_zero] at h1
    exact zero_ne_one h1
  have hp := g.positive w hw
  let r := Real.sqrt (g.val w w)
  have hr : r ≠ 0 := (Real.sqrt_pos.2 hp).ne'
  have hs : r * r = g.val w w := Real.mul_self_sqrt hp.le
  refine ⟨((r⁻¹ : ℝ) : ℂ) • w, ?_⟩
  rw [g.real_left, g.real_right, ← hs, ← mul_assoc (r⁻¹) r r,
    inv_mul_cancel₀ hr, one_mul, inv_mul_cancel₀ hr]

def unitVector (l : T ≃ₗ[ℂ] ℂ) : T := Classical.choose (g.exists_unit l)

theorem unitVector_spec (l : T ≃ₗ[ℂ] ℂ) :
    g.val (g.unitVector l) (g.unitVector l) = 1 :=
  Classical.choose_spec (g.exists_unit l)

private theorem rotateCombination (a b : ℝ) (e : T) :
    I • ((a : ℂ) • e + (b : ℂ) • (I • e)) =
      (a : ℂ) • (I • e) + ((-b : ℝ) : ℂ) • e := by
  rw [smul_add, smul_comm I (a : ℂ) e, smul_comm I (b : ℂ) (I • e),
    ← mul_smul I I, Complex.I_mul_I, neg_one_smul, smul_neg,
    Complex.ofReal_neg, neg_smul]

/-- In the positively oriented orthonormal frame e, Je the volume form
is the real determinant. -/
theorem volume_coordinates {e : T} (he : g.val e e = 1) (a b c d : ℝ) :
    g.volume ((a : ℂ) • e + (b : ℂ) • (I • e))
      ((c : ℂ) • e + (d : ℂ) • (I • e)) = a * d - b * c := by
  have h0 : g.val e (I • e) = 0 := (g.symm e (I • e)).trans (g.orthogonal e)
  unfold volume
  rw [rotateCombination]
  simp only [g.add_left, g.add_right, g.real_left, g.real_right,
    g.compatible, g.orthogonal, h0, he, mul_zero, mul_one, add_zero, zero_add]
  ring

end CompatibleMetric

/-- Complex linearity of A gives A(Je) = i A(e). This is the frame
calculation in the proof of the density identity. -/
private theorem frameEvaluation (κ : LinearMap.BilinForm ℂ V)
    (A : T →ₗ[ℂ] V) (D : RealOneForm T V) (e : T) :
    frameSum κ A D e (I • e) = I * wedge κ A D e (I • e) := by
  unfold frameSum wedge
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
  rw [mul_sub, ← mul_assoc I I, Complex.I_mul_I, neg_one_mul,
    sub_neg_eq_add, add_comm]

private theorem wedge_coordinates (κ : LinearMap.BilinForm ℂ V)
    (A : T →ₗ[ℂ] V) (D : RealOneForm T V) (e f : T) (a b c d : ℝ) :
    wedge κ A D ((a : ℂ) • e + (b : ℂ) • f)
      ((c : ℂ) • e + (d : ℂ) • f) =
      ((a * d - b * c : ℝ) : ℂ) * wedge κ A D e f := by
  unfold wedge
  simp only [D.add, D.real_smul, map_add, map_smul, LinearMap.add_apply,
    LinearMap.smul_apply, smul_eq_mul, Complex.ofReal_sub, Complex.ofReal_mul]
  ring

/-- The metric contraction computed in the frame e, Je obtained by
normalizing a nonzero vector of the complex line. -/
def metricContraction (g : CompatibleMetric T) (l : T ≃ₗ[ℂ] ℂ)
    (κ : LinearMap.BilinForm ℂ V) (σ : V →ₛₗ[starRingEnd ℂ] V)
    (A : T →ₗ[ℂ] V) (B : RealOneForm T V) : ℂ :=
  frameSum κ A (starForm σ B) (g.unitVector l) (I • g.unitVector l)

theorem contraction_density (g : CompatibleMetric T) (l : T ≃ₗ[ℂ] ℂ)
    (κ : LinearMap.BilinForm ℂ V) (σ : V →ₛₗ[starRingEnd ℂ] V)
    (A : T →ₗ[ℂ] V) (B : RealOneForm T V) (u v : T) :
    metricContraction g l κ σ A B * (g.volume u v : ℂ) =
      I * wedge κ A (starForm σ B) u v := by
  let e := g.unitVector l
  have he : g.val e e = 1 := g.unitVector_spec l
  have hn := g.ne_zero_of_unit he
  obtain ⟨a, b, hu⟩ := planeCoordinates l hn u
  obtain ⟨c, d, hv⟩ := planeCoordinates l hn v
  change frameSum κ A (starForm σ B) e (I • e) * (g.volume u v : ℂ) =
    I * wedge κ A (starForm σ B) u v
  rw [hu, hv, g.volume_coordinates he, wedge_coordinates, frameEvaluation]
  ring

/-- The contraction agrees with the stated sum in every real orthonormal
frame, including a frame of the opposite orientation. -/
theorem metricContraction_eq_frameSum (g : CompatibleMetric T)
    (l : T ≃ₗ[ℂ] ℂ) (κ : LinearMap.BilinForm ℂ V)
    (σ : V →ₛₗ[starRingEnd ℂ] V) (A : T →ₗ[ℂ] V) (B : RealOneForm T V)
    (e f : T) (he : g.val e e = 1) (hf : g.val f f = 1)
    (hef : g.val e f = 0) :
    metricContraction g l κ σ A B = frameSum κ A (starForm σ B) e f := by
  have h := contraction_density g l κ σ A B e (I • e)
  rw [g.volume_unit he, Complex.ofReal_one, mul_one, ← frameEvaluation] at h
  obtain ⟨a, b, hs⟩ := planeCoordinates l (g.ne_zero_of_unit he) f
  have h0 : g.val e (I • e) = 0 := (g.symm e (I • e)).trans (g.orthogonal e)
  rw [hs, g.add_right, g.real_right, g.real_right, he, h0,
    mul_one, mul_zero, add_zero] at hef
  rw [hef, Complex.ofReal_zero, zero_smul, zero_add] at hs
  rw [hs, g.real_left, g.real_right, g.compatible, he, mul_one] at hf
  have hb : (b : ℂ) * (b : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, hf, Complex.ofReal_one]
  have scale (w : T) :
      κ (A ((b : ℂ) • w)) ((starForm σ B).val ((b : ℂ) • w)) =
        κ (A w) ((starForm σ B).val w) := by
    simp only [map_smul, (starForm σ B).real_smul, LinearMap.smul_apply,
      smul_eq_mul]
    rw [← mul_assoc, hb, one_mul]
  rw [h, hs]
  unfold frameSum
  rw [scale]

/-- The real one-form underlying (2i)⁻¹ Ψμ, with the normalization
of the project's Beltrami contraction C. -/
def normalizedBeltrami (Ψ : T →ₗ[ℂ] V) (μ : T →ₛₗ[starRingEnd ℂ] T) :
    RealOneForm T V where
  val u := (2 * I)⁻¹ • Ψ (μ u)
  add u v := by simp only [map_add, smul_add]
  real_smul r u := by
    change (2 * I)⁻¹ • Ψ (μ ((r : ℂ) • u)) =
      (r : ℂ) • ((2 * I)⁻¹ • Ψ (μ u))
    rw [map_smulₛₗ, Complex.conj_ofReal, map_smul]
    exact smul_comm _ _ _

private theorem normalization_scalar : I * (2 * I)⁻¹ = (1 / 2 : ℂ) := by
  rw [← div_eq_mul_inv]
  apply (div_eq_div_iff (mul_ne_zero two_ne_zero Complex.I_ne_zero) two_ne_zero).2
  ring

private theorem normalized_wedge (κ : LinearMap.BilinForm ℂ V)
    (σ : V →ₛₗ[starRingEnd ℂ] V) (hσ : Function.Involutive σ)
    (A Ψ : T →ₗ[ℂ] V) (μ : T →ₛₗ[starRingEnd ℂ] T) (u v : T) :
    I * wedge κ A (starForm σ (starForm σ (normalizedBeltrami Ψ μ))) u v =
      (1 / 2 : ℂ) * (κ (A u) (Ψ (μ v)) - κ (A v) (Ψ (μ u))) := by
  unfold wedge
  rw [starForm_twice_apply σ hσ _ v, starForm_twice_apply σ hσ _ u]
  change I * (κ (A u) ((2 * I)⁻¹ • Ψ (μ v)) -
    κ (A v) ((2 * I)⁻¹ • Ψ (μ u))) = _
  simp only [map_smul, smul_eq_mul]
  rw [← mul_sub, ← mul_assoc, normalization_scalar]

/-- In any complex coordinate dz, the coefficients are obtained on the
vector dz⁻¹(1). Antilinearity gives the conjugate differential in the
second factor of the alternating product. -/
theorem tensor_coordinates (κ : LinearMap.BilinForm ℂ V)
    (A Ψ : T →ₗ[ℂ] V) (μ : T →ₛₗ[starRingEnd ℂ] T)
    (dz : T ≃ₗ[ℂ] ℂ) (u v : T) :
    κ (A u) (Ψ (μ v)) - κ (A v) (Ψ (μ u)) =
      κ (A (dz.symm 1)) (Ψ (dz.symm 1)) * dz (μ (dz.symm 1)) *
        (dz u * (starRingEnd ℂ) (dz v) - dz v * (starRingEnd ℂ) (dz u)) := by
  have hw (w : T) : w = dz w • dz.symm 1 := by
    apply dz.injective
    rw [map_smul, dz.apply_symm_apply, smul_eq_mul, mul_one]
  have lin (F : T →ₗ[ℂ] V) (w : T) : F w = dz w • F (dz.symm 1) := by
    exact (congrArg (fun t => F t) (hw w)).trans
      (map_smul F (dz w) (dz.symm 1))
  have anti (w : T) :
      dz (μ w) = (starRingEnd ℂ) (dz w) * dz (μ (dz.symm 1)) := by
    calc
      dz (μ w) = dz (μ (dz w • dz.symm 1)) :=
        congrArg (fun t => dz (μ t)) (hw w)
      _ = _ := by rw [map_smulₛₗ, map_smul, smul_eq_mul]
  rw [lin A u, lin A v, lin Ψ (μ v), lin Ψ (μ u), anti v, anti u]
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
  ring

end Plane

/-- A compatible Riemannian metric on the surface. In a holomorphic
chart the two diagonal metric coefficients agree and the mixed
coefficient vanishes, so smoothness is tested on the first real axis. -/
structure SurfaceMetric (X : Type*) [TopologicalSpace X] [ChartedSpace ℂ X] where
  fiber : (x : X) → CompatibleMetric (Tx x)
  smooth : ∀ i : X, ContDiffOn ℝ ∞
    (fun z : ℂ => (fiber ((chartAt ℂ i).symm z)).val
      (realAxis i z) (realAxis i z)) (chartAt ℂ i).target

section Surface

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
variable {W : X → Type*} [∀ x, AddCommGroup (W x)] [∀ x, Module ℂ (W x)]

/-- The tangent fiber of the complex one-dimensional model is ℂ. The
frame independence lemma permits any complex linear coordinate here. -/
def modelLine (x : X) : Tx x ≃ₗ[ℂ] ℂ := LinearEquiv.refl ℂ ℂ

/-- Evaluation of H_g(A,B) dV_g on two real tangent vectors. -/
def density (g : SurfaceMetric X)
    (κ : (x : X) → LinearMap.BilinForm ℂ (W x))
    (σ : (x : X) → W x →ₛₗ[starRingEnd ℂ] W x)
    (A : (x : X) → Tx x →ₗ[ℂ] W x)
    (B : (x : X) → RealOneForm (Tx x) (W x))
    (x : X) (u v : Tx x) : ℂ :=
  metricContraction (g.fiber x) (modelLine x) (κ x) (σ x) (A x) (B x) *
    ((g.fiber x).volume u v : ℂ)

/-- The complex covariant tensor obtained from the two (1,0)-forms. -/
def pairingTensor (κ : (x : X) → LinearMap.BilinForm ℂ (W x))
    (A Ψ : (x : X) → Tx x →ₗ[ℂ] W x) (x : X) :
    LinearMap.BilinForm ℂ (Tx x) :=
  (κ x).compl₁₂ (A x) (Ψ x)

def beltramiStar (σ : (x : X) → W x →ₛₗ[starRingEnd ℂ] W x)
    (Ψ : (x : X) → Tx x →ₗ[ℂ] W x) (μ : Beltrami X) (x : X) :
    RealOneForm (Tx x) (W x) :=
  starForm (σ x) (normalizedBeltrami (Ψ x) (μ.val x))

/-- The metric contraction density is i times the unnormalized wedge
pairing. Substituting the starred normalized Beltrami contraction gives
one half of the contracted quadratic tensor. The final equality spells
out its coefficient in every complex coordinate dz. -/
theorem metricContractionAndBeltrami [IsManifold 𝓘(ℂ, ℂ) ∞ X]
    (g : SurfaceMetric X)
    (κ : (x : X) → LinearMap.BilinForm ℂ (W x))
    (σ : (x : X) → W x →ₛₗ[starRingEnd ℂ] W x)
    (hσ : ∀ x : X, Function.Involutive (σ x))
    (A : (x : X) → Tx x →ₗ[ℂ] W x) :
    (∀ (B : (x : X) → RealOneForm (Tx x) (W x)) (x : X) (u v : Tx x),
      density g κ σ A B x u v =
        I * wedge (κ x) (A x) (starForm (σ x) (B x)) u v) ∧
    (∀ (Ψ : (x : X) → Tx x →ₗ[ℂ] W x) (μ : Beltrami X)
        (x : X) (u v : Tx x),
      density g κ σ A (beltramiStar σ Ψ μ) x u v =
        (1 / 2 : ℂ) * tensorMu (pairingTensor κ A Ψ) μ x u v ∧
      ∀ dz : Tx x ≃ₗ[ℂ] ℂ,
        let e := dz.symm 1
        let a := A x e
        let b := Ψ x e
        let m := dz (μ.val x e)
        density g κ σ A (beltramiStar σ Ψ μ) x u v =
          (1 / 2 : ℂ) * (κ x a b * m *
            (dz u * (starRingEnd ℂ) (dz v) - dz v * (starRingEnd ℂ) (dz u)))) := by
  constructor
  · intro B x u v
    exact contraction_density (g.fiber x) (modelLine x) (κ x) (σ x)
      (A x) (B x) u v
  · intro Ψ μ x u v
    have h : density g κ σ A (beltramiStar σ Ψ μ) x u v =
        (1 / 2 : ℂ) * tensorMu (pairingTensor κ A Ψ) μ x u v := by
      unfold density
      rw [contraction_density]
      exact normalized_wedge (κ x) (σ x) (hσ x) (A x) (Ψ x) (μ.val x) u v
    refine ⟨h, ?_⟩
    intro dz
    exact h.trans (congrArg (fun t : ℂ => (1 / 2 : ℂ) * t)
      (tensor_coordinates (κ x) (A x) (Ψ x) (μ.val x) dz u v))

end Surface

end ComplexFiberBundle.Geometry.Energy.HiggsPairingDensity

end
