import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.NormNum
import ComplexFiberBundle.Geometry.Energy.EnergyGradient
import ComplexFiberBundle.Geometry.Twisting.ConjugateHamiltonianFields

/-!
Li–Sheng, arXiv:2602.13838v3, Lemma 6.27 (lem:theta_grad_energy),
Joint moduli spaces of stable Higgs bundles, line 2785.

We use the hyperkähler manifold and preferred tangent coordinates of
Lemma 6.6. A pair represents a vector in the complexification of the
real tangent space. Multiplication by Complex.I on the coordinate
space itself represents J_B.
-/

noncomputable section

namespace NzLean.VariationNonabelianHodgeStructure.Lemma627

open NzLean.VariationNonabelianHodgeStructure.Lemma66
open InnerProductSpace
open scoped Manifold ContDiff

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000

private def dualForm {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (p : V →ₗ[ℝ] ℝ) : V →L[ℝ] ℝ :=
  ⟨p, p.continuous_of_finiteDimensional⟩

section MetricDuality

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The pre-inner-product data underlying the positive definite metric.
Mathlib's ofCore takes this parent, whereas toNormedAddCommGroup uses
positive definiteness as well. Both constructions use the same pairing. -/
private abbrev metricPreCore (c : InnerProductSpace.Core ℝ V) :
    PreInnerProductSpace.Core ℝ V :=
  { c with }

private def corePair (c : InnerProductSpace.Core ℝ V) (v w : V) : ℝ := by
  letI : NormedAddCommGroup V := @InnerProductSpace.Core.toNormedAddCommGroup _ _ _ _ _ c
  letI : InnerProductSpace ℝ V := @InnerProductSpace.ofCore _ _ _ _ _ (metricPreCore c)
  exact @inner ℝ V _ v w

variable [FiniteDimensional ℝ V]

/-- Inverse real Riesz map for the specified metric on the tangent fiber. -/
private def raiseCovector (c : InnerProductSpace.Core ℝ V)
    (p : V →ₗ[ℝ] ℝ) : V := by
  letI : NormedAddCommGroup V := @InnerProductSpace.Core.toNormedAddCommGroup _ _ _ _ _ c
  letI : InnerProductSpace ℝ V := @InnerProductSpace.ofCore _ _ _ _ _ (metricPreCore c)
  letI : CompleteSpace V := FiniteDimensional.complete ℝ V
  exact (toDual ℝ V).symm (dualForm p)

private theorem raiseCovector_pair (c : InnerProductSpace.Core ℝ V)
    (p : V →ₗ[ℝ] ℝ) (v : V) :
    corePair c (raiseCovector c p) v = p v := by
  letI : NormedAddCommGroup V := @InnerProductSpace.Core.toNormedAddCommGroup _ _ _ _ _ c
  letI : InnerProductSpace ℝ V := @InnerProductSpace.ofCore _ _ _ _ _ (metricPreCore c)
  letI : CompleteSpace V := FiniteDimensional.complete ℝ V
  have h : (toDual ℝ V) (raiseCovector c p) = dualForm p :=
    (toDual ℝ V).apply_symm_apply (dualForm p)
  have ev : (toDual ℝ V) (raiseCovector c p) v = dualForm p v :=
    congrArg (fun l : V →L[ℝ] ℝ => l v) h
  rw [toDual_apply_apply] at ev
  exact ev

/-- Apply the existing energy-gradient theorem to the actual covectors
expressing dφ and dψ as linear functions on the tangent fiber. Their
derivatives at zero are themselves. This permits the Riesz metric to
vary with the point while retaining the original chart differentials. -/
private theorem energyAt (c : InnerProductSpace.Core ℝ V)
    (A B : V →ₗ[ℝ] V)
    (hA : ∀ v, A (A v) = -v) (hB : ∀ v, B (B v) = -v)
    (anti : ∀ v, B (A v) = -(A (B v)))
    (orth : ∀ v w, corePair c (A v) (A w) = corePair c v w)
    (p q : V →ₗ[ℝ] ℝ) (r s : V)
    (pot : ∀ v, corePair c r v = p v - q (A v)) :
    r = (2 : ℝ) • (s - A (B s)) ↔
      s = (4 : ℝ)⁻¹ • (raiseCovector c p + A (B (raiseCovector c p)) +
        A (raiseCovector c q) + B (raiseCovector c q)) := by
  letI : NormedAddCommGroup V := @InnerProductSpace.Core.toNormedAddCommGroup _ _ _ _ _ c
  letI : InnerProductSpace ℝ V := @InnerProductSpace.ofCore _ _ _ _ _ (metricPreCore c)
  letI : CompleteSpace V := FiniteDimensional.complete ℝ V
  have hg (l : V →ₗ[ℝ] ℝ) :
      HasGradientAt (fun z => dualForm l z) (raiseCovector c l) (0 : V) := by
    have h : (toDual ℝ V) (raiseCovector c l) = dualForm l :=
      (toDual ℝ V).apply_symm_apply (dualForm l)
    apply hasGradientAt_iff_hasFDerivAt.mpr
    rw [h]
    exact (dualForm l).hasFDerivAt
  have hd (l : V →ₗ[ℝ] ℝ) :
      fderiv ℝ (fun z => dualForm l z) (0 : V) = dualForm l :=
    (dualForm l).hasFDerivAt.fderiv
  refine NonlinearHodge.PaperGeometry.HitchinTwist.energy_gradient_formula
    A B hA hB anti orth (hg p) (hg q) ?_
  intro v
  rw [hd p, hd q]
  exact pot v

end MetricDuality

private theorem halfTwice {V : Type*} [AddCommGroup V] [Module ℝ V] (v : V) :
    (2 : ℝ)⁻¹ • ((2 : ℝ) • v) = v := by
  have h : (2 : ℝ) ≠ 0 := by norm_num
  rw [smul_smul, inv_mul_cancel₀ h, one_smul]

private theorem finiteReal (V : Type*) [NormedAddCommGroup V]
    [NormedSpace ℂ V] [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V]
    [FiniteDimensional ℂ V] : FiniteDimensional ℝ V :=
  Module.Finite.trans ℂ V

section ComplexifiedTangent

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The real vector underlying a vector of pure type is the vector
plus its conjugate, hence twice its first coordinate. -/
def realVector (p : E × E) : E := (2 : ℝ) • p.1

/-- The projector (id + iA)/2 on the complexified real tangent space. -/
def project01 (A : E →L[ℝ] E) (p : E × E) : E × E :=
  (2 : ℝ)⁻¹ • (p + timesI (extendJ A p))

private theorem project01_eq {A : E →L[ℝ] E} {p : E × E}
    (h : extendJ A p = -(timesI p)) : project01 A p = p := by
  have hi : timesI (-(timesI p)) = p := by
    apply Prod.ext
    · exact neg_neg p.1
    · exact neg_neg p.2
  unfold project01
  rw [h, hi, ← two_smul ℝ p, halfTwice]

/-- Complex-bilinear extension of the fundamental form g(Au,v).
The contraction against a real direction is the one from Lemma 6.6. -/
def omegaComplex (g : RealPairing E) (A : E →L[ℝ] E)
    (u v : E × E) : ℂ :=
  contract g A u v.1 + Complex.I * contract g A u v.2

/-- Taking the imaginary part of ω(u,v) = i df(v) gives the real part
of the metric identity. The test vector (t,At) has underlying real
vector 2t, which accounts for the normalization of realVector. -/
private theorem extract_real (g : RealPairing E) (A : E →L[ℝ] E)
    (u : E × E) (hu : extendJ A u = timesI u)
    (orth : ∀ a b, g (A a) (A b) = g a b)
    (D : E → ℂ) (t : E)
    (h : omegaComplex g A u (t, A t) =
      Complex.I * (D t + Complex.I * D (A t))) :
    g (realVector u) t = (D t).re - (D (A t)).im := by
  have hu₂ : A u.2 = u.1 := congrArg Prod.snd hu
  have imI (z : ℂ) : (Complex.I * z).im = z.re := by
    simp [Complex.mul_im]
  have reI (z : ℂ) : (Complex.I * z).re = -z.im := by
    simp [Complex.mul_re]
  have hi : (contract g A u t + Complex.I * contract g A u (A t)).im =
      (Complex.I * (D t + Complex.I * D (A t))).im :=
    congrArg Complex.im h
  simp only [Complex.add_im, imI, Complex.add_re, reI] at hi
  change g (A u.2) t + g (A u.1) (A t) =
    (D t).re + -(D (A t)).im at hi
  rw [hu₂, orth] at hi
  rw [realVector, two_smul, map_add, add_apply, sub_eq_add_neg]
  exact hi

/-- Both coordinates of the complexified equation are recovered from
the real equation. The imaginary coordinate uses AC = -B and CB = -A. -/
private theorem twist_eq_real (A B C : E →L[ℝ] E)
    (hA : ∀ v, A (A v) = -v) (hB : ∀ v, B (B v) = -v)
    (hC : ∀ v, C v = A (B v)) (u w : E × E)
    (hu : extendJ A u = timesI u) (hw : extendJ B w = timesI w) :
    u = (2 : ℝ) • (w - extendJ C w) ↔
      realVector u = (2 : ℝ) • (realVector w - C (realVector w)) := by
  have hu₂ : u.2 = -(A u.1) := by
    have e : A u.1 = -u.2 := congrArg Prod.fst hu
    rw [e, neg_neg]
  have hw₂ : w.2 = -(B w.1) := by
    have e : B w.1 = -w.2 := congrArg Prod.fst hw
    rw [e, neg_neg]
  have ac (v : E) : A (C v) = -(B v) := by
    rw [hC v, hA]
  have cb (v : E) : C (B v) = -(A v) := by
    rw [hC (B v), hB v, map_neg]
  constructor
  · intro h
    have h₁ : u.1 = (2 : ℝ) • (w.1 - C w.1) := congrArg Prod.fst h
    unfold realVector
    rw [h₁, map_smul, ← smul_sub]
  · intro h
    unfold realVector at h
    rw [map_smul, ← smul_sub] at h
    have h₁ : u.1 = (2 : ℝ) • (w.1 - C w.1) := by
      simpa only [halfTwice] using
        congrArg (fun z : E => (2 : ℝ)⁻¹ • z) h
    apply Prod.ext
    · exact h₁
    · change u.2 = (2 : ℝ) • (w.2 - C w.2)
      rw [hu₂, h₁, map_smul, map_sub, ac, ← smul_neg, neg_sub,
        hw₂, map_neg, cb, neg_neg]

/-- Differentiating the real and imaginary parts commutes with the
respective real-linear projections from ℂ. -/
private theorem differential_parts {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace E Y] (f : Y → ℂ) (hf : SmoothFn (E := E) f)
    (x : Y) (v : E) :
    realD (E := E) (fun y => (f y).re) x v = (realD (E := E) f x v).re ∧
    realD (E := E) (fun y => (f y).im) x v = (realD (E := E) f x v).im := by
  let F : E → ℂ := coordinateFn (E := E) f x
  let z : E := chartAt E x x
  have hd : DifferentiableAt ℝ F z := (hf x).differentiableAt (by simp)
  have hr : HasFDerivAt (fun t => (F t).re)
      (Complex.reCLM.comp (fderiv ℝ F z)) z :=
    Complex.reCLM.hasFDerivAt.comp z hd.hasFDerivAt
  have hi : HasFDerivAt (fun t => (F t).im)
      (Complex.imCLM.comp (fderiv ℝ F z)) z :=
    Complex.imCLM.hasFDerivAt.comp z hd.hasFDerivAt
  change fderiv ℝ (fun t => (F t).re) z v = (fderiv ℝ F z v).re ∧
    fderiv ℝ (fun t => (F t).im) z v = (fderiv ℝ F z v).im
  rw [hr.fderiv, hi.fderiv]
  exact ⟨rfl, rfl⟩

end ComplexifiedTangent

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℂ E]
  {Y : Type*} [TopologicalSpace Y] [T2Space Y] [ChartedSpace E Y]
  [IsManifold 𝓘(ℂ, E) ∞ Y]

/-- The real inner product on the tangent fiber comes from g_Y.
Symmetry, positivity and bilinearity are supplied by the actual metric. -/
private def coreAt (K : Hyperkahler E Y) (x : Y) :
    InnerProductSpace.Core ℝ E where
  inner u v := K.B.g x u v
  conj_inner_symm := by
    intro u v
    exact K.B.symmetric x _ _
  re_inner_nonneg := by
    intro v
    change 0 ≤ K.B.g x v v
    by_cases hv : v = 0
    · subst v
      simp
    · exact (K.B.positive x v hv).le
  add_left := by
    intro u v w
    change K.B.g x (u + v) w = K.B.g x u w + K.B.g x v w
    rw [map_add, add_apply]
  smul_left := by
    have lin (r : ℝ) (v w : E) :
        K.B.g x (r • v) w = r * K.B.g x v w := by
      rw [map_smul, smul_apply, smul_eq_mul]
    intros
    exact lin _ _ _
  definite := by
    intro v hv
    by_contra hn
    exact (K.B.positive x v hn).ne' hv

private def realCovector (φ : Y → ℝ) (x : Y) : E →ₗ[ℝ] ℝ :=
  (fderiv ℝ (coordinateFn (E := E) φ x) (chartAt E x x)).toLinearMap

/-- Riemannian gradient in the preferred chart at x. The differential
uses the chart norm and the Riesz map uses the metric g_Y at x. -/
def riemannianGrad (K : Hyperkahler E Y) (φ : Y → ℝ) (x : Y) : E := by
  letI : FiniteDimensional ℝ E := finiteReal E
  exact raiseCovector (coreAt K x) (realCovector (E := E) φ x)

/-- The defining metric pairing of the Riemannian gradient. -/
theorem riemannianGrad_pair (K : Hyperkahler E Y) (φ : Y → ℝ)
    (x : Y) (v : E) :
    K.B.g x (riemannianGrad K φ x) v = realD (E := E) φ x v := by
  letI : FiniteDimensional ℝ E := finiteReal E
  exact raiseCovector_pair (coreAt K x) (realCovector (E := E) φ x) v

/-- The Dolbeault differential for J_A is the complexification of the
real differential evaluated on the (0,1) projection. -/
def dbarA (K : Hyperkahler E Y) (f : Y → ℂ) (x : Y) (v : E × E) : ℂ :=
  let p := project01 (K.JA x) v
  realD (E := E) f x p.1 + Complex.I * realD (E := E) f x p.2

/-- Li–Sheng, Lemma 6.27. The field hypotheses are the +i and -i
eigenspace equations in the complexified tangent bundle. The conclusion
is an equivalence of equalities of whole fields, with J_B acting by I
in the preferred holomorphic coordinates. -/
theorem theta_grad_energy (K : Hyperkahler E Y)
    (f : Y → ℂ) (hf : SmoothFn (E := E) f)
    (u w : Y → E × E)
    (hu : ∀ x, extendJ (K.JA x) (u x) = timesI (u x))
    (potential : ∀ v : Y → E × E,
      (∀ x, extendJ (K.JA x) (v x) = -(timesI (v x))) →
      ∀ x, omegaComplex (K.B.g x) (K.JA x) (u x) (v x) =
        Complex.I * dbarA K f x (v x))
    (hw : ∀ x, extendJ (baseJ (E := E)) (w x) = timesI (w x)) :
    (u = fun x => (2 : ℝ) • (w x - extendJ (K.JC x) (w x))) ↔
      (fun x => realVector (w x)) =
        (fun x => (4 : ℝ)⁻¹ •
          (riemannianGrad K (fun y => (f y).re) x +
            K.JC x (riemannianGrad K (fun y => (f y).re) x) +
            K.JA x (riemannianGrad K (fun y => (f y).im) x) +
            Complex.I • riemannianGrad K (fun y => (f y).im) x)) := by
  letI : FiniteDimensional ℝ E := finiteReal E
  let φ : Y → ℝ := fun y => (f y).re
  let ψ : Y → ℝ := fun y => (f y).im
  have pointwise (x : Y) :
      u x = (2 : ℝ) • (w x - extendJ (K.JC x) (w x)) ↔
        realVector (w x) = (4 : ℝ)⁻¹ •
          (riemannianGrad K φ x + K.JC x (riemannianGrad K φ x) +
            K.JA x (riemannianGrad K ψ x) + Complex.I • riemannianGrad K ψ x) := by
    have pot (t : E) : K.B.g x (realVector (u x)) t =
        realD (E := E) φ x t - realD (E := E) ψ x (K.JA x t) := by
      -- The (0,1) lift of the real test vector 2t is (t,J_A t).
      let v : Y → E × E := fun y => (t, K.JA y t)
      have hv (y : Y) : extendJ (K.JA y) (v y) = -(timesI (v y)) := by
        apply Prod.ext
        · exact (neg_neg (K.JA y t)).symm
        · exact K.kahlerA.1 y t
      have he := potential v hv x
      simp only [dbarA, project01_eq (hv x)] at he
      have hr := extract_real (K.B.g x) (K.JA x) (u x) (hu x)
        (K.kahlerA.2.2.1 x) (realD (E := E) f x) t he
      rw [← (differential_parts f hf x t).1,
        ← (differential_parts f hf x (K.JA x t)).2] at hr
      exact hr
    have hB (v : E) : baseJ (baseJ v) = -v := by
      change Complex.I • (Complex.I • v) = -v
      rw [smul_smul, Complex.I_mul_I, neg_one_smul]
    have anti (v : E) : baseJ (K.JA x v) = -(K.JA x (baseJ v)) := by
      change Complex.I • (K.JA x v) = -(K.JA x (Complex.I • v))
      rw [K.BA x v, K.AB x v]
    -- Recover the complex equation from its real component, then use
    -- the existing real energy-gradient theorem for this tangent metric.
    refine (twist_eq_real (K.JA x) (baseJ (E := E)) (K.JC x)
      (K.kahlerA.1 x) hB (K.AB x) (u x) (w x) (hu x) (hw x)).trans ?_
    rw [K.AB x (realVector (w x)), K.AB x (riemannianGrad K φ x)]
    exact energyAt (coreAt K x) (K.JA x).toLinearMap
      (baseJ (E := E)).toLinearMap (K.kahlerA.1 x) hB anti
      (K.kahlerA.2.2.1 x) (realCovector (E := E) φ x)
      (realCovector (E := E) ψ x) (realVector (u x)) (realVector (w x)) pot
  constructor
  · intro h
    funext x
    exact (pointwise x).mp (congrFun h x)
  · intro h
    funext x
    exact (pointwise x).mpr (congrFun h x)

end NzLean.VariationNonabelianHodgeStructure.Lemma627

end
