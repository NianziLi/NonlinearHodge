import ComplexFiberBundle.Geometry.ChernConnections.ChernConnection
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Geometry.Manifold.MFDeriv.Basic

/-!
Li–Sheng, arXiv:2602.13838v3, §6.1, Lemma 6.6.

We use the preferred holomorphic chart at each point for tangent coordinates.
The derivatives of chart changes below transport those coordinates to any
other chart. Thus a function with values in E records a tangent section
without choosing a global trivialization of the tangent bundle.

The real splitting and its conjugation are those of PaperGeometry.ChernConnection.
The parent Theorem 1.16 (= 6.32) still requires the geometric constructions
for arbitrary curve families, the moduli spaces and the nonabelian Hodge
comparison. This module establishes the two conjugation identities of Lemma 6.6.
-/

noncomputable section

open Complex
open scoped Manifold ContDiff ComplexConjugate
open NonlinearHodge.PaperGeometry

namespace NzLean.VariationNonabelianHodgeStructure.Lemma66

abbrev RealPairing (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :=
  V →L[ℝ] V →L[ℝ] ℝ

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
  [TopologicalSpace Y] [ChartedSpace E Y]

/-- The complex structure of the chosen holomorphic charts. -/
def baseJ : E →L[ℝ] E :=
  (I • ContinuousLinearMap.id ℂ E).restrictScalars ℝ

private theorem baseJ_apply (u : E) : baseJ u = I • u := rfl

private theorem j_square (u : E) : I • (I • u) = -u := by
  rw [smul_smul, Complex.I_mul_I, neg_one_smul]

/-- Differential from the chart at a to the preferred chart at its point z. -/
def fromChart (a : Y) (z : E) : E →L[ℂ] E :=
  fderiv ℂ (fun t => chartAt E ((chartAt E a).symm z) ((chartAt E a).symm t)) z

/-- Differential from the preferred chart at x to the chart at a. -/
def toChart (a x : Y) : E →L[ℂ] E :=
  fderiv ℂ (fun t => chartAt E a ((chartAt E x).symm t)) (chartAt E x x)

def vectorIn (v : Y → E) (a : Y) (z : E) : E :=
  let x := (chartAt E a).symm z
  toChart (E := E) a x (v x)

def HolomorphicField (v : Y → E) : Prop :=
  ∀ a : Y, DifferentiableOn ℂ (vectorIn v a) (chartAt E a).target

def coordinateFn {F : Type*} (f : Y → F) (x : Y) (z : E) : F :=
  f ((chartAt E x).symm z)

def SmoothFn {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : Y → F) : Prop :=
  ∀ x : Y, ContDiffAt ℝ ∞ (coordinateFn f x) (chartAt E x x)

def HolomorphicFn (f : Y → ℂ) : Prop :=
  ∀ x : Y, DifferentiableAt ℂ (coordinateFn f x) (chartAt E x x)

/-- The ordinary real differential, evaluated on a real tangent vector. -/
def realD {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : Y → F) (x : Y) (w : E) : F :=
  fderiv ℝ (coordinateFn f x) (chartAt E x x) w

def dbar (f : Y → ℂ) (x : Y) (w : E) : ℂ :=
  (2 : ℝ)⁻¹ • (realD f x w + I * realD f x (I • w))

def partialPart (f : Y → ℂ) (x : Y) (w : E) : ℂ :=
  (2 : ℝ)⁻¹ • (realD f x w - I * realD f x (I • w))

/-- The metric on two constant coordinate vectors in the chart at a. -/
def metricIn (g : Y → RealPairing E) (a : Y) (u w z : E) : ℝ :=
  g ((chartAt E a).symm z) (fromChart a z u) (fromChart a z w)

/-- The coordinate formula for the vanishing Lie derivative of the metric. -/
def Killing (g : Y → RealPairing E) (v : Y → E) : Prop :=
  ∀ (a : Y) (z : E), z ∈ (chartAt E a).target → ∀ u w : E,
    fderiv ℝ (metricIn g a u w) z (vectorIn v a z) +
      metricIn g a (fderiv ℝ (vectorIn v a) z u) w z +
      metricIn g a u (fderiv ℝ (vectorIn v a) z w) z = 0

def endomorphismIn (J : Y → E →L[ℝ] E) (a : Y) (u z : E) : E :=
  let x := (chartAt E a).symm z
  toChart (E := E) a x (J x (fromChart a z u))

/-- We use the convention ω(u,w) = g(Ju,w). -/
def fundamentalIn (g : Y → RealPairing E) (J : Y → E →L[ℝ] E)
    (a : Y) (u w z : E) : ℝ :=
  let x := (chartAt E a).symm z
  g x (J x (fromChart a z u)) (fromChart a z w)

/-- The exterior derivative on triples of constant coordinate vectors. -/
def ClosedFundamental (g : Y → RealPairing E) (J : Y → E →L[ℝ] E) : Prop :=
  ∀ (a : Y) (z : E), z ∈ (chartAt E a).target → ∀ u v w : E,
    fderiv ℝ (fundamentalIn g J a v w) z u +
      fderiv ℝ (fundamentalIn g J a w u) z v +
      fderiv ℝ (fundamentalIn g J a u v) z w = 0

/-- A Kähler metric on the given complex manifold. -/
structure Kahler (V M : Type*) [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V] [FiniteDimensional ℂ V]
    [TopologicalSpace M] [T2Space M] [ChartedSpace V M]
    [IsManifold 𝓘(ℂ, V) ∞ M] where
  g : M → RealPairing V
  symmetric : ∀ (x : M) (u w : V), g x u w = g x w u
  positive : ∀ (x : M) (u : V), u ≠ 0 → 0 < g x u u
  smooth : ∀ (a : M) (u w : V),
    ContDiffOn ℝ ∞ (metricIn g a u w) (chartAt V a).target
  hermitian : ∀ (x : M) (u w : V), g x (I • u) (I • w) = g x u w
  closed : ClosedFundamental g (fun _ => baseJ)

/-- The other Kähler complex structures are expressed in the same real
charts. The fourth condition is vanishing of the Nijenhuis tensor on
constant coordinate vectors. -/
def KahlerFor (g : Y → RealPairing E) (J : Y → E →L[ℝ] E) : Prop :=
  (∀ (x : Y) (u : E), J x (J x u) = -u) ∧
  (∀ (a : Y) (u : E),
    ContDiffOn ℝ ∞ (endomorphismIn J a u) (chartAt E a).target) ∧
  (∀ (x : Y) (u w : E), g x (J x u) (J x w) = g x u w) ∧
  (∀ (a : Y) (z : E), z ∈ (chartAt E a).target → ∀ u v : E,
    fderiv ℝ (endomorphismIn J a v) z (endomorphismIn J a u z) -
      fderiv ℝ (endomorphismIn J a u) z (endomorphismIn J a v z) =
    endomorphismIn J a (fderiv ℝ (endomorphismIn J a v) z u -
      fderiv ℝ (endomorphismIn J a u) z v) z) ∧
  ClosedFundamental g J

/-- Hyperkähler data in the holomorphic charts of J_B, with J_C = J_A J_B. -/
structure Hyperkahler (V M : Type*) [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V] [FiniteDimensional ℂ V]
    [TopologicalSpace M] [T2Space M] [ChartedSpace V M]
    [IsManifold 𝓘(ℂ, V) ∞ M] where
  B : Kahler V M
  JA : M → V →L[ℝ] V
  JC : M → V →L[ℝ] V
  kahlerA : KahlerFor B.g JA
  kahlerC : KahlerFor B.g JC
  AB : ∀ (x : M) (u : V), JC x u = JA x (I • u)
  BA : ∀ (x : M) (u : V), I • JA x u = -(JC x u)

/- A pair (r,s) represents r + i s in the complexification of the
underlying real tangent space. Scalar I acting on E itself is J_B.
A holomorphic tangent coordinate u represents (u - i J_B u)/2.
Real test vectors determine the values of complexified one-forms. -/

def as10 (u : E) : E × E :=
  ((2 : ℝ)⁻¹ • u, -(I • ((2 : ℝ)⁻¹ • u)))

def barVector (p : E × E) : E × E := (p.1, -p.2)

def timesI (p : E × E) : E × E := (-p.2, p.1)

def extendJ (J : E →L[ℝ] E) (p : E × E) : E × E := (J p.1, J p.2)

def contract (g : RealPairing E) (J : E →L[ℝ] E) (p : E × E) (w : E) : ℂ :=
  ⟨g (J p.1) w, g (J p.2) w⟩

private theorem contract10 (g : RealPairing E) (u w : E) :
    contract g baseJ (as10 u) w =
      (2 : ℝ)⁻¹ • (⟨g (I • u) w, g u w⟩ : ℂ) := by
  change (⟨g (I • ((2 : ℝ)⁻¹ • u)) w,
    g (I • (-(I • ((2 : ℝ)⁻¹ • u)))) w⟩ : ℂ) = _
  rw [smul_neg, j_square, neg_neg, smul_comm I ((2 : ℝ)⁻¹) u]
  apply Complex.ext <;> simp [map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul]

private theorem conjugate_contract (g : RealPairing E) (J : E →L[ℝ] E)
    (p : E × E) (w : E) :
    conj (contract g J p w) = contract g J (barVector p) w := by
  apply Complex.ext <;> simp [contract, barVector]

private theorem half_twice (z : ℂ) : (2 : ℝ)⁻¹ • (z + z) = z := by
  rw [← two_smul ℝ z, smul_smul,
    inv_mul_cancel₀ (two_ne_zero : (2 : ℝ) ≠ 0), one_smul]

/-- The potential f_u + i f_w in real and imaginary coordinates. -/
def pairFn (a b : Y → ℝ) (x : Y) : ℂ := ⟨a x, b x⟩

private def pairToComplex : (ℝ × ℝ) →L[ℝ] ℂ :=
  Complex.equivRealProdCLM.symm.toContinuousLinearMap

private theorem smooth_pair {a b : Y → ℝ}
    (ha : SmoothFn (E := E) a) (hb : SmoothFn (E := E) b) :
    SmoothFn (E := E) (pairFn a b) := by
  intro x
  have h : ContDiff ℝ ∞ pairToComplex := pairToComplex.contDiff
  have e := h.contDiffAt.comp (chartAt E x x) ((ha x).prodMk (hb x))
  exact e

private theorem differential_pair {a b : Y → ℝ}
    (ha : SmoothFn (E := E) a) (hb : SmoothFn (E := E) b) (x : Y) (w : E) :
    realD (pairFn a b) x w = (⟨realD a x w, realD b x w⟩ : ℂ) := by
  have da := (ha x).differentiableAt (by simp)
  have db := (hb x).differentiableAt (by simp)
  have hd := (pairToComplex.hasFDerivAt.comp (chartAt E x x)
    (da.hasFDerivAt.prodMk db.hasFDerivAt)).fderiv
  have e := congrArg (fun L : E →L[ℝ] ℂ => L w) hd
  exact e

/-- Holomorphicity gives ∂f = df. The real chain rule then gives the
ordinary differential of half the conjugate function. -/
private theorem differential_half_conjugate {f : Y → ℂ}
    (hf : HolomorphicFn (E := E) f) (x : Y) (w : E) :
    realD (fun y => (2 : ℝ)⁻¹ • conj (f y)) x w =
      (2 : ℝ)⁻¹ • conj (partialPart f x w) := by
  have hd := (hf x).hasFDerivAt.restrictScalars ℝ
  have hi : realD f x (I • w) = I * realD f x w := by
    unfold realD
    rw [hd.fderiv]
    exact map_smul (fderiv ℂ (coordinateFn f x) (chartAt E x x)) I w
  have hp : partialPart f x w = realD f x w := by
    rw [partialPart, hi, ← mul_assoc, Complex.I_mul_I, neg_one_mul,
      sub_neg_eq_add, half_twice]
  rw [hp]
  let c : ℂ →L[ℝ] ℂ := (2 : ℝ)⁻¹ • Complex.conjCLE.toContinuousLinearMap
  have h := (c.hasFDerivAt.comp (chartAt E x x)
    hd.differentiableAt.hasFDerivAt).fderiv
  have e := congrArg (fun L : E →L[ℝ] ℂ => L w) h
  exact e

variable [FiniteDimensional ℂ E] [T2Space Y] [IsManifold 𝓘(ℂ, E) ∞ Y]

/-- The real field corresponding to u is u plus its conjugate.
The Hamiltonian equation is df = ι_{u_ℝ} ω. -/
def RealPotential (G : Kahler E Y) (u : Y → E) (f : Y → ℝ) : Prop :=
  SmoothFn (E := E) f ∧
    ∀ (x : Y) (w : E), realD f x w = G.g x (I • u x) w

private theorem negative_potential {G : Kahler E Y} {u : Y → E} {f : Y → ℝ}
    (h : RealPotential G u f) : RealPotential G (-u) (-f) := by
  constructor
  · intro x
    exact (h.1 x).neg
  · intro x w
    have hd := (h.1 x).differentiableAt (by simp)
    have e := congrArg (fun L : E →L[ℝ] ℝ => L w) hd.hasFDerivAt.neg.fderiv
    change realD (-f) x w = -realD f x w at e
    simp only [e, h.2, Pi.neg_apply, smul_neg, map_neg, ContinuousLinearMap.neg_apply]

/-- Combining the two real Hamiltonian equations and projecting onto type
(0,1) gives the potential of u + i v. -/
private theorem combined_potential {G : Kahler E Y} {u v : Y → E} {a b : Y → ℝ}
    (ha : RealPotential G u a) (hb : RealPotential G v b) (x : Y) (w : E) :
    contract (G.g x) baseJ (as10 ((u + I • v) x)) w = dbar (pairFn a b) x w := by
  rw [contract10, dbar]
  apply congrArg (fun z : ℂ => (2 : ℝ)⁻¹ • z)
  simp only [differential_pair ha.1 hb.1, ha.2, hb.2, G.hermitian,
    Pi.add_apply, Pi.smul_apply, smul_add, j_square, map_add, map_neg,
    ContinuousLinearMap.add_apply, ContinuousLinearMap.neg_apply]
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, add_comm]

/-- Contraction with Ω_{J_B} = ω_{J_A} - i ω_{J_C}. -/
def omegaContraction (H : Hyperkahler E Y) (x : Y) (p : E × E) (w : E) : ℂ :=
  contract (H.B.g x) (H.JA x) p w - I * contract (H.B.g x) (H.JC x) p w

/-- The vector appearing on the right of the second identity. -/
def rotated (H : Hyperkahler E Y) (v : Y → E) (x : Y) : E × E :=
  timesI (extendJ (H.JA x) (barVector (as10 (v x))))

/-- The defining Hamiltonian equation for the conjugate field. -/
def ConjugateHamiltonian (G : Kahler E Y) (f : Y → ℂ) (t : Y → E × E) : Prop :=
  ∀ (x : Y) (w : E), contract (G.g x) baseJ (t x) w =
    -realD (fun y => (2 : ℝ)⁻¹ • conj (f y)) x w

private theorem conjugate_omega (H : Hyperkahler E Y) (x : Y) (p : E × E) (w : E) :
    conj (omegaContraction H x p w) =
      contract (H.B.g x) (H.JA x) (barVector p) w +
      I * contract (H.B.g x) (H.JC x) (barVector p) w := by
  rw [omegaContraction, map_sub, map_mul, Complex.conj_I,
    conjugate_contract, conjugate_contract, neg_mul, sub_neg_eq_add]

/-- The type (2,0) calculation. Substituting J_C = J_A J_B makes the
contraction of Ω with the conjugate of a (1,0) vector vanish. -/
private theorem omega_kills_bar (H : Hyperkahler E Y) (x : Y) (u w : E) :
    contract (H.B.g x) (H.JA x) (barVector (as10 u)) w =
      I * contract (H.B.g x) (H.JC x) (barVector (as10 u)) w := by
  simp only [contract, barVector, as10, neg_neg, H.AB, j_square, map_neg,
    ContinuousLinearMap.neg_apply]
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]

/-- The quaternionic identity J_B J_A = -J_C gives the last contraction
in the paper's proof. -/
private theorem rotated_contract (H : Hyperkahler E Y) (x : Y) (p : E × E) (w : E) :
    contract (H.B.g x) baseJ (timesI (extendJ (H.JA x) p)) w =
      -(I * contract (H.B.g x) (H.JC x) p w) := by
  simp only [contract, timesI, extendJ, baseJ_apply, smul_neg, H.BA,
    neg_neg, map_neg, ContinuousLinearMap.neg_apply]
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]

/-- Positivity of g proves nondegeneracy of its fundamental form. -/
private theorem real_separation (G : Kahler E Y) (x : Y) {a b : E}
    (h : ∀ w : E, G.g x (I • a) w = G.g x (I • b) w) : a = b := by
  have hz (w : E) : G.g x (I • a - I • b) w = 0 := by
    rw [map_sub, ContinuousLinearMap.sub_apply, h w, sub_self]
  have he : I • a - I • b = 0 := by
    by_contra hn
    exact (ne_of_gt (G.positive x _ hn)) (hz _)
  have e := congrArg (fun z : E => -(I • z)) (sub_eq_zero.mp he)
  simpa only [j_square, neg_neg] using e

private theorem contraction_injective (G : Kahler E Y) (x : Y) (p q : E × E)
    (h : ∀ w : E, contract (G.g x) baseJ p w = contract (G.g x) baseJ q w) :
    p = q := by
  apply Prod.ext
  · apply real_separation G x
    intro w
    exact congrArg Complex.re (h w)
  · apply real_separation G x
    intro w
    exact congrArg Complex.im (h w)

/-- Li–Sheng, Lemma 6.6. The first assertion supplies simultaneous potentials
for v and its real-form conjugate. The second constructs i J_A (bar v) as
the Hamiltonian field of -conj(f)/2 and proves uniqueness among all
complexified tangent sections. -/
theorem conjugateHamiltonians :
    (∀ (G : Kahler E Y) (K : Submodule ℝ (Y → E))
        (direct : ∀ b : K, I • b.val ∈ K → b = 0),
      (∀ u : K, HolomorphicField u.val ∧ Killing G.g u.val) →
      (∀ u : K, ∃ a : Y → ℝ, RealPotential G u.val a) →
      ∀ v : ChernConnection.ComplexSpan K, HolomorphicField v.val →
        ∃ f : Y → ℂ, SmoothFn (E := E) f ∧
          (∀ (x : Y) (w : E),
            contract (G.g x) baseJ (as10 (v.val x)) w = dbar f x w) ∧
          (∀ (x : Y) (w : E),
            contract (G.g x) baseJ
              (as10 ((ChernConnection.conjugate K direct v).val x)) w =
                dbar (fun y => conj (f y)) x w)) ∧
    (∀ (H : Hyperkahler E Y) (v : Y → E) (f : Y → ℂ),
      HolomorphicField v → HolomorphicFn (E := E) f →
      (∀ (x : Y) (w : E),
        omegaContraction H x (as10 (v x)) w = partialPart f x w) →
      ConjugateHamiltonian H.B f (rotated H v) ∧
        (∀ t : Y → E × E, ConjugateHamiltonian H.B f t → t = rotated H v)) := by
  constructor
  · intro G K direct _aut ham v _hol
    obtain ⟨⟨u, w⟩, rfl⟩ := (ChernConnection.split K direct).surjective v
    obtain ⟨a, ha⟩ := ham u
    obtain ⟨b, hb⟩ := ham w
    have hc : (fun y => conj (pairFn a b y)) = pairFn a (-b) := by
      funext y
      apply Complex.ext <;> simp [pairFn]
    refine ⟨pairFn a b, smooth_pair ha.1 hb.1, ?_, ?_⟩
    · intro x z
      exact combined_potential ha hb x z
    · intro x z
      rw [ChernConnection.conjugate_split, hc]
      exact combined_potential ha (negative_potential hb) x z
  · intro H v f _hol hf ham
    have sol : ConjugateHamiltonian H.B f (rotated H v) := by
      intro x w
      rw [rotated, rotated_contract H x, differential_half_conjugate hf x w,
        ← ham x w, conjugate_omega H x, omega_kills_bar H x (v x) w, half_twice]
    refine ⟨sol, ?_⟩
    intro t ht
    funext x
    apply contraction_injective H.B x
    intro w
    exact (ht x w).trans (sol x w).symm

end NzLean.VariationNonabelianHodgeStructure.Lemma66

end
