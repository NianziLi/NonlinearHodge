import NonlinearBKNMorphism.Geometry.Energy.EnergyGradient
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Complex.Basic

/-! # Energy and the symplectic connection in a semisimple isomonodromy chart -/

noncomputable section

namespace NonlinearHodge.PaperGeometry.SemisimpleEnergy

open Filter
open scoped Topology

variable {S V : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Write J in product holomorphic coordinates for the isomonodromy structure. -/
def productJ (I : S →ₗ[ℝ] S) (A : V →ₗ[ℝ] V) (v : S × V) : S × V :=
  (I v.1, A v.2)

/-- The real coordinate expression (1/2)ddᶜE for constant tangent vectors,
where dᶜE = -dE ∘ J. Its second derivative is mathlib's Fréchet derivative. -/
def leviForm (E : S × V → ℝ) (I : S →ₗ[ℝ] S) (A : V →ₗ[ℝ] V)
    (x a b : S × V) : ℝ :=
  (-(fderiv ℝ (fderiv ℝ E) x a) (productJ I A b) +
    (fderiv ℝ (fderiv ℝ E) x b) (productJ I A a)) / 2

theorem leviForm_sub_left (E : S × V → ℝ) (I : S →ₗ[ℝ] S) (A : V →ₗ[ℝ] V)
    (x a b c : S × V) : leviForm E I A x (a-b) c = leviForm E I A x a c - leviForm E I A x b c := by
  have hJ : productJ I A (a-b) = productJ I A a - productJ I A b :=
    Prod.ext (I.map_sub _ _) (A.map_sub _ _)
  simp only [leviForm, hJ, map_sub, ContinuousLinearMap.sub_apply]
  ring

/-- First variation of E along the flat horizontal lift of μ in a flat chart. -/
def energyRate (E : S × V → ℝ) (s μ : S) (v : V) : ℝ :=
  fderiv ℝ E (s,v) (μ,0)

theorem fderiv_energyRate (E : S × V → ℝ) (s μ : S) (x v : V)
    (hE : ContDiffAt ℝ 2 E (s,x)) :
    fderiv ℝ (energyRate E s μ) x v = fderiv ℝ (fderiv ℝ E) (s,x) (0,v) (μ,0) := by
  have h := ((hE.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  have incl := (hasFDerivAt_const (𝕜 := ℝ) s x).prodMk (hasFDerivAt_id (𝕜 := ℝ) x)
  have h' := (h.comp x incl).clm_apply (hasFDerivAt_const (𝕜 := ℝ) (μ,(0 : V)) x)
  have hf : HasFDerivAt (energyRate E s μ) _ x := h'
  rw [show fderiv ℝ (energyRate E s μ) x = _ from hf.fderiv]
  simp

/-- In mixed directions the Hessian pairs precisely with the fiber
derivatives of the two real energy variations. -/
theorem mixedLeviForm_eq_energyRates (E : S × V → ℝ)
    (I : S →ₗ[ℝ] S) (A : V →ₗ[ℝ] V) (s μ : S) (x v : V)
    (hE : ContDiffAt ℝ 2 E (s,x)) (hA : ∀ w, A (A w) = -w) :
    leviForm E I A (s,x) (μ,0) (0,A v) =
      (fderiv ℝ (energyRate E s μ) x v + fderiv ℝ (energyRate E s (I μ)) x (A v)) / 2 := by
  rw [fderiv_energyRate E s μ x v hE, fderiv_energyRate E s (I μ) x (A v) hE]
  have sym := (hE.isSymmSndFDerivAt (by simp)).eq (μ,0) (0,v)
  have h₁ : productJ I A (0, A v) = -((0 : S),v) := by
    apply Prod.ext <;> simp [productJ, hA]
  have h₂ : productJ I A (μ,0) = (I μ,0) := by simp [productJ]
  simp only [leviForm, h₁, h₂, map_neg, neg_neg, sym]

/-- The defining symplectic orthogonality and Hitchin's fiberwise Kähler
potential identity give the real pairing used in the energy-gradient lemma. -/
theorem symplectic_correction_pairing (E : S × V → ℝ)
    (I : S →ₗ[ℝ] S) (A : V →ₗ[ℝ] V) (s μ : S) (x u : V)
    (hE : ContDiffAt ℝ 2 E (s,x)) (hA : ∀ v, A (A v) = -v)
    (orthA : ∀ a b, @inner ℝ V _ (A a) (A b) = @inner ℝ V _ a b)
    (fiber : ∀ a b, leviForm E I A (s,x) (0,a) (0,b) = @inner ℝ V _ (A a) b)
    (horizontal : ∀ v, leviForm E I A (s,x) (μ,-u) (0,v) = 0) (v : V) :
    @inner ℝ V _ u v = (fderiv ℝ (energyRate E s μ) x v +
      fderiv ℝ (energyRate E s (I μ)) x (A v)) / 2 := by
  have diff : leviForm E I A (s,x) (μ,-u) (0,A v) =
      leviForm E I A (s,x) (μ,0) (0,A v) - leviForm E I A (s,x) (0,u) (0,A v) := by
    rw [show (μ,-u) = (μ,(0 : V)) - ((0 : S),u) by simp]
    exact leviForm_sub_left _ _ _ _ _ _ _
  have flat : leviForm E I A (s,x) (μ,0) (0,A v) = @inner ℝ V _ u v := by
    rw [horizontal, fiber, orthA] at diff
    exact (sub_eq_zero.mp diff.symm)
  exact flat.symm.trans (mixedLeviForm_eq_energyRates E I A s μ x v hE hA)

/-- In the normalization of the Hamiltonian used for the semisimple energy
variation, Re dφ pairs with -J_C Θ and Im dφ pairs with -J_A Θ. This map
records both real contractions. -/
def hamiltonianForm (A B : V →ₗ[ℝ] V) (θ v : V) : ℂ :=
  ⟨@inner ℝ V _ (-(A (B θ))) v, @inner ℝ V _ (-(A θ)) v⟩

/-- The Hamiltonian and first-variation identities express the mixed
energy pairing in terms of the inverse Hitchin twist. -/
theorem energyRates_eq_inverseTwist_inner (E : S × V → ℝ) (φ : V → ℂ)
    (I : S →ₗ[ℝ] S) (A B : V →ₗ[ℝ] V) (s μ : S) (x θ v : V)
    (hφ : DifferentiableAt ℝ φ x)
    (orthA : ∀ a b, @inner ℝ V _ (A a) (A b) = @inner ℝ V _ a b)
    (hamiltonian : ∀ w, fderiv ℝ φ x w = hamiltonianForm A B θ w)
    (energy₁ : energyRate E s μ =ᶠ[𝓝 x] fun z => 4 * (φ z).re)
    (energy₂ : energyRate E s (I μ) =ᶠ[𝓝 x] fun z => -4 * (φ z).im) :
    (fderiv ℝ (energyRate E s μ) x v + fderiv ℝ (energyRate E s (I μ)) x (A v)) / 2 =
      @inner ℝ V _ ((2 * Real.sqrt 2) • HitchinTwist.inverse A B θ) v := by
  have hre := (Complex.reCLM.hasFDerivAt.comp x hφ.hasFDerivAt).const_mul 4
  have him := (Complex.imCLM.hasFDerivAt.comp x hφ.hasFDerivAt).const_mul (-4)
  have er : HasFDerivAt (energyRate E s μ) _ x := hre.congr_of_eventuallyEq energy₁
  have ei : HasFDerivAt (energyRate E s (I μ)) _ x := him.congr_of_eventuallyEq energy₂
  rw [er.fderiv, ei.fderiv]
  change (4 * (fderiv ℝ φ x v).re + -4 * (fderiv ℝ φ x (A v)).im) / 2 = _
  rw [hamiltonian, hamiltonian]
  simp [hamiltonianForm, HitchinTwist.inverse, smul_smul, mul_assoc,
    Real.sqrt_ne_zero'.2 (by norm_num : 0 < (2 : ℝ)), orthA,
    inner_smul_left, inner_sub_left]
  ring

/-- Semisimple reconstruction on a flat chart. CTW Proposition 7.4 and
Lemma 5.19 supply the Hamiltonian and first-variation identities.
Hitchin (9.10) supplies the fiber potential. The other lift is defined
by symplectic orthogonality. -/
theorem twisted_reconstruction (E : S × V → ℝ) (φ : V → ℂ)
    (I : S →ₗ[ℝ] S) (A B : V →ₗ[ℝ] V) (s μ : S) (x u θ : V)
    (hE : ContDiffAt ℝ 2 E (s,x)) (hφ : DifferentiableAt ℝ φ x)
    (hA : ∀ v, A (A v) = -v)
    (orthA : ∀ a b, @inner ℝ V _ (A a) (A b) = @inner ℝ V _ a b)
    (fiber : ∀ a b, leviForm E I A (s,x) (0,a) (0,b) = @inner ℝ V _ (A a) b)
    (horizontal : ∀ v, leviForm E I A (s,x) (μ,-u) (0,v) = 0)
    (hamiltonian : ∀ v, fderiv ℝ φ x v = hamiltonianForm A B θ v)
    (energy₁ : energyRate E s μ =ᶠ[𝓝 x] fun z => 4 * (φ z).re)
    (energy₂ : energyRate E s (I μ) =ᶠ[𝓝 x] fun z => -4 * (φ z).im) :
    u = (2 * Real.sqrt 2) • HitchinTwist.inverse A B θ := by
  apply ext_inner_right ℝ
  intro v
  rw [symplectic_correction_pairing E I A s μ x u hE hA orthA fiber horizontal]
  exact energyRates_eq_inverseTwist_inner E φ I A B s μ x θ v hφ orthA hamiltonian energy₁ energy₂

end NonlinearHodge.PaperGeometry.SemisimpleEnergy
