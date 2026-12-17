import ComplexFiberBundle.Geometry.Hitchin.Variation.HitchinHolonomyGroupoid
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-! # The tangent kernel of a character-variety quotient chart -/

noncomputable section

open Filter Set
open scoped Topology

namespace NonlinearHodge.PaperGeometry.RelativeHolonomy

variable {G S A : Type*} {m : ℕ}
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup S] [NormedSpace ℝ S]
  [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

/-- Infinitesimal simultaneous conjugation of the generator matrices. -/
def conjugationDerivative (ρ : Fin m → A) : A →L[ℝ] (Fin m → A) :=
  ContinuousLinearMap.pi fun i =>
    (ContinuousLinearMap.mul ℝ A).flip (ρ i) - (ContinuousLinearMap.mul ℝ A) (ρ i)

omit [CompleteSpace A] in
@[simp] theorem conjugationDerivative_apply (ρ : Fin m → A) (z : A) (i : Fin m) :
    conjugationDerivative ρ z i = z * ρ i - ρ i * z := rfl

/-- Product coordinates for a slice and the simultaneous conjugation
orbit. The map on Lie algebra coordinates is the representation's
infinitesimal action in the ambient matrix algebra. -/
def generatorOrbitChart (generator : G →L[ℝ] A) (slice : S → Fin m → A)
    (p : G × S) (i : Fin m) : A :=
  NormedSpace.exp (generator p.1) * slice p.2 i * NormedSpace.exp (-(generator p.1))

theorem hasFDerivAt_generatorOrbitChart (generator : G →L[ℝ] A) (slice : S → Fin m → A)
    (T : S →L[ℝ] (Fin m → A)) (dSlice : HasFDerivAt slice T 0) :
    HasFDerivAt (generatorOrbitChart generator slice)
      (((conjugationDerivative (slice 0)).comp generator).coprod T) (0,0) := by
  let fst' := ContinuousLinearMap.fst ℝ G S
  have dExp (L : G × S →L[ℝ] A) : HasFDerivAt (fun p => NormedSpace.exp (L p)) L (0,0) := by
    have d0 : HasFDerivAt NormedSpace.exp (1 : A →L[ℝ] A) (L (0,0)) :=
      L.map_zero.symm ▸ hasFDerivAt_exp_zero (𝕂 := ℝ) (𝔸 := A)
    simpa only [ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp, Function.comp_def] using
      d0.comp (0,0) L.hasFDerivAt
  refine hasFDerivAt_pi'' fun i => ?_
  have dS : HasFDerivAt (Prod.snd : G × S → S) (ContinuousLinearMap.snd ℝ G S) (0,0) :=
    hasFDerivAt_snd
  have ds := dSlice.comp ((0,0) : G × S) dS
  let eval := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => A) i
  have dCoord := eval.hasFDerivAt.comp ((0,0) : G × S) ds
  have hp := dExp (generator.comp fst')
  have hn := dExp (-(generator.comp fst'))
  refine ((hp.mul' dCoord).mul' hn).congr_fderiv ?_
  apply ContinuousLinearMap.ext
  rintro ⟨g,s⟩
  simp [fst', eval, conjugationDerivative_apply, NormedSpace.exp_zero, ContinuousLinearMap.smulRight_apply,
    smul_eq_mul, sub_eq_add_neg, neg_smul]
  abel

/-- On tangent vectors to the represented slice-orbit product, the
kernel of the character coordinates is exactly infinitesimal
simultaneous conjugation through the indicated Lie algebra. -/
theorem quotientDerivative_eq_zero_iff_conjugation
    (generator : G →L[ℝ] A) (slice : S → Fin m → A)
    (T : S →L[ℝ] (Fin m → A)) (dSlice : HasFDerivAt slice T 0)
    (quotient : (Fin m → A) → S) (Q : (Fin m → A) →L[ℝ] S)
    (dQuotient : HasFDerivAt quotient Q (slice 0))
    (label : quotient ∘ generatorOrbitChart generator slice =ᶠ[𝓝 ((0,0) : G × S)] Prod.snd)
    (v : Fin m → A)
    (tangent : ∃ p : G × S, (((conjugationDerivative (slice 0)).comp generator).coprod T) p = v) :
    Q v = 0 ↔ ∃ z : G, v = conjugationDerivative (slice 0) (generator z) := by
  let J := ((conjugationDerivative (slice 0)).comp generator).coprod T
  have dq : HasFDerivAt quotient Q (generatorOrbitChart generator slice (0,0)) := by
    have eq : generatorOrbitChart generator slice (0,0) = slice 0 := by
      funext i
      simp [generatorOrbitChart, NormedSpace.exp_zero]
    rwa [eq]
  have composed := dq.comp (0,0) (hasFDerivAt_generatorOrbitChart generator slice T dSlice)
  have hQ : Q.comp J = ContinuousLinearMap.snd ℝ G S :=
    composed.unique (hasFDerivAt_snd.congr_of_eventuallyEq label)
  constructor
  · intro zero
    obtain ⟨⟨z,s⟩,ht⟩ := tangent
    have hs : Q (J (z,s)) = s := DFunLike.congr_fun hQ (z,s)
    change J (z,s) = v at ht
    rw [ht,zero] at hs
    subst s
    exact ⟨z,by simpa [J] using ht.symm⟩
  · rintro ⟨z,rfl⟩
    have hz : Q (J (z,0)) = 0 := DFunLike.congr_fun hQ (z,0)
    simpa [J] using hz


open CategoryTheory in
/-- A stationary character tangent in a slice-orbit chart gives the
unique normalized infinitesimal gauge on the fundamental groupoid.
The matrices and their derivatives are evaluated on the same list of
generating loops. -/
theorem exists_gauge_of_stationary_character_coordinates
    {M : Type*} [TopologicalSpace M] [PathConnectedSpace M]
    (D : TransportVariation (FundamentalGroupoid M) A) (b : FundamentalGroupoid M)
    (loops : Fin m → End b) (generates : Subgroup.closure (range loops) = ⊤)
    (generator : G →L[ℝ] A) (slice : S → Fin m → A)
    (T : S →L[ℝ] (Fin m → A)) (dSlice : HasFDerivAt slice T 0)
    (quotient : (Fin m → A) → S) (Q : (Fin m → A) →L[ℝ] S)
    (dQuotient : HasFDerivAt quotient Q (slice 0))
    (label : quotient ∘ generatorOrbitChart generator slice =ᶠ[𝓝 ((0,0) : G × S)] Prod.snd)
    (v : Fin m → A)
    (tangent : ∃ p : G × S, (((conjugationDerivative (slice 0)).comp generator).coprod T) p = v)
    (hTransport : ∀ i, (D.transport (loops i).asHom : A) = slice 0 i)
    (hVariation : ∀ i, D.variation (loops i).asHom = v i)
    (stationary : Q v = 0) :
    ∃ z₀ : G, ∃! z : FundamentalGroupoid M → A, z b = generator z₀ ∧
      ∀ {x y : FundamentalGroupoid M} (P : x ⟶ y),
        D.variation P = z y * (D.transport P : A) - (D.transport P : A) * z x := by
  obtain ⟨z₀,hz₀⟩ :=
    (quotientDerivative_eq_zero_iff_conjugation generator slice T dSlice quotient Q dQuotient
      label v tangent).mp stationary
  refine ⟨z₀,(D.existsUnique_gauge_iff_fundamentalGenerators b (generator z₀) (range loops) generates).mp ?_⟩
  rintro _ ⟨i,rfl⟩
  rw [hTransport,hVariation]
  exact congrFun hz₀ i

end NonlinearHodge.PaperGeometry.RelativeHolonomy
