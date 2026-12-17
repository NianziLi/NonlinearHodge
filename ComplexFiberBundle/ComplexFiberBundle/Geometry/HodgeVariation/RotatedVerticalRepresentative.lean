import ComplexFiberBundle.Geometry.HodgeVariation.OppositeBaseHarmonicAverage
import ComplexFiberBundle.Geometry.HodgeVariation.FiberRotationOnHarmonicClasses
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Ring

/-!
Li–Sheng, Joint moduli spaces of stable Higgs bundles, proof of
Proposition 6.25 near line 2761. The opening of the subsection
(lines 2676–2677) fixes a connected complex semisimple group with
its Killing form and chooses a representative solving Hitchin's
equations for the fixed reduction. This is the normalization in
`HitchinConnection.killing`.

The calculation uses only the prescribed semiharmonic representatives
of the two lifts. We construct the real form and the compact pairing
from the same reduction as the semiharmonic equations. This identifies
the harmonic pair obtained by averaging with a representative in the
vertical deformation quotient on which the comparison defines JA.
-/

noncomputable section

open Complex LieAlgebra
open scoped ContDiff

namespace ComplexFiberBundle.Geometry.HodgeVariation.RotatedVerticalRepresentative

open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
  (CurveAtlas AdjointFrames forms ScalarBar DbarAt cycles gauges)
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
  (BeltramiRep classOf)
open NzLean.VariationNonabelianHodgeStructure.HarmonicAdjointSwap
  (Column RealFormAtlas VerticalHarmonic scaledHiggs doubleOne primeOne)
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift.HiggsData
open ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault
open ComplexFiberBundle.Geometry.HodgeVariation.FiberRotationOnHarmonicClasses
  (CompactPairing ofPair project JA rotate harmonicFiberRotation adj_involution
    GaugeSection Cocycle asCocycle GaugeStep gaugeSetoid VerticalClass)

variable {X : Type*} {ι : Type*} [TopologicalSpace X]
  {j : CurveAtlas X ι} {L : Type*} [LieRing L] [LieAlgebra ℂ L]
  [FiniteDimensional ℂ L] {J : AdjointFrames j L} {n : ℕ}

/- Smoothness of a reduction can be tested on the columns of a fixed
real basis. The reconstruction map is a continuous linear map between
finite-dimensional normed spaces. -/
private lemma smoothOperator (A : ℂ → Column n →L[ℝ] Column n) (z : ℂ)
    (h : ∀ v, ContDiffAt ℝ ∞ (fun w => A w v) z) :
    ContDiffAt ℝ ∞ A z := by
  let b := Module.finBasis ℝ (Column n)
  let T : (Fin (Module.finrank ℝ (Column n)) → Column n) →ₗ[ℝ]
      (Column n →L[ℝ] Column n) :=
    { toFun := fun g => LinearMap.toContinuousLinearMap (b.constr ℝ g)
      map_add' := by
        intro g h
        apply ContinuousLinearMap.ext
        intro u
        change b.constr ℝ (g + h) u = b.constr ℝ g u + b.constr ℝ h u
        rw [map_add] <;> rfl
      map_smul' := by
        intro r g
        apply ContinuousLinearMap.ext
        intro u
        change b.constr ℝ (r • g) u = r • b.constr ℝ g u
        rw [map_smul] <;> rfl }
  let S := LinearMap.toContinuousLinearMap T
  let f (w : ℂ) (k : Fin (Module.finrank ℝ (Column n))) := A w (b k)
  have hf : ContDiffAt ℝ ∞ f z := contDiffAt_pi.mpr fun k => h (b k)
  have he : (fun w => S (f w)) = A := by
    funext w
    have hl : b.constr ℝ (f w) = (A w).toLinearMap := by
      apply b.ext
      intro k
      rw [Module.Basis.constr_basis] <;> rfl
    apply ContinuousLinearMap.ext
    intro u
    exact congrArg (fun m : Column n →ₗ[ℝ] Column n => m u) hl
  rw [← he]
  exact S.contDiff.contDiffAt.comp z hf

private lemma smoothCoordinates (e : L ≃ₗ[ℂ] Column n) (u : ℂ → L) (z : ℂ)
    (h : ∀ l : L →ₗ[ℂ] ℂ, ContDiffAt ℝ ∞ (fun w => l (u w)) z) :
    ContDiffAt ℝ ∞ (fun w => e (u w)) z := by
  apply contDiffAt_pi.mpr
  intro k
  let π : Column n →ₗ[ℂ] ℂ := LinearMap.proj k
  exact h (π.comp e.toLinearMap)

private def frameMatrix (e : L ≃ₗ[ℂ] Column n) (f : L ≃ₗ[ℂ] L) :
    Column n →L[ℝ] Column n :=
  LinearMap.toContinuousLinearMap
    (((e.symm.trans f).trans e).toLinearMap.restrictScalars ℝ)

private lemma frameMatrix_apply (e : L ≃ₗ[ℂ] Column n) (f : L ≃ₗ[ℂ] L)
    (v : Column n) : frameMatrix e f v = e (f (e.symm v)) := rfl

private lemma smoothFrameMatrix (e : L ≃ₗ[ℂ] Column n)
    (f : ℂ → L ≃ₗ[ℂ] L) (z : ℂ)
    (h : ∀ (v : L) (l : L →ₗ[ℂ] ℂ), ContDiffAt ℝ ∞ (fun w => l (f w v)) z) :
    ContDiffAt ℝ ∞ (fun w => frameMatrix e (f w)) z := by
  apply smoothOperator
  intro v
  exact smoothCoordinates e (fun w => f w (e.symm v)) z (h (e.symm v))

private def cartanMatrix (P : HiggsData J) (e : L ≃ₗ[ℂ] Column n) :
    Column n →L[ℝ] Column n :=
  let c : Column n →ₗ[ℝ] Column n :=
    { toFun := fun v => e (P.reduction.cartan (e.symm v))
      map_add' := by
        intro u v
        simp only [map_add]
      map_smul' := by
        intro r v
        change e (P.reduction.cartan (e.symm (r • v))) =
          r • e (P.reduction.cartan (e.symm v))
        have hr (x : Column n) : r • x = (r : ℂ) • x :=
          (IsScalarTower.algebraMap_smul ℂ r x).symm
        rw [hr v, hr (e _), map_smul, map_smulₛₗ,
          Complex.conj_ofReal, map_smul] }
  LinearMap.toContinuousLinearMap c

private lemma cartanMatrix_apply (P : HiggsData J) (e : L ≃ₗ[ℂ] Column n)
    (v : Column n) : cartanMatrix P e v = e (P.reduction.cartan (e.symm v)) := rfl

private def compactConjugation (P : HiggsData J) (i : ι) (z : ℂ) (v : L) : L :=
  P.reduction.frame i z (P.reduction.cartan ((P.reduction.frame i z).symm v))

private def reductionMatrix (P : HiggsData J) (e : L ≃ₗ[ℂ] Column n)
    (i : ι) (z : ℂ) : Column n →L[ℝ] Column n :=
  (frameMatrix e (P.reduction.frame i z)).comp
    ((cartanMatrix P e).comp (frameMatrix e (P.reduction.frame i z).symm))

private lemma reductionMatrix_apply (P : HiggsData J) (e : L ≃ₗ[ℂ] Column n)
    (i : ι) (z : ℂ) (v : Column n) :
    reductionMatrix P e i z v = e (compactConjugation P i z (e.symm v)) := by
  simp only [reductionMatrix, ContinuousLinearMap.comp_apply, frameMatrix_apply,
    cartanMatrix_apply, LinearEquiv.symm_apply_apply, compactConjugation]

private lemma matrixInFiber (P : HiggsData J) (e : L ≃ₗ[ℂ] Column n)
    (i : ι) (z : ℂ) (v : L) :
    e.symm (reductionMatrix P e i z (e v)) = compactConjugation P i z v := by
  simp only [reductionMatrix_apply, LinearEquiv.symm_apply_apply]

private lemma changeBack (J : AdjointFrames j L) (i k : ι) (x : X)
    (hi : x ∈ (j.e i).source) (hk : x ∈ (j.e k).source) (v : L) :
    J.g i k x (J.g k i x v) = v := by
  exact (J.cocycle i k i x hi hk hi v).trans (J.unitLaw i x hi v)

private def atlasIn (P : HiggsData J) (e : L ≃ₗ[ℂ] Column n) :
    RealFormAtlas J where
  rank := n
  frame := e
  rho := reductionMatrix P e
  smooth := by
    intro i z hz
    have hf := smoothFrameMatrix e (P.reduction.frame i) z
      (P.reduction.frameSmooth i z hz)
    have hg := smoothFrameMatrix e (fun w => (P.reduction.frame i w).symm) z
      (P.reduction.inverseSmooth i z hz)
    have hc : ContDiffAt ℝ ∞ (fun _ : ℂ => cartanMatrix P e) z := contDiffAt_const
    apply smoothOperator
    intro v
    have hv : ContDiffAt ℝ ∞ (fun _ : ℂ => v) z := contDiffAt_const
    exact hf.clm_apply (hc.clm_apply (hg.clm_apply hv))
  anti := by
    intro i z _ c v
    rw [reductionMatrix_apply, reductionMatrix_apply]
    unfold compactConjugation
    rw [map_smul, map_smul, map_smulₛₗ, map_smul, map_smul]
  square := by
    intro i z _ v
    simp only [reductionMatrix_apply, compactConjugation,
      LinearEquiv.symm_apply_apply, P.reduction.square, LinearEquiv.apply_symm_apply]
  fixedLie := by
    intro i z hz u v hu hv
    change e.symm (reductionMatrix P e i z (e u)) = u at hu
    change e.symm (reductionMatrix P e i z (e v)) = v at hv
    change e.symm (reductionMatrix P e i z (e ⁅u,v⁆)) = ⁅u,v⁆
    rw [matrixInFiber] at hu hv ⊢
    have he : (P.reduction.frame i z).symm ⁅u,v⁆ =
        ⁅(P.reduction.frame i z).symm u, (P.reduction.frame i z).symm v⁆ := by
      apply (P.reduction.frame i z).injective
      simp only [P.reduction.frameLie i z hz, LinearEquiv.apply_symm_apply]
    unfold compactConjugation at hu hv ⊢
    rw [he, P.reduction.cartanLie, P.reduction.frameLie i z hz, hu, hv]
  overlap := by
    intro i k x hi hk v
    change e.symm (reductionMatrix P e i (j.e i x) (e v)) =
      J.g i k x (e.symm (reductionMatrix P e k (j.e k x) (e (J.g k i x v))))
    have he := congrArg (fun a : L => P.reduction.frame i (j.e i x) a)
      (P.reduction.compactTransition i k x hi hk
        ((P.reduction.frame k (j.e k x)).symm (J.g k i x v)))
    simpa only [matrixInFiber, compactConjugation, LinearEquiv.apply_symm_apply,
      changeBack J i k x hi hk v] using he

/-- The smooth conjugation matrices of the given compact reduction. -/
def reductionAtlas (P : HiggsData J) : RealFormAtlas J :=
  atlasIn P (Module.finBasis ℂ L).equivFun

private lemma dag_formula (P : HiggsData J) (i : ι) (z : ℂ) (u : L) :
    P.dag i z u = -compactConjugation P i z u := by
  first
  | rfl
  | exact map_neg (P.reduction.frame i z)
      (P.reduction.cartan ((P.reduction.frame i z).symm u))
  | simp only [HiggsData.dag, compactConjugation, map_neg]

theorem reductionAtlas_adj (P : HiggsData J) (i : ι) (z : ℂ) (u : L) :
    (reductionAtlas P).adj i z u = P.dag i z u := by
  let e := (Module.finBasis ℂ L).equivFun
  change -(e.symm (reductionMatrix P e i z (e u))) = P.dag i z u
  rw [matrixInFiber, dag_formula]

/-- The invariant positive pairing used for uniqueness in the vertical
quotient is the pairing of the original reduction. -/
def reductionPairing (P : HiggsData J) : CompactPairing (reductionAtlas P) where
  form := P.reduction.pair.toLinearMap
  invariant := by
    intro a s t
    exact eq_neg_of_add_eq_zero_left (P.reduction.adInvariant a s t)
  transition := P.reduction.transitionPair
  positive := by
    intro i z hz u hu
    change 0 < (P.reduction.pair u ((reductionAtlas P).adj i z u)).re
    rw [reductionAtlas_adj, P.reduction.symmetric]
    exact fiberMetric_pos P i z hz u hu

/- Relate the scalar tests for the Dolbeault derivative to the
Wirtinger derivative used in the harmonic deformation quotient. -/
private lemma scalarValue {f : ℂ → ℂ} {z d : ℂ} (h : ScalarBar f z d) :
    (2 : ℂ)⁻¹ * (fderiv ℝ f z 1 + I * fderiv ℝ f z I) = d := by
  obtain ⟨D, hD, hI⟩ := h
  rw [hD.fderiv, hI, ← mul_assoc I I, Complex.I_mul_I]
  ring

private lemma covBar_of_DbarAt (R : RealFormAtlas J) (f : ℂ → L) (z : ℂ)
    (d : L) (hs : ContDiffAt ℝ ∞ (fun w => R.frame (f w)) z)
    (h : DbarAt f z d) : R.covBar f z = d := by
  apply R.frame.injective
  unfold RealFormAtlas.covBar
  rw [LinearEquiv.apply_symm_apply]
  funext k
  let F : ℂ → Column R.rank := fun w => R.frame (f w)
  let π : Column R.rank →ₗ[ℂ] ℂ := LinearMap.proj k
  let ev : Column R.rank →L[ℝ] ℂ :=
    LinearMap.toContinuousLinearMap (π.restrictScalars ℝ)
  have hf : DifferentiableAt ℝ F z := hs.differentiableAt (by simp)
  have he : HasFDerivAt (fun w => F w k) (ev.comp (fderiv ℝ F z)) z :=
    ev.hasFDerivAt.comp z hf.hasFDerivAt
  have ht : ScalarBar (fun w => F w k) z (R.frame d k) :=
    h (π.comp R.frame.toLinearMap)
  have hv := scalarValue ht
  rw [he.fderiv] at hv
  exact hv

private lemma coordinateForm (R : RealFormAtlas J) (r : ℂ → ℂ)
    (v : forms J r) : R.Form r v.val := by
  refine ⟨v.property.1, ?_, v.property.2.2⟩
  intro i z hz
  exact smoothCoordinates R.frame (v.val i) z (v.property.2.1 i z hz)

private lemma higgs_coeff (P : HiggsData J) (i : ι) (z : ℂ) :
    (scaledHiggs P.H).a i z = higgsPart P i z := by
  first
  | rfl
  | have he : ((1 : ℂ) / (2 * I)) • P.H.a i z =
        (2 * I)⁻¹ • P.H.a i z := by rw [one_div]
    first | exact he | exact he.symm

/-- Both harmonic equations for the zero-base semiharmonic pair,
expressed using the connection of its own real form. -/
theorem verticalHarmonic_of_harmonicPair (P : HiggsData J)
    (b : forms J star) (p : forms J id)
    (h : JointDolbeault.HarmonicPair P b p) :
    VerticalHarmonic (reductionAtlas P) P.H b.val p.val := by
  let R := reductionAtlas P
  have hb : R.Form (starRingEnd ℂ) b.val := coordinateForm R star b
  have hp : R.Form id p.val := coordinateForm R id p
  refine ⟨hb, hp, ?_⟩
  intro i z hz
  constructor
  · have hd : DbarAt (p.val i) z ⁅higgsPart P i z, b.val i z⁆ := by
      rw [higgsPart, smul_lie]
      exact h.1.2.2 i z hz
    unfold doubleOne
    rw [higgs_coeff]
    exact sub_eq_zero.mpr (covBar_of_DbarAt R (p.val i) z _
      (hp.2.1 i z hz) hd).symm
  · have ht : R.Form (RingHom.id ℂ) (R.twist 1 b.val) :=
      R.form_twist (t := starRingEnd ℂ) (t' := RingHom.id ℂ)
        1 hb (fun c => star_star c)
    have hc := h.2 i z hz
    unfold ChernAt at hc
    simp only [← dag_in_reduction, ← reductionAtlas_adj] at hc
    have hd : DbarAt (R.twist 1 b.val i) z
        (R.adj i z ⁅R.adj i z (higgsPart P i z), p.val i z⁆) := by
      change DbarAt (fun w => (1 : ℂ) • R.adj i w (b.val i w)) z _
      simpa only [one_smul] using hc
    have he := covBar_of_DbarAt R (R.twist 1 b.val i) z _ (ht.2.1 i z hz) hd
    rw [R.covBar_twist 1 hb i z hz, one_smul] at he
    unfold primeOne
    rw [higgs_coeff]
    apply sub_eq_zero.mpr
    simpa only [adj_involution R i z hz] using congrArg (R.adj i z) he

private lemma dag_add (P : HiggsData J) (i : ι) (z : ℂ) (u v : L) :
    P.dag i z (u + v) = P.dag i z u + P.dag i z v := by
  simp only [dag_formula, compactConjugation, map_add] <;> abel

private lemma dag_scale (P : HiggsData J) (i : ι) (z c : ℂ) (u : L) :
    P.dag i z (c • u) = starRingEnd ℂ c • P.dag i z u := by
  rw [dag_formula, dag_formula]
  unfold compactConjugation
  rw [map_smul, map_smulₛₗ, map_smul, smul_neg]

private lemma adjoint_average (P : HiggsData J) (i : ι) (z : ℂ)
    (t : ℝ) (u v : L) :
    I • (reductionAtlas P).adj i z ((t : ℂ) • (u + I • v)) =
      (t : ℂ) • (I • P.dag i z u + P.dag i z v) := by
  rw [reductionAtlas_adj, dag_scale, Complex.conj_ofReal, dag_add,
    dag_scale, Complex.conj_I, smul_comm I (t : ℂ), smul_add I,
    smul_smul I (-I), mul_neg, Complex.I_mul_I, neg_neg, one_smul]

private lemma neg_adjoint_average (P : HiggsData J) (i : ι) (z : ℂ)
    (t : ℝ) (u v : L) :
    (-I) • (reductionAtlas P).adj i z ((t : ℂ) • (u + I • v)) =
      (t : ℂ) • ((-I) • P.dag i z u - P.dag i z v) := by
  rw [neg_smul, adjoint_average, ← smul_neg]
  apply congrArg (fun a : L => (t : ℂ) • a)
  rw [neg_smul]
  abel

/- Recover the scalar Dolbeault tests by composing the coordinate
map with a complex linear functional. This gives the converse to
`covBar_of_DbarAt` for smooth coefficients. -/
private lemma scalarTest (R : RealFormAtlas J) (f : ℂ → L) (z : ℂ)
    (hs : ContDiffAt ℝ ∞ (fun w => R.frame (f w)) z) (l : L →ₗ[ℂ] ℂ) :
    ContDiffAt ℝ ∞ (fun w => l (f w)) z ∧
      ScalarBar (fun w => l (f w)) z (l (R.covBar f z)) := by
  let F : ℂ → Column R.rank := fun w => R.frame (f w)
  let ev : Column R.rank →L[ℝ] ℂ :=
    LinearMap.toContinuousLinearMap ((l.comp R.frame.symm.toLinearMap).restrictScalars ℝ)
  let A := ev.comp (fderiv ℝ F z)
  have hf : DifferentiableAt ℝ F z := hs.differentiableAt (by simp)
  have he : (fun w => l (f w)) = (fun w => ev (F w)) := by
    funext w
    change l (f w) = l (R.frame.symm (R.frame (f w)))
    rw [LinearEquiv.symm_apply_apply]
  have hd : l (R.covBar f z) = (2 : ℂ)⁻¹ * (A 1 + I * A I) := by
    change l (R.frame.symm ((2 : ℂ)⁻¹ •
      (fderiv ℝ F z 1 + I • fderiv ℝ F z I))) =
      (2 : ℂ)⁻¹ * (l (R.frame.symm (fderiv ℝ F z 1)) +
        I * l (R.frame.symm (fderiv ℝ F z I)))
    simp only [map_smul, map_add, smul_eq_mul]
  rw [he]
  refine ⟨?_, A, ?_, ?_⟩
  · exact ev.contDiff.contDiffAt.comp z hs
  · exact ev.hasFDerivAt.comp z hf.hasFDerivAt
  · rw [hd]
    trans (-(I * I) * A I)
    · rw [Complex.I_mul_I, neg_neg, one_mul]
    · ring

private lemma DbarAt_of_covBar (R : RealFormAtlas J) (f : ℂ → L) (z : ℂ)
    (d : L) (hs : ContDiffAt ℝ ∞ (fun w => R.frame (f w)) z)
    (h : R.covBar f z = d) : DbarAt f z d := by
  rw [← h]
  intro l
  exact (scalarTest R f z hs l).2

private lemma scalarForm (R : RealFormAtlas J) (r : ℂ → ℂ)
    (v : ι → ℂ → L) (h : R.Form r v) : v ∈ forms J r := by
  refine ⟨h.1, ?_, h.2.2⟩
  intro i z hz l
  exact (scalarTest R (v i) z (h.2.1 i z hz) l).1

/- Both descriptions of a cocycle use the same coefficients and
Higgs normalization. Only the presentation of the derivative changes. -/
private def cycleInAtlas (P : HiggsData J) (y : cycles P.H) :
    Cocycle (reductionAtlas P) P.H := by
  let R := reductionAtlas P
  have hb : R.Form (starRingEnd ℂ) y.val.1 :=
    coordinateForm R star ⟨y.val.1, y.property.1⟩
  have hp : R.Form id y.val.2 :=
    coordinateForm R id ⟨y.val.2, y.property.2.1⟩
  refine ⟨y.val, hb, hp, ?_⟩
  intro i z hz
  unfold doubleOne
  rw [higgs_coeff, higgsPart, smul_lie]
  exact sub_eq_zero.mpr (covBar_of_DbarAt R (y.val.2 i) z _
    (hp.2.1 i z hz) (y.property.2.2 i z hz)).symm

private def cycleFromAtlas (P : HiggsData J)
    (v : Cocycle (reductionAtlas P) P.H) : cycles P.H := by
  let R := reductionAtlas P
  refine ⟨v.val, scalarForm R star v.val.1 v.property.1,
    scalarForm R id v.val.2 v.property.2.1, ?_⟩
  intro i z hz
  have h := v.property.2.2 i z hz
  unfold doubleOne at h
  rw [higgs_coeff, higgsPart, smul_lie] at h
  exact DbarAt_of_covBar R (v.val.2 i) z _ (v.property.2.1.2.1 i z hz)
    (sub_eq_zero.mp h).symm

private lemma atlasGaugeStep (P : HiggsData J) (x y : cycles P.H)
    (h : x - y ∈ gauges P.H) :
    GaugeStep (cycleInAtlas P x) (cycleInAtlas P y) := by
  obtain ⟨u, hu, hb, hp⟩ := h
  let R := reductionAtlas P
  let s : GaugeSection R := by
    refine ⟨u, hu.1, ?_, ?_⟩
    · intro i z hz
      exact smoothCoordinates R.frame (u i) z (hu.2.1 i z hz)
    · intro i k q hi hk
      simpa only [one_smul] using hu.2.2 i k q hi hk
  refine ⟨s, ?_⟩
  intro i z hz
  constructor
  · exact (covBar_of_DbarAt R (u i) z _
      (s.property.2.1 i z hz) (hb i z hz)).symm
  · rw [higgs_coeff, higgsPart, smul_lie]
    exact hp i z

private lemma ofAtlasGaugeStep (P : HiggsData J)
    (x y : Cocycle (reductionAtlas P) P.H) (h : GaugeStep x y) :
    cycleFromAtlas P x - cycleFromAtlas P y ∈ gauges P.H := by
  obtain ⟨s, hs⟩ := h
  refine ⟨s.val, ⟨s.property.1, ?_, ?_⟩, ?_, ?_⟩
  · intro i z hz l
    exact (scalarTest (reductionAtlas P) (s.val i) z (s.property.2.1 i z hz) l).1
  · intro i k q hi hk
    simpa only [one_smul] using s.property.2.2 i k q hi hk
  · intro i z hz
    exact DbarAt_of_covBar (reductionAtlas P) (s.val i) z _
      (s.property.2.1 i z hz) (hs i z hz).1.symm
  · intro i z
    by_cases hz : z ∈ (j.e i).target
    · have hp := (hs i z hz).2
      rw [higgs_coeff, higgsPart, smul_lie] at hp
      exact hp
    · change x.val.2 i z - y.val.2 i z = _
      simp only [x.property.2.1.1 i z hz, y.property.2.1.1 i z hz,
        s.property.1 i z hz, lie_zero, smul_zero, sub_zero]

private lemma gaugeQuotient_eq (P : HiggsData J) (x y : cycles P.H) :
    (gauges P.H).mkQ x = (gauges P.H).mkQ y ↔ x - y ∈ gauges P.H := by
  rw [← sub_eq_zero, ← map_sub, ← LinearMap.mem_ker, Submodule.ker_mkQ]

/-- The identity on coefficient pairs descends in both directions
between the fixed-curve Dolbeault quotient and the deformation
quotient used for the fiber complex structure. The two gauge
relations use the same smooth section and the same differential. -/
def verticalEquiv (P : HiggsData J) :
    NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential.Tangent P.H ≃
      VerticalClass (reductionAtlas P) P.H where
  toFun q := Quotient.liftOn q
    (fun x : cycles P.H =>
      Quotient.mk (gaugeSetoid (reductionAtlas P) P.H) (cycleInAtlas P x))
    (by
      intro x y h
      have he : (gauges P.H).mkQ x = (gauges P.H).mkQ y := Quotient.sound h
      apply Quotient.sound
      exact atlasGaugeStep P x y ((gaugeQuotient_eq P x y).mp he))
  invFun q := Quotient.liftOn q
    (fun x : Cocycle (reductionAtlas P) P.H =>
      (gauges P.H).mkQ (cycleFromAtlas P x))
    (by
      intro x y h
      exact (gaugeQuotient_eq P (cycleFromAtlas P x) (cycleFromAtlas P y)).mpr
        (ofAtlasGaugeStep P x y h))
  left_inv q := by
    refine Quotient.inductionOn q ?_
    intro x
    rfl
  right_inv q := by
    refine Quotient.inductionOn q ?_
    intro x
    rfl

/-- A harmonic representative projects to precisely the class of
its Dolbeault cocycle under the quotient equivalence. -/
theorem verticalEquiv_mkQ (P : HiggsData J) (y : cycles P.H)
    (a : FiberRotationOnHarmonicClasses.HarmonicPair (reductionAtlas P) P.H)
    (hy : y.val = a.val) :
    verticalEquiv P ((gauges P.H).mkQ y) = project a := by
  have hc : cycleInAtlas P y = asCocycle a := by
    apply Subtype.ext
    exact hy
  exact congrArg (Quotient.mk (gaugeSetoid (reductionAtlas P) P.H)) hc

variable [T2Space X] [CompactSpace X] {D : PrincipalJet J}

/-- The first calculation in Proposition 6.25. The class `v` is the
class of the total complex rotation of the second representative.
Under `verticalEquiv`, the harmonic class `ofPair a` includes as the
joint average `w`. Its image under `JA` pulls back to the Dolbeault
class of the signed adjoint pair. The image formula is independent
of the choice of harmonic representative. -/
theorem rotatedVerticalLift (P : HiggsData J) (C : HitchinConnection P D)
    (μ : BeltramiRep j) (β₁ β₂ : forms J star) (ψ₁ ψ₂ : forms J id)
    (h₁ : Semiharmonic P μ β₁ ψ₁)
    (h₂ : Semiharmonic P (scaleBeltrami I μ) β₂ ψ₂) :
    let t := (2 : ℝ)⁻¹
    let b := (t : ℂ) • (β₁ + I • β₂)
    let p := (t : ℂ) • (ψ₁ + I • ψ₂)
    let u := tangentClass C (representative h₁)
    let v := tangentClass C (totalComplex P (representative h₂))
    let w := t • (u + v)
    forgetCurve C u = classOf μ ∧
    forgetCurve C v = classOf (minusBeltrami μ) ∧
    forgetCurve C w = classOf (zeroBase j) ∧
    w ∈ (tangentProjection C).ker ∧
    (∃ h : Semiharmonic P (zeroBase j) b p,
      representative h = (t : ℂ) •
        (representative h₁ + totalComplex P (representative h₂)) ∧
      tangentClass C (representative h) = w) ∧
    JointDolbeault.HarmonicPair P b p ∧
    ∃ a : FiberRotationOnHarmonicClasses.HarmonicPair (reductionAtlas P) P.H,
      a.val = (b.val, p.val) ∧
      (∃ y : cycles P.H, y.val = a.val ∧
        includeFiber C ((gauges P.H).mkQ y) = inFrames C w ∧
        verticalEquiv P ((gauges P.H).mkQ y) = (ofPair a).val) ∧
      includeFiber C ((verticalEquiv P).symm (ofPair a).val) = inFrames C w ∧
      JA (ofPair a) = ofPair (rotate a) ∧
      (∃ yA : cycles P.H, yA.val = (rotate a).val ∧
        (verticalEquiv P).symm (JA (ofPair a)).val = (gauges P.H).mkQ yA) ∧
      (∀ a' : FiberRotationOnHarmonicClasses.HarmonicPair (reductionAtlas P) P.H,
        project a' = project a → project (rotate a') = project (rotate a)) ∧
      (rotate a).val =
        (fun i z => I • P.dag i z (p.val i z),
         fun i z => (-I) • P.dag i z (b.val i z)) ∧
      (rotate a).val =
        (fun i z => (t : ℂ) • (I • P.dag i z (ψ₁.val i z) + P.dag i z (ψ₂.val i z)),
         fun i z => (t : ℂ) • ((-I) • P.dag i z (β₁.val i z) - P.dag i z (β₂.val i z))) := by
  let t := (2 : ℝ)⁻¹
  let b := (t : ℂ) • (β₁ + I • β₂)
  let p := (t : ℂ) • (ψ₁ + I • ψ₂)
  obtain ⟨hr, hrot, _⟩ := rotateSemiharmonicLift P μ β₂ ψ₂ h₂
  have havg := oppositeBaseHarmonicAverage P C μ
    (tangentClass C (representative h₁))
    (tangentClass C (totalComplex P (representative h₂)))
    β₁ (I • β₂) ψ₁ (I • ψ₂) h₁ hr rfl (by rw [hrot])
  obtain ⟨hu, hv, hzero, hker, _, ⟨h, hadd, hw, _⟩, hpair, ⟨y, hy, hyc⟩⟩ := havg
  have ha := verticalHarmonic_of_harmonicPair P b p hpair
  let a : FiberRotationOnHarmonicClasses.HarmonicPair (reductionAtlas P) P.H :=
    ⟨(b.val, p.val), ha⟩
  have hJ := harmonicFiberRotation (reductionAtlas P) P.H (reductionPairing P)
    (ofPair a) b.val p.val ha rfl
  have hcompare : verticalEquiv P ((gauges P.H).mkQ y) = (ofPair a).val :=
    verticalEquiv_mkQ P y a hy
  have hJA : JA (ofPair a) = ofPair (rotate a) := by
    apply Subtype.ext
    exact hJ.2.1.symm
  refine ⟨hu, hv, hzero, hker, ⟨h, ?_, hw⟩, hpair, a, rfl,
    ⟨y, hy, hyc, hcompare⟩, ?_, hJA, ?_, ?_, ?_, ?_⟩
  · rw [hrot]
    exact hadd
  · rw [← hcompare, Equiv.symm_apply_apply]
    exact hyc
  · rw [hJA]
    exact ⟨cycleFromAtlas P (asCocycle (rotate a)), rfl, rfl⟩
  · intro a' ha'
    exact (hJ.2.2 a'.val.1 a'.val.2 a'.property ha').2.2.symm
  · apply Prod.ext
    · funext i z
      change I • (reductionAtlas P).adj i z (p.val i z) = I • P.dag i z (p.val i z)
      rw [reductionAtlas_adj]
    · funext i z
      change (-I) • (reductionAtlas P).adj i z (b.val i z) =
        (-I) • P.dag i z (b.val i z)
      rw [reductionAtlas_adj]
  · apply Prod.ext
    · funext i z
      exact adjoint_average P i z t (ψ₁.val i z) (ψ₂.val i z)
    · funext i z
      exact neg_adjoint_average P i z t (β₁.val i z) (β₂.val i z)

end ComplexFiberBundle.Geometry.HodgeVariation.RotatedVerticalRepresentative

end
