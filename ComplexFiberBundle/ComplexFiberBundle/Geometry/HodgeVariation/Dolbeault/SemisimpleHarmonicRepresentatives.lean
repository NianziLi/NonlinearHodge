import ComplexFiberBundle.Geometry.Hitchin.Variation.JointDeformation
import ComplexFiberBundle.Geometry.HodgeVariation.Betti.SemisimpleBettiVertical
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-! # Harmonic representatives of the fixed-curve deformation classes -/

noncomputable section

open scoped InnerProductSpace

namespace NonlinearHodge.PaperGeometry.SemisimpleEnergy

variable {H K Z F : Type*}
  [AddCommGroup H] [Module ℂ H] [AddCommGroup K] [Module ℂ K]
  [AddCommGroup Z] [Module ℂ Z] [AddCommGroup F] [Module ℂ F]
  {adj : H ≃ₛₗ[starRingEnd ℂ] K}
  (C : GaugeDeformationComplex (Z := Z) (F := F) adj)

namespace GaugeDeformationComplex

/-- At fixed curve, the harmonic representatives satisfy the two
degree-one equations D′r = D″r = 0. -/
def HarmonicPairs : Submodule ℂ (H × K) :=
  LinearMap.ker C.doubleOne ⊓ LinearMap.ker C.primeOne

/-- The signs of the adjoint formula in terms of the conjugation
used in the flat variation. -/
theorem harmonicJ_eq_smul_gaugeConjugation (r : H × K) :
    harmonicJ adj r = (-Complex.I) • gaugeConjugation adj r := by
  apply Prod.ext
  · change Complex.I • adj.symm r.2 = (-Complex.I) • (-adj.symm r.2)
    rw [neg_smul,smul_neg,neg_neg]
  · rfl

/-- The Betti adjoint formula preserves the two harmonic equations.
Conjugation exchanges them, and the scalar factor does not change
their common kernel. -/
theorem harmonicJ_mem_harmonicPairs (r : C.HarmonicPairs) :
    harmonicJ adj r.val ∈ C.HarmonicPairs := by
  have hDouble : C.doubleOne r.val = 0 := r.property.1
  have hPrime : C.primeOne r.val = 0 := r.property.2

  have prime : C.primeOne (gaugeConjugation adj r.val) = 0 := by
    rw [C.conjugate_one,hDouble,map_zero,neg_zero]
  have double : C.doubleOne (gaugeConjugation adj r.val) = 0 := by
    rw [C.conjugate_doubleOne,hPrime,map_zero]
  rw [harmonicJ_eq_smul_gaugeConjugation]
  exact ⟨(LinearMap.ker C.doubleOne).smul_mem _ double,(LinearMap.ker C.primeOne).smul_mem _ prime⟩

/-- Send a harmonic pair to its class in the actual fixed-curve
deformation complex. -/
def harmonicClass : C.HarmonicPairs →ₗ[ℂ] JointDeformation.FixedH1 C :=
  (JointDeformation.fixedBoundaries C).mkQ.comp
    (C.HarmonicPairs.subtype.codRestrict _ fun r => r.property.1)

section FlatClasses

/-- The flat differential on degree-one deformations. -/
def flatOne : H × K →ₗ[ℂ] F := C.primeOne + C.doubleOne

theorem flatOne_flatZero (z : Z) : C.flatOne (C.flatZero z) = 0 := by
  simp only [flatOne,flatZero,LinearMap.add_apply,map_add,C.prime_sq,C.double_sq,
    C.anticommute,zero_add,add_zero,neg_add_cancel]

def flatBoundaries : Submodule ℂ (LinearMap.ker C.flatOne) :=
  LinearMap.range (C.flatZero.codRestrict _ C.flatOne_flatZero)

abbrev FlatH1 := (LinearMap.ker C.flatOne) ⧸ C.flatBoundaries

theorem flatVariation_zeroBeltrami (r : H × K) :
    flatVariation adj 0 r = (-Complex.I / 2) • (r + gaugeConjugation adj r) := by
  simp only [flatVariation,show ((0 : H),(0 : K)) = 0 from rfl,map_zero,add_zero,sub_zero]
  rfl

/-- With the normalization of CTW (5.3), the fixed-curve flat
variation sends the paper's harmonic adjoint formula to minus i
times the flat variation. -/
theorem flatVariation_harmonicJ (r : H × K) :
    flatVariation adj 0 (harmonicJ adj r) = (-Complex.I) • flatVariation adj 0 r := by
  have conjugate : gaugeConjugation adj (harmonicJ adj r) = (-Complex.I) • r := by
    rw [harmonicJ_eq_smul_gaugeConjugation,map_smulₛₗ,map_neg,Complex.conj_I,neg_neg,
      gaugeConjugation_square,smul_neg,neg_smul]
  rw [flatVariation_zeroBeltrami,flatVariation_zeroBeltrami,conjugate,harmonicJ_eq_smul_gaugeConjugation]
  rw [← smul_add,smul_comm,add_comm (gaugeConjugation adj r)]

/-- The fixed-curve derivative represents a closed flat deformation
for every harmonic pair. -/
theorem flatVariation_harmonic_closed (r : C.HarmonicPairs) :
    C.flatOne (flatVariation adj 0 r.val) = 0 := by
  have hDouble : C.doubleOne r.val = 0 := r.property.1
  have hPrime : C.primeOne r.val = 0 := r.property.2
  rw [flatVariation_zeroBeltrami,map_smul,flatOne,map_add]
  simp only [LinearMap.add_apply,map_add,C.conjugate_one,C.conjugate_doubleOne,hDouble,hPrime,
    map_zero,neg_zero,add_zero,smul_zero]

/-- The cohomology class of the fixed-curve derivative in the flat
deformation complex. -/
def flatHarmonicClass (r : C.HarmonicPairs) : C.FlatH1 :=
  C.flatBoundaries.mkQ ⟨flatVariation adj 0 r.val,C.flatVariation_harmonic_closed r⟩

theorem flatHarmonicClass_harmonicJ (r : C.HarmonicPairs) :
    C.flatHarmonicClass ⟨harmonicJ adj r.val,C.harmonicJ_mem_harmonicPairs r⟩ =
      (-Complex.I) • C.flatHarmonicClass r := by
  rw [flatHarmonicClass,flatHarmonicClass,← map_smul]
  exact congrArg C.flatBoundaries.mkQ (Subtype.ext (flatVariation_harmonicJ r.val))

/-- Passing to the gauge quotient cannot change the sign unless the
flat tangent class vanishes. -/
theorem flatHarmonicClass_positive_sign_iff (r : C.HarmonicPairs) :
    C.flatHarmonicClass ⟨harmonicJ adj r.val,C.harmonicJ_mem_harmonicPairs r⟩ =
      Complex.I • C.flatHarmonicClass r ↔ C.flatHarmonicClass r = 0 := by
  rw [C.flatHarmonicClass_harmonicJ]
  constructor
  · intro h
    have zero : (2 * Complex.I) • C.flatHarmonicClass r = 0 := by
      rw [two_mul,add_smul]
      exact eq_neg_iff_add_eq_zero.mp (by simpa only [neg_smul] using h.symm)
    exact (smul_eq_zero.mp zero).resolve_left (mul_ne_zero (by norm_num) Complex.I_ne_zero)
  · intro h
    rw [h,smul_zero,smul_zero]

end FlatClasses

section Hilbert

variable {G E : Type*}
  [NormedAddCommGroup G] [NormedSpace ℂ G]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

omit [CompleteSpace E] in
/-- Transport the Green identity for D′ in degree zero and D″ in
degree one through the two conjugations. This supplies the
orthogonality test for the D″ gauge action in the harmonic splitting. -/
theorem primeOne_eq_zero_iff_gauge_orthogonal
    (gaugeOperator primeOperator : G →L[ℂ] E)
    (zeroCoordinates : G ≃ₗ[ℂ] Z) (oneCoordinates : E ≃ₗ[ℂ] H × K)
    (gauge : ∀ z, oneCoordinates (gaugeOperator z) = C.doubleZero (zeroCoordinates z))
    (primeGauge : ∀ z, oneCoordinates (primeOperator z) = C.primeZero (zeroCoordinates z))
    (onto : Function.Surjective C.conjugateZero)
    (antiunitary : ∀ u v,
      ⟪oneCoordinates.symm (gaugeConjugation adj (oneCoordinates u)),
        oneCoordinates.symm (gaugeConjugation adj (oneCoordinates v))⟫_ℂ = star ⟪u,v⟫_ℂ)
    (primeGreen : ∀ u, C.doubleOne (oneCoordinates u) = 0 ↔ ∀ z, ⟪primeOperator z,u⟫_ℂ = 0)
    (u : E) :
    C.primeOne (oneCoordinates u) = 0 ↔ ∀ z, ⟪gaugeOperator z,u⟫_ℂ = 0 := by
  let c₀ z := zeroCoordinates.symm (C.conjugateZero (zeroCoordinates z))
  let c₁ v := oneCoordinates.symm (gaugeConjugation adj (oneCoordinates v))
  have surj : Function.Surjective c₀ :=
    zeroCoordinates.symm.surjective.comp (onto.comp zeroCoordinates.surjective)
  have frame (z : G) : primeOperator (c₀ z) = c₁ (gaugeOperator z) := by
    apply oneCoordinates.injective
    rw [primeGauge]
    change C.primeZero (zeroCoordinates (zeroCoordinates.symm (C.conjugateZero (zeroCoordinates z)))) =
      oneCoordinates (oneCoordinates.symm (gaugeConjugation adj (oneCoordinates (gaugeOperator z))))
    rw [zeroCoordinates.apply_symm_apply,oneCoordinates.apply_symm_apply,C.conjugate_zero,gauge]
  have inner (z : G) : ⟪primeOperator (c₀ z),c₁ u⟫_ℂ = star ⟪gaugeOperator z,u⟫_ℂ := by
    rw [frame]
    exact antiunitary (gaugeOperator z) u
  have eq : C.doubleOne (oneCoordinates (c₁ u)) = C.conjugateTwo (C.primeOne (oneCoordinates u)) := by
    change C.doubleOne (oneCoordinates (oneCoordinates.symm (gaugeConjugation adj (oneCoordinates u)))) = _
    rw [oneCoordinates.apply_symm_apply,C.conjugate_doubleOne]
  constructor
  · intro h z
    have closed : C.doubleOne (oneCoordinates (c₁ u)) = 0 := by rw [eq,h,map_zero]
    have test := (primeGreen (c₁ u)).mp closed (c₀ z)
    rw [inner] at test
    exact star_injective (by simpa only [star_zero] using test)
  · intro h
    have closed : C.doubleOne (oneCoordinates (c₁ u)) = 0 := (primeGreen (c₁ u)).mpr (by
      intro z
      obtain ⟨w,rfl⟩ := surj z
      rw [inner,h w,star_zero])
    rw [eq] at closed
    have test := congrArg C.conjugateTwo closed
    simpa only [C.conjugateTwo_square,map_zero] using test

/-- In a Hilbert realization with closed gauge range, orthogonally
projecting off the gauge directions gives one harmonic representative
of each class. The Green identity supplies the degree-one coclosed
condition in the original variables. -/
def harmonicClassEquiv
    (gaugeOperator : G →L[ℂ] E) (closed : IsClosed (Set.range gaugeOperator))
    (zeroCoordinates : G ≃ₗ[ℂ] Z) (oneCoordinates : E ≃ₗ[ℂ] H × K)
    (gauge : ∀ z, oneCoordinates (gaugeOperator z) = C.doubleZero (zeroCoordinates z))
    (green : ∀ u, C.primeOne (oneCoordinates u) = 0 ↔ ∀ z, ⟪gaugeOperator z,u⟫_ℂ = 0) :
    C.HarmonicPairs ≃ₗ[ℂ] JointDeformation.FixedH1 C := by
  refine LinearEquiv.ofBijective C.harmonicClass ⟨?_,?_⟩
  · apply LinearMap.ker_eq_bot.mp
    rw [LinearMap.ker_eq_bot']
    intro r hr
    change (JointDeformation.fixedBoundaries C).mkQ ⟨r.val,r.property.1⟩ = 0 at hr
    obtain ⟨ζ,hζ⟩ := (Submodule.Quotient.mk_eq_zero _).mp hr
    obtain ⟨z,rfl⟩ := zeroCoordinates.surjective ζ
    have same : oneCoordinates (gaugeOperator z) = r.val := (gauge z).trans (congrArg Subtype.val hζ)
    have h := (green (gaugeOperator z)).mp (by rw [same]; exact r.property.2) z
    have zero : gaugeOperator z = 0 := inner_self_eq_zero.mp h
    apply Subtype.ext
    rw [← same,zero,map_zero]
    rfl
  · intro a
    obtain ⟨u,rfl⟩ := (JointDeformation.fixedBoundaries C).mkQ_surjective a
    let e := oneCoordinates.symm u.val
    let R := LinearMap.range gaugeOperator.toLinearMap
    letI : CompleteSpace R := closed.completeSpace_coe
    let b := R.orthogonalProjectionOnto e
    let r := e - b.val
    obtain ⟨ζ,hζ⟩ := b.property
    change gaugeOperator ζ = b.val at hζ
    have orthogonal : r ∈ Rᗮ := R.sub_starProjection_mem_orthogonal e
    have prime : C.primeOne (oneCoordinates r) = 0 :=
      (green r).mpr (fun z => orthogonal (gaugeOperator z) ⟨z,rfl⟩)
    have double : C.doubleOne (oneCoordinates r) = 0 := by
      have he : oneCoordinates e = u.val := oneCoordinates.apply_symm_apply u.val
      have hu : C.doubleOne u.val = 0 := u.property
      change C.doubleOne (oneCoordinates (e - b.val)) = 0
      rw [map_sub,map_sub,he,hu,← hζ,gauge,C.double_sq,sub_zero]
    refine ⟨⟨oneCoordinates r, double, prime⟩,?_⟩
    change (JointDeformation.fixedBoundaries C).mkQ ⟨oneCoordinates r,double⟩ =
      (JointDeformation.fixedBoundaries C).mkQ u
    apply (Submodule.Quotient.eq _).mpr
    refine ⟨-zeroCoordinates ζ,Subtype.ext ?_⟩
    change C.doubleZero (-zeroCoordinates ζ) = oneCoordinates r - u.val
    rw [map_neg,← gauge ζ,hζ]
    change -(oneCoordinates b.val) = oneCoordinates (oneCoordinates.symm u.val - b.val) - u.val
    rw [map_sub,oneCoordinates.apply_symm_apply,sub_sub_cancel_left]

@[simp] theorem harmonicClassEquiv_apply
    (gaugeOperator : G →L[ℂ] E) (closed : IsClosed (Set.range gaugeOperator))
    (zeroCoordinates : G ≃ₗ[ℂ] Z) (oneCoordinates : E ≃ₗ[ℂ] H × K)
    (gauge : ∀ z, oneCoordinates (gaugeOperator z) = C.doubleZero (zeroCoordinates z))
    (green : ∀ u, C.primeOne (oneCoordinates u) = 0 ↔ ∀ z, ⟪gaugeOperator z,u⟫_ℂ = 0)
    (r : C.HarmonicPairs) :
    C.harmonicClassEquiv gaugeOperator closed zeroCoordinates oneCoordinates gauge green r =
      C.harmonicClass r := rfl

section CompactRemainder

variable {R : Type*} [NormedAddCommGroup R] [NormedSpace ℂ R] [CompleteSpace G]

/-- The closed-range hypothesis for harmonic representatives follows
from the compact remainder estimate and the stable fixed-curve
degree-zero vanishing. -/
def harmonicClassEquivOfCompactRemainder
    (gaugeOperator : G →L[ℂ] E)
    (zeroCoordinates : G ≃ₗ[ℂ] Z) (oneCoordinates : E ≃ₗ[ℂ] H × K)
    (gauge : ∀ z, oneCoordinates (gaugeOperator z) = C.doubleZero (zeroCoordinates z))
    (green : ∀ u, C.primeOne (oneCoordinates u) = 0 ↔ ∀ z, ⟪gaugeOperator z,u⟫_ℂ = 0)
    (remainder : G →L[ℂ] R) (compact : IsCompactOperator remainder) {bound : NNReal}
    (estimate : ∀ z, ‖z‖ ≤ bound * (‖gaugeOperator z‖ + ‖remainder z‖)) :
    C.HarmonicPairs ≃ₗ[ℂ] JointDeformation.FixedH1 C := by
  have inj : Function.Injective gaugeOperator := by
    intro a b h
    apply zeroCoordinates.injective
    apply JointDeformation.fixedGauge_injective C
    rw [← gauge a,← gauge b,h]
  have closed : IsClosed (Set.range gaugeOperator) := by
    obtain ⟨c,hc⟩ := HitchinSlice.exists_lowerBound_of_compactRemainder
      gaugeOperator remainder inj compact estimate
    exact (gaugeOperator.antilipschitz_of_bound hc).isClosed_range gaugeOperator.uniformContinuous
  exact C.harmonicClassEquiv gaugeOperator closed zeroCoordinates oneCoordinates gauge green

end CompactRemainder

end Hilbert

section ComparisonDerivative

open AdaptedFrames.Atlas
open scoped Manifold ContDiff

universe u

variable {X Y S E P B : Type u}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
  [NormedAddCommGroup P] [NormedSpace ℂ P] [NormedSpace ℝ P] [IsScalarTower ℝ ℂ P]
  [NormedAddCommGroup B] [NormedSpace ℂ B] [NormedSpace ℝ B] [IsScalarTower ℝ ℂ B]
  [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace Y] [ChartedSpace P Y]
  [TopologicalSpace S] [ChartedSpace B S]
  {f : X → S} {g : Y → S}

local notation "VX" => VerticalFiber (E := E) (B := B) f
local notation "VY" => VerticalFiber (E := P) (B := B) g

/-- If the comparison differential is represented by the fixed-curve
version of CTW (5.3), pulling back multiplication by i gives the
negative of the paper's harmonic representative formula and yields
the anticommutation relation. -/
theorem bettiVerticalComplexStructure_of_flatHarmonicDerivative
    (comparison : Diffeomorph 𝓘(ℝ,E) 𝓘(ℝ,P) X Y ∞)
    (over : ∀ x, g (comparison x) = f x)
    (hf : MDifferentiable 𝓘(ℂ,E) 𝓘(ℂ,B) f)
    (hg : MDifferentiable 𝓘(ℂ,P) 𝓘(ℂ,B) g) (x : X)
    (tangent : C.HarmonicPairs →ₗ[ℂ] VX x) (flatTangent : C.FlatH1 →ₗ[ℂ] VY (comparison x))
    (derivative : ∀ r, comparisonVerticalEquiv comparison over x (hf x) (hg (comparison x)) (tangent r) =
      flatTangent (C.flatHarmonicClass r)) :
    let A := bettiVerticalComplexStructure comparison over hf hg x
    (∀ r : C.HarmonicPairs, A (tangent r) = -tangent ⟨harmonicJ adj r.val,C.harmonicJ_mem_harmonicPairs r⟩) ∧
      (Function.Surjective tangent → ∀ v : VX x, Complex.I • A v = -(A (Complex.I • v))) := by
  intro A
  let d := comparisonVerticalEquiv comparison over x (hf x) (hg (comparison x))
  have hD (r : C.HarmonicPairs) : d (tangent r) = flatTangent (C.flatHarmonicClass r) := derivative r
  let J (r : C.HarmonicPairs) : C.HarmonicPairs := ⟨harmonicJ adj r.val,C.harmonicJ_mem_harmonicPairs r⟩
  have action (r : C.HarmonicPairs) : A (tangent r) = -tangent (J r) := by
    apply d.injective
    change d (d.symm (Complex.I • d (tangent r))) = d (-tangent (J r))
    have hJ : C.flatHarmonicClass (J r) = (-Complex.I) • C.flatHarmonicClass r :=
      C.flatHarmonicClass_harmonicJ r
    rw [d.apply_symm_apply,map_neg,hD r,hD (J r),hJ,map_smul,neg_smul,neg_neg]
  refine ⟨action,?_⟩
  intro onto v
  obtain ⟨r,rfl⟩ := onto v
  have h : J (Complex.I • r) = (-Complex.I) • J r :=
    Subtype.ext (harmonicJ_smul_I adj r.val)
  rw [← tangent.map_smul Complex.I r,action r,action (Complex.I • r),h,
    map_smul,neg_neg,neg_smul,smul_neg]

end ComparisonDerivative

end GaugeDeformationComplex

namespace JointDeformation

variable {V M T B : Type*}
  [AddCommGroup V] [Module ℂ V] [AddCommGroup M] [Module ℂ M]
  [AddCommGroup T] [Module ℂ T] [AddCommGroup B] [Module ℂ B]
  {D : GaugeDeformationComplex (Z := Z) (F := F) adj}
  (C : JointDeformation D V M)

/-- Identify fixed-curve classes with vertical tangent vectors once
the joint and curve tangent identifications carry the projection on
cohomology to the differential of the period base projection. -/
def fixedH1EquivVertical
    (base : Function.Injective C.curveGauge)
    (jointTangent : C.JointH1 ≃ₗ[ℂ] T) (baseTangent : C.CurveH1 ≃ₗ[ℂ] B)
    (df : T →ₗ[ℂ] B)
    (projects : ∀ a, df (jointTangent a) = baseTangent (C.projectH1 a)) :
    FixedH1 D ≃ₗ[ℂ] LinearMap.ker df := by
  let L := (jointTangent.toLinearMap.comp C.includeH1).codRestrict (LinearMap.ker df) (fun a => by
    change df (jointTangent (C.includeH1 a)) = 0
    rw [projects]
    have ha : C.includeH1 a ∈ LinearMap.ker C.projectH1 := by
      rw [← C.include_project_exact]
      exact ⟨a,rfl⟩
    rw [LinearMap.mem_ker.mp ha,map_zero])
  refine LinearEquiv.ofBijective L ⟨?_,?_⟩
  · intro a b h
    apply C.includeH1_injective base
    apply jointTangent.injective
    exact congrArg Subtype.val h
  · intro v
    let a := jointTangent.symm v.val
    have ha : a ∈ LinearMap.ker C.projectH1 := by
      apply baseTangent.injective
      rw [map_zero,← projects,jointTangent.apply_symm_apply]
      exact v.property
    obtain ⟨b,hb⟩ := C.include_project_exact.symm ▸ ha
    exact ⟨b,Subtype.ext (by change jointTangent (C.includeH1 b) = v.val; rw [hb,jointTangent.apply_symm_apply])⟩

end JointDeformation

end NonlinearHodge.PaperGeometry.SemisimpleEnergy
