import ComplexFiberBundle.Geometry.HodgeVariation.DeRham.SemisimpleGauge
import ComplexFiberBundle.Geometry.Hitchin.Variation.HitchinMetricLinearization

/-! # The isomonodromic gauge equation in the semiharmonic deformation complex -/

noncomputable section

open Complex
open scoped Topology

namespace NonlinearHodge.PaperGeometry.SemisimpleEnergy

variable {H K Z F : Type*}
  [AddCommGroup H] [Module ℂ H] [AddCommGroup K] [Module ℂ K]
  [AddCommGroup Z] [Module ℂ Z] [AddCommGroup F] [Module ℂ F]

/-- Conjugation with the sign on the first component of a deformation
vector. It interchanges the two degree-zero operators. -/
def gaugeConjugation (adj : H ≃ₛₗ[starRingEnd ℂ] K) :
    H × K →ₛₗ[starRingEnd ℂ] H × K where
  toFun v := (-adj.symm v.2, adj v.1)
  map_add' a b := by
    apply Prod.ext <;> simp [map_add, add_comm]
  map_smul' c v := by
    apply Prod.ext <;> simp [adj.map_smulₛₗ, adj.symm.map_smulₛₗ, smul_neg]

theorem gaugeConjugation_square (adj : H ≃ₛₗ[starRingEnd ℂ] K) (v : H × K) :
    gaugeConjugation adj (gaugeConjugation adj v) = -v := by
  apply Prod.ext <;> simp [gaugeConjugation]

/-- The first two degrees of the two deformation operators, with
conjugation and the stable degree-zero mixed kernel condition. -/
structure GaugeDeformationComplex (adj : H ≃ₛₗ[starRingEnd ℂ] K) where
  primeZero : Z →ₗ[ℂ] H × K
  doubleZero : Z →ₗ[ℂ] H × K
  primeOne : H × K →ₗ[ℂ] F
  doubleOne : H × K →ₗ[ℂ] F
  conjugateZero : Z →ₛₗ[starRingEnd ℂ] Z
  conjugateTwo : F →ₛₗ[starRingEnd ℂ] F
  conjugateTwo_square : ∀ f, conjugateTwo (conjugateTwo f) = f
  prime_sq : ∀ z, primeOne (primeZero z) = 0
  double_sq : ∀ z, doubleOne (doubleZero z) = 0
  anticommute : ∀ z, doubleOne (primeZero z) = -primeOne (doubleZero z)
  conjugate_zero : ∀ z, primeZero (conjugateZero z) = gaugeConjugation adj (doubleZero z)
  conjugate_one : ∀ u, primeOne (gaugeConjugation adj u) = -conjugateTwo (doubleOne u)
  stable : ∀ z, doubleOne (primeZero z) = 0 → z = 0

namespace GaugeDeformationComplex

variable {adj : H ≃ₛₗ[starRingEnd ℂ] K} (C : GaugeDeformationComplex (Z := Z) (F := F) adj)

private def coefficient : ℂ := -I / 2

private theorem conjugate_coefficient : starRingEnd ℂ coefficient = -coefficient := by
  apply Complex.ext <;> norm_num [coefficient, Complex.div_re, Complex.div_im]

/-- The flat de Rham differential on degree-zero gauge parameters. -/
def flatZero : Z →ₗ[ℂ] H × K := C.primeZero + C.doubleZero

/-- The derivative of the flat connection in Beltrami direction, in
the normalization of CTW equation (5.3). -/
def flatVariation (adj : H ≃ₛₗ[starRingEnd ℂ] K) (h : H) (r : H × K) : H × K :=
  coefficient • (r + gaugeConjugation adj r + (h,0) - gaugeConjugation adj (h,0))

/-- The three equations for the Beltrami coefficient and the
semiharmonic representative in CTW Lemma 5.12. -/
structure Semiharmonic (h : H) (r : H × K) : Prop where
  harmonic : C.primeOne r = 0
  holomorphic : C.doubleOne r + C.primeOne (h,0) = 0
  contraction : C.primeOne (gaugeConjugation adj (h,0)) = 0

/-- Conjugation also intertwines the degree-one operators in the reverse direction. -/
theorem conjugate_doubleOne (u : H × K) :
    C.doubleOne (gaugeConjugation adj u) = C.conjugateTwo (C.primeOne u) := by
  have hj := C.conjugate_one (gaugeConjugation adj u)
  rw [gaugeConjugation_square, map_neg, neg_inj] at hj
  rw [hj, C.conjugateTwo_square]

theorem flatZero_injective : Function.Injective C.flatZero := by
  intro a b hab
  apply sub_eq_zero.mp
  have k : C.flatZero (a - b) = 0 := by rw [map_sub, hab, sub_self]
  apply C.stable
  have d := congrArg C.doubleOne k
  simpa only [flatZero, LinearMap.add_apply, map_add,
    C.double_sq, add_zero, map_zero] using d

/-- The flat variation vanishes in the quotient exactly when the gauge
equation has a unique solution, as in CTW Lemma 5.11. -/
theorem flatVariation_class_eq_zero_iff (h : H) (r : H × K) :
    (LinearMap.range C.flatZero).mkQ (flatVariation adj h r) = 0 ↔
      ∃! ζ, C.flatZero ζ = flatVariation adj h r := by
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  constructor
  · rintro ⟨ζ,hζ⟩
    exact ⟨ζ,hζ,fun _ hz => C.flatZero_injective (hz.trans hζ.symm)⟩
  · rintro ⟨ζ,hζ,_⟩
    exact ⟨ζ,hζ⟩

/-- The parameter of a semiharmonic isomonodromic variation is
self-adjoint. Apply D′ to the full flat gauge equation, then use the
conjugations and the stable degree-zero kernel. -/
theorem gaugeParameter_selfAdjoint (h : H) (r : H × K) (ζ : Z)
    (semiharmonic : C.Semiharmonic h r)
    (flat : C.flatZero ζ = flatVariation adj h r) :
    ζ = C.conjugateZero ζ := by
  have hol : -(C.doubleOne r) = C.primeOne (h,0) := by
    rw [← neg_add_cancel_left (C.doubleOne r) (C.primeOne (h,0)), semiharmonic.holomorphic, add_zero]
  have anti : C.conjugateTwo (C.primeOne (C.doubleZero ζ)) =
      -(C.primeOne (C.doubleZero ζ)) := by
    have d := congrArg C.primeOne flat
    simp only [flatZero, LinearMap.add_apply, map_add, map_sub, map_smul, C.prime_sq, zero_add,
      flatVariation, semiharmonic.harmonic, semiharmonic.contraction, sub_zero, C.conjugate_one] at d
    have d' : C.primeOne (C.doubleZero ζ) =
        coefficient • (C.conjugateTwo (C.primeOne (h,0)) + C.primeOne (h,0)) := by
      simpa only [← map_neg, hol] using d
    rw [d', map_smulₛₗ, conjugate_coefficient, map_add, C.conjugateTwo_square, neg_smul, add_comm]
  apply sub_eq_zero.mp
  apply C.stable
  rw [map_sub, map_sub, C.anticommute ζ, C.conjugate_zero, C.conjugate_doubleOne, anti, sub_self]

/-- CTW Lemma 5.12 in the deformation complex. The full flat equation
determines the D″ component used for twisted Simpson reconstruction. -/
theorem doubleZero_eq_gaugeRhs (h : H) (r : H × K) (ζ : Z)
    (semiharmonic : C.Semiharmonic h r)
    (flat : C.flatZero ζ = flatVariation adj h r) :
    C.doubleZero ζ = gaugeRhs adj h r := by
  let j := gaugeConjugation adj
  have model : gaugeRhs adj h r = coefficient • (j r + (h,0)) := by
    apply Prod.ext <;> simp [gaugeRhs, j, gaugeConjugation, coefficient]
  have jmodel : j (gaugeRhs adj h r) = coefficient • (r - j (h,0)) := by
    rw [model, map_smulₛₗ, conjugate_coefficient, map_add]
    change -coefficient • (gaugeConjugation adj (gaugeConjugation adj r) + j (h,0)) = _
    rw [gaugeConjugation_square, neg_smul, ← smul_neg, neg_add, neg_neg, ← sub_eq_add_neg]
  have hsum : j (C.doubleZero ζ) + C.doubleZero ζ =
      j (gaugeRhs adj h r) + gaugeRhs adj h r := by
    rw [← C.conjugate_zero, ← C.gaugeParameter_selfAdjoint h r ζ semiharmonic flat]
    change C.flatZero ζ = _
    rw [flat, jmodel, model, flatVariation, ← smul_add]
    congr 1
    abel
  have hdiff : j (C.doubleZero ζ - gaugeRhs adj h r) + (C.doubleZero ζ - gaugeRhs adj h r) = 0 := by
    rw [map_sub]
    rw [← sub_eq_zero] at hsum
    simpa only [sub_add_sub_comm] using hsum
  let w := C.doubleZero ζ - gaugeRhs adj h r
  have hjw : j w = -w := eq_neg_iff_add_eq_zero.mpr hdiff
  have hw : -w = w := calc
    -w = j (j w) := (gaugeConjugation_square adj w).symm
    _ = j (-w) := congrArg j hjw
    _ = w := by rw [map_neg, hjw, neg_neg]
  have two : (2 : ℂ) • w = 0 := by
    simpa only [two_smul, neg_add_cancel] using (congrArg (fun v => v + w) hw).symm
  exact sub_eq_zero.mp ((smul_eq_zero.mp two).resolve_left (by norm_num))

section Comparison

variable {E U M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup U] [NormedSpace ℂ U] [NormedSpace ℝ U]
  [NormedAddCommGroup M] [NormedSpace ℂ M] [NormedSpace ℝ M]

/-- The stable kernel condition transports from the Hitchin operators
through the form coordinates. -/
theorem mixedKernel_of_hitchin (L : HitchinMetric.Linearization E U M) (stable : L.StabilityData)
    (primeZero : Z →ₗ[ℂ] H × K) (doubleOne : H × K →ₗ[ℂ] F)
    (zeroCoordinates : Z →ₗ[ℂ] E) (injective : Function.Injective zeroCoordinates)
    (oneCoordinates : H × K →ₗ[ℂ] U) (twoCoordinates : F →ₗ[ℂ] M)
    (first : ∀ x, oneCoordinates (primeZero x) = L.Dprime (zeroCoordinates x))
    (second : ∀ v, twoCoordinates (doubleOne v) = L.Ddoubleprime (oneCoordinates v))
    (z : Z) (hz : doubleOne (primeZero z) = 0) :
    z = 0 := by
  have h := congrArg twoCoordinates hz
  rw [second, first, map_zero] at h
  exact injective ((stable.eq_zero_of_Ddoubleprime_Dprime _ h).trans zeroCoordinates.map_zero.symm)

end Comparison

section FlatDerivative

variable {E U M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
  [NormedAddCommGroup U] [NormedSpace ℂ U] [NormedSpace ℝ U] [IsScalarTower ℝ ℂ U]
  [NormedAddCommGroup M] [NormedSpace ℂ M] [NormedSpace ℝ M] [IsScalarTower ℝ ℂ M]

variable {H₁ K₁ : Type*}
  [NormedAddCommGroup H₁] [NormedSpace ℂ H₁] [NormedSpace ℝ H₁] [IsScalarTower ℝ ℂ H₁]
  [NormedAddCommGroup K₁] [NormedSpace ℂ K₁] [NormedSpace ℝ K₁] [IsScalarTower ℝ ℂ K₁]
  {L : HitchinMetric.Linearization E U M} {φ : ℝ → U} {ψ χ : U}

/-- The type components of the Chern-Singer and Higgs variables in the
flat-connection chart. The Cartan involution is the negative of the
form adjoint, while `h` is Φμ/(2i). -/
structure FlatCoordinates (adj : H₁ ≃ₛₗ[starRingEnd ℂ] K₁)
    (p : L.SemiharmonicPath φ ψ χ) (h : H₁) (r : H₁ × K₁) where
  split : U →L[ℂ] H₁ × K₁
  cartan : ∀ u, split (L.tau u) = (-adj.symm (split u).2, -adj (split u).1)
  connection01 : split p.antiConnectionVariation = coefficient • (r.1,0)
  higgs10 : split ψ = (0,r.2)
  higgs01 : split χ = (h,0)

/-- Differentiating the nonabelian Hodge connection along a semiharmonic
path gives exactly the flat variation in the gauge equation. -/
theorem FlatCoordinates.hasDerivAt_flatConnection
    {adj : H₁ ≃ₛₗ[starRingEnd ℂ] K₁} {p : L.SemiharmonicPath φ ψ χ} {h : H₁} {r : H₁ × K₁}
    (b : FlatCoordinates adj p h r) (stable : L.StabilityData) (a₀ : U) :
    HasDerivAt (fun t => b.split (a₀ + p.connection t + coefficient • (φ t + p.cartan t (φ t))))
      (flatVariation adj h r) 0 := by
  have aDerivative := p.compatibility.a_variation
  have aFormula := p.compatibility.variation_eq
  rw [p.generator_eq_zero stable, map_zero, sub_zero] at aFormula
  rw [aFormula] at aDerivative
  have hCartan := (p.cartan_hasDerivAt_zero stable).clm_apply p.higgs_variation
  have d := HasDerivAt.add (aDerivative.const_add a₀)
    (HasDerivAt.const_smul coefficient (p.higgs_variation.add hCartan))
  have d' := (b.split.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) d
  refine d'.congr_deriv ?_
  change b.split (p.antiConnectionVariation + L.tau p.antiConnectionVariation +
    coefficient • (ψ + χ + ((0 : U →L[ℝ] U) (φ 0) + p.cartan 0 (ψ + χ)))) =
    flatVariation adj h r
  simp only [ContinuousLinearMap.zero_apply, zero_add, p.compatibility.cartan_at, map_add,
    map_smul, b.cartan, b.connection01, b.higgs10, b.higgs01]
  apply Prod.ext
  · simp [flatVariation, gaugeConjugation, adj.symm.map_smulₛₗ]
    module
  · simp [flatVariation, gaugeConjugation, adj.map_smulₛₗ, conjugate_coefficient]
    module

end FlatDerivative

end GaugeDeformationComplex

section Families

open Filter

variable {S X : Type*} [TopologicalSpace X]
variable {adj : H ≃ₛₗ[starRingEnd ℂ] K} {beltrami : S → X → H} {y : X}

/-- A family of semiharmonic isomonodromic representatives. The flat
condition is vanishing in the quotient by the flat gauge differential. -/
structure IsomonodromicGaugeFamily (adj : H ≃ₛₗ[starRingEnd ℂ] K)
    (beltrami : S → X → H) (y : X) where
  complex : X → GaugeDeformationComplex (Z := Z) (F := F) adj
  representative : S → X → H × K
  semiharmonic : ∀ μ, ∀ᶠ x in 𝓝 y, (complex x).Semiharmonic (beltrami μ x) (representative μ x)
  flat : ∀ μ, ∀ᶠ x in 𝓝 y,
    (LinearMap.range (complex x).flatZero).mkQ
      (GaugeDeformationComplex.flatVariation adj (beltrami μ x) (representative μ x)) = 0

namespace IsomonodromicGaugeFamily

section FlatPaths

variable {H₁ K₁ : Type*}
  [NormedAddCommGroup H₁] [NormedSpace ℂ H₁] [NormedSpace ℝ H₁] [IsScalarTower ℝ ℂ H₁]
  [NormedAddCommGroup K₁] [NormedSpace ℂ K₁] [NormedSpace ℝ K₁] [IsScalarTower ℝ ℂ K₁]
  {adj₁ : H₁ ≃ₛₗ[starRingEnd ℂ] K₁} {beltrami₁ : S → X → H₁}

/-- Construct the gauge family when the derivative of the actual flat
connection path vanishes in the flat gauge quotient. -/
def ofFlatPaths (complex : X → GaugeDeformationComplex (Z := Z) (F := F) adj₁)
    (representative : S → X → H₁ × K₁) (flatPath : S → X → ℝ → H₁ × K₁)
    (semiharmonic : ∀ μ, ∀ᶠ x in 𝓝 y, (complex x).Semiharmonic (beltrami₁ μ x) (representative μ x))
    (variation : ∀ μ, ∀ᶠ x in 𝓝 y, HasDerivAt (flatPath μ x)
      (GaugeDeformationComplex.flatVariation adj₁ (beltrami₁ μ x) (representative μ x)) 0)
    (isomonodromic : ∀ μ, ∀ᶠ x in 𝓝 y,
      (LinearMap.range (complex x).flatZero).mkQ (deriv (flatPath μ x) 0) = 0) :
    IsomonodromicGaugeFamily (Z := Z) (F := F) adj₁ beltrami₁ y where
  complex := complex
  representative := representative
  semiharmonic := semiharmonic
  flat := fun μ => by
    filter_upwards [variation μ, isomonodromic μ] with x hx hi
    rwa [hx.deriv] at hi

end FlatPaths

variable (d : IsomonodromicGaugeFamily (Z := Z) (F := F) adj beltrami y)

/-- The gauge parameter on the isomonodromic germ, extended by zero. -/
def parameter (μ : S) (x : X) : Z := by
  classical
  exact if h : (LinearMap.range (d.complex x).flatZero).mkQ
    (GaugeDeformationComplex.flatVariation adj (beltrami μ x) (d.representative μ x)) = 0 then
    Classical.choose (((d.complex x).flatVariation_class_eq_zero_iff _ _).mp h).exists
  else 0

theorem parameter_solves (μ : S) : ∀ᶠ x in 𝓝 y,
    (d.complex x).flatZero (d.parameter μ x) =
      GaugeDeformationComplex.flatVariation adj (beltrami μ x) (d.representative μ x) := by
  filter_upwards [d.flat μ] with x hx
  classical
  unfold parameter
  rw [dif_pos hx]
  exact Classical.choose_spec (((d.complex x).flatVariation_class_eq_zero_iff _ _).mp hx).exists

theorem gaugeEq (μ : S) : ∀ᶠ x in 𝓝 y,
    (d.complex x).doubleZero (d.parameter μ x) = gaugeRhs adj (beltrami μ x) (d.representative μ x) := by
  filter_upwards [d.semiharmonic μ, d.parameter_solves μ] with x hh hf
  exact (d.complex x).doubleZero_eq_gaugeRhs _ _ _ hh hf

end IsomonodromicGaugeFamily

end Families

end NonlinearHodge.PaperGeometry.SemisimpleEnergy
